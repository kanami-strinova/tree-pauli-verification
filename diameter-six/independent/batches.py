"""Read-only verification of a growing certificate file, with keyed checkpoints."""
if not __debug__:
    raise RuntimeError("Verification requires Python assertions. Do not use -O.")

from concurrent.futures import ProcessPoolExecutor, as_completed
from hashlib import sha256
import json
import sys
from time import sleep
from flows import cost, flows, pauli_check, negative_control
from verify import adjacency, check_local, standard, here


def digest(item):
    return sha256(json.dumps(item, separators=(',', ':')).encode('ascii')).hexdigest()


def check(maximum, record):
    arms, rows = record
    assert rows and sum(any(a) for a in arms) >= 2
    adj = adjacency(arms)
    assert max(m.bit_count() for m in adj) == maximum
    assert len(rows) == cost(arms, maximum)
    check_local(adj, rows)
    for _, m in rows:
        pauli_check(adj, m)
    peak = flows(adj, rows)
    return digest(record), len(adj), len(rows), peak


def run(maximum, expected, workers):
    negative_control()
    target = here.parent / f'degree{maximum}.json'
    cache = here / f'checkpoint{maximum}.jsonl'
    summary = here / f'flows{maximum}.log'
    verified = {}
    if cache.exists():
        for line in cache.read_text('ascii').splitlines():
            result = json.loads(line)
            verified[result[0]] = result
    stall = 0
    with ProcessPoolExecutor(max_workers=workers) as pool, cache.open('a', encoding='ascii') as fp:
        while True:
            try:
                raw = target.read_bytes()
                samples = json.loads(raw)
            except (OSError, json.JSONDecodeError):
                stall += 1
                if stall >= 900:
                    raise RuntimeError('No consistent JSON snapshot in 30 minutes')
                sleep(2)
                continue
            assert len(samples) <= expected
            assert len({standard(t) for t, r in samples}) == len(samples)
            pending = [r for r in samples if digest(r) not in verified]
            if pending:
                print('Snapshot', len(samples), 'remaining to verify', len(pending), flush=True)
                jobs = [pool.submit(check, maximum, record) for record in reversed(pending)]
                for job in as_completed(jobs):
                    r = job.result()
                    fp.write(json.dumps(r) + '\n')
                    fp.flush()
                    verified[r[0]] = r
                    if len(verified) % 25 == 0:
                        print('Cached', len(verified), flush=True)
                stall = 0
                continue
            if len(samples) == expected:
                break
            stall += 1
            if stall >= 900:
                raise RuntimeError('No progress in 30 minutes')
            sleep(2)
    ordered = [verified[digest(r)] for r in samples]
    assert len({r[0] for r in ordered}) == expected
    report = [f'{target.name} {expected} SHA256 {sha256(raw).hexdigest()}']
    report += [f'case {i:3} n={n:3} rows={k:3} peak_flow_states={s}'
               for i, (key, n, k, s) in enumerate(ordered, 1)]
    report.append(f'All verified, degree {maximum} cases {expected} Pauli row spaces '
                  f'{sum(r[2] for r in ordered)} peak edge states {max(r[3] for r in ordered)} '
                  f'nonzero errors covered {sum((1 << r[1]) - 1 for r in ordered)}')
    summary.write_text('\n'.join(report) + '\n', encoding='ascii')
    print(report[0], report[-1], sep='\n', flush=True)


if __name__ == '__main__':
    run(*map(int, sys.argv[1:]))
