import CritCompressConfig

/-!
The first moment may grow as 2^(D n) for any constant D depending only on
the degree. Bounding every core by the same global cost avoids a separate
estimate of the probability that its internal ports close up.
-/
namespace Comb.Critical.Pair
open Finset
set_option autoImplicit false

variable {n m d T q : ℕ}

private theorem log_sq (k : ℕ) (hk : 4 ≤ k) : k^2 ≤ 2^k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [Nat.pow_succ 2]
    nlinarith [Nat.mul_le_mul_right k hk]

private theorem table_overhead (hn : 16 ≤ n) (hd : d^8 ≤ n) (ht : T ≤ d*n)
    (hq : q^8 ≤ n) :
    (T+1)^(q^2) * (4*(T+1))^(q^2) ≤ 2^(10*n) := by
  let k := Nat.log 2 n
  have hk : 4 ≤ k := Nat.le_log_of_pow_le Nat.one_lt_two hn
  have hk' : k ≤ n.sqrt :=
    Nat.le_sqrt'.mpr ((log_sq k hk).trans (Nat.pow_log_le_self 2 (by omega)))
  have hq' : q^2 ≤ n.sqrt := by
    rw [Nat.le_sqrt', ← Nat.pow_mul]
    exact (Nat.le_self_pow (by decide : 2 ≠ 0) (q^(2*2))).trans
      (by rw [← Nat.pow_mul]; exact hq)
  have hsize : T+1 ≤ 2^((k+1)*2) := by
    have hp : n+1 ≤ 2^(k+1) := Nat.lt_pow_succ_log_self Nat.one_lt_two n
    have hd' : d ≤ n := (Nat.le_self_pow (by decide : 8 ≠ 0) _).trans hd
    have hT := ht.trans (Nat.mul_le_mul_right n hd')
    rw [Nat.pow_mul]
    refine le_trans ?_ (Nat.pow_le_pow_left hp 2)
    nlinarith
  have hcell : (T+1)*(4*(T+1)) ≤ 2^(10*k) := by
    calc
      _ ≤ 2^((k+1)*2) * (2^2 * 2^((k+1)*2)) :=
        Nat.mul_le_mul hsize (Nat.mul_le_mul_left _ hsize)
      _ ≤ _ := by
        rw [← Nat.pow_add, ← Nat.pow_add]
        exact Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
  rw [← Nat.mul_pow]
  refine (Nat.pow_le_pow_left hcell _).trans ?_
  rw [← Nat.pow_mul, Nat.mul_assoc]
  exact Nat.pow_le_pow_right Nat.zero_lt_two
    (Nat.mul_le_mul_left _ ((Nat.mul_le_mul hk' hq').trans (Nat.sqrt_le _)))

private theorem mass_overhead (hd : d^8 ≤ n) (hm : n^3 ≤ m^4) (hmt : m ≤ T)
    (hq : q^8 ≤ n) :
    q * (d * n.sqrt) ≤ T := by
  refine le_trans ?_ hmt
  apply (Nat.pow_le_pow_iff_left (by decide : 8 ≠ 0)).mp
  calc
    _ = q^8 * (d^8 * (n.sqrt^2)^4) := by
      rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul]
    _ ≤ n * (n * n^4) :=
      Nat.mul_le_mul hq (Nat.mul_le_mul hd (Nat.pow_le_pow_left (Nat.sqrt_le' _) _))
    _ = (n^3)^2 := by ring
    _ ≤ (m^4)^2 := Nat.pow_le_pow_left hm _
    _ = m^8 := by rw [← Nat.pow_mul]

theorem overhead (hn : 16 ≤ n) (hd : d^8 ≤ n) (hm : n^3 ≤ m^4)
    (hmt : m ≤ T) (ht : T ≤ d*n) (hq : q^8 ≤ n) :
    (T+1)^(q^2) * (4*(T+1))^(q^2) * (2*T + 2*q*(d*n.sqrt))^T ≤
      2^((10+2*d)*n) * T^T := by
  have he := mass_overhead hd hm hmt hq
  have hfac : 2*T + 2*q*(d*n.sqrt) ≤ (2^2)*T := by rw [Nat.mul_assoc]; omega
  calc
    _ ≤ 2^(10*n) * ((2^2)*T)^T :=
      Nat.mul_le_mul (table_overhead hn hd ht hq) (Nat.pow_le_pow_left hfac _)
    _ = 2^(10*n + 2*T) * T^T := by
      rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.mul_assoc, ← Nat.pow_add]
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right Nat.zero_lt_two
      (by rw [Nat.add_mul, Nat.mul_assoc 2]; omega))

#print axioms overhead
end Comb.Critical.Pair
