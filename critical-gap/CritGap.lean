import CritSupport
namespace Comb.Quantum
open Finset
open scoped ComplexConjugate
noncomputable section
set_option autoImplicit false

variable {V : Type} [Fintype V] [DecidableEq V]


def canonical (N : V → Finset V) (p : V → Axis) (a : V → Bit) : ℝ :=
  if amp p (graphState N ∅) a = 0 then 0 else 1

open scoped Classical in
def project (N : V → Finset V) (p : V → Axis) (c : State V) : State V :=
  fun x => if Passes N p (marks x) then c x else 0

variable {N : V → Finset V} {p : V → Axis}

private theorem transform_synth (c : State V) (a : V → Bit) :
    amp p (synth N c) a = ∑ x, c x * amp p (ket N x) a := by
  simp only [amp, synth, sum_mul, mul_sum, mul_assoc]
  rw [sum_comm]

theorem filter_amp (hs : ∀ i j, j ∈ N i ↔ i ∈ N j) (hl : ∀ i, i ∉ N i)
    (c : State V) (a : V → Bit) :
    Complex.normSq (amp p (synth N c) a) * canonical N p a =
      Complex.normSq (amp p (synth N (project N p c)) a) := by
  classical
  rw [canonical, transform_synth, transform_synth]
  by_cases ha : amp p (graphState N ∅) a = 0
  · rw [if_pos ha, mul_zero]
    have hzero : (∑ x, project N p c x * amp p (ket N x) a) = 0 := by
      refine sum_eq_zero fun x _ => ?_
      unfold project
      split
      · rename_i h
        have he : Complex.normSq (amp p (ket N x) a) =
            Complex.normSq (amp p (graphState N ∅) a) :=
          (div_left_inj' (denominator_pos p).ne').mp (born_eq_of_passes hs hl h a)
        rw [ha, map_zero] at he
        rw [Complex.normSq_eq_zero.mp he, mul_zero]
      · rw [zero_mul]
    rw [hzero, map_zero]
  · rw [if_neg ha, mul_one]
    apply congrArg
    refine sum_congr rfl fun x _ => ?_
    unfold project
    split
    · rfl
    · rename_i h
      rw [ket, amp_vanish hs hl a ha _ h, mul_zero, zero_mul]

private theorem norm_pos (ψ : State V) (hψ : ψ ≠ 0) : 0 < normSquared ψ := by
  obtain ⟨t, ht⟩ := Function.ne_iff.mp hψ
  exact sum_pos' (fun _ _ => Complex.normSq_nonneg _)
    ⟨t, mem_univ _, (Complex.normSq_nonneg _).lt_of_ne (Ne.symm (mt Complex.normSq_eq_zero.mp ht))⟩

theorem row_project (hs : ∀ i j, j ∈ N i ↔ i ∈ N j) (hl : ∀ i, i ∉ N i)
    (c : State V) :
    rowRate p (canonical N p) (synth N c) =
      normSquared (project N p c) / normSquared c := by
  have hw : 0 < ∏ i, weight (p i) := pos_of_mul_pos_right (denominator_pos p) (pow_pos (by norm_num : (0:ℝ) < 2) _).le
  unfold rowRate readout
  simp_rw [div_mul_eq_mul_div]
  rw [← sum_div]
  change (∑ a, Complex.normSq (amp p (synth N c) a) * canonical N p a) / _ = _
  simp_rw [filter_amp hs hl]
  rw [← normSquared, amp_norm, mul_div_mul_right _ _ hw.ne', synth_norm, synth_norm,
    mul_div_mul_right _ _ (pow_pos (by norm_num : (0:ℝ) < 2) _).ne']

variable {R : Type} [Fintype R] {P : R → V → Axis} {w : R → ℝ}

def GapAt (N : V → Finset V) (P : R → V → Axis) (w : R → ℝ)
    (accept : R → (V → Bit) → ℝ) (ν : ℝ) : Prop :=
  rate P w accept (graphState N ∅) = 1 ∧
  ∀ ψ : State V, ψ ≠ 0 → orthogonal ψ (graphState N ∅) → rate P w accept ψ ≤ 1 - ν

private theorem perfect (N : V → Finset V) (p : V → Axis) :
    rowRate p (canonical N p) (graphState N ∅) = 1 := by
  have hw : 0 < ∏ i, weight (p i) := pos_of_mul_pos_right (denominator_pos p) (pow_pos (by norm_num : (0:ℝ) < 2) _).le
  have hn := norm_pos _ (graphState_nonzero N ∅)
  unfold rowRate readout
  simp_rw [div_mul_eq_mul_div]
  rw [← sum_div, div_eq_iff (mul_pos hn hw).ne', one_mul, ← amp_norm]
  refine sum_congr rfl fun a _ => ?_
  change Complex.normSq (amp p (graphState N ∅) a) * canonical N p a = _
  unfold canonical
  split
  · rename_i h
    rw [h, map_zero, zero_mul]
  · rw [mul_one]

theorem rate_exact (hs : ∀ i j, j ∈ N i ↔ i ∈ N j) (hl : ∀ i, i ∉ N i)
    (P : R → V → Axis) (w : R → ℝ) (c : State V) :
    rate P w (fun r => canonical N (P r)) (synth N c) =
      (∑ x, Complex.normSq (c x) * ∑ r ∈ passingRows N P (marks x), w r) /
        normSquared c := by
  classical
  unfold rate
  simp_rw [row_project hs hl, ← mul_div_assoc]
  rw [← sum_div]
  congr 1
  simp only [normSquared, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [passingRows, sum_filter]
  refine sum_congr rfl fun r _ => ?_
  by_cases h : Passes N (P r) (marks x) <;> simp [project, h, mul_comm]


/-- For each *fixed* list of settings and positive real weights this is an
equivalence. The left side permits all randomized processing of the outcomes. -/
theorem gap_iff (hs : ∀ i j, j ∈ N i ↔ i ∈ N j) (hl : ∀ i, i ∉ N i)
    (P : R → V → Axis) (w : R → ℝ) (ν : ℝ) :
    (∃ accept, Rule w accept ∧ GapAt N P w accept ν) ↔
      (∀ r, 0 < w r) ∧ (∑ r, w r) = 1 ∧
      ∀ M : Finset V, M.Nonempty → ∑ r ∈ passingRows N P M, w r ≤ 1 - ν := by
  constructor
  · rintro ⟨_, hr, hp, hg⟩
    exact ⟨hr.pos, hr.total, fun M hm => (passing_weight_le hs hl hr hp M).trans
      (hg _ (graphState_nonzero N M) (graphState_orthogonal N M hm))⟩
  rintro ⟨hpos, hw, h⟩
  refine ⟨fun r => canonical N (P r), ⟨hpos, hw, ?_⟩, ?_, ?_⟩
  · intro r a
    unfold canonical
    split <;> norm_num
  · simpa only [rate, perfect, mul_one] using hw
  · intro ψ hψ ho
    have hn : 0 < normSquared (coeff N ψ) := by
      apply norm_pos
      intro he
      apply hψ
      rw [← synth_coeff N ψ, he]
      funext t
      simp [synth]
    rw [← synth_coeff N ψ, rate_exact hs hl, div_le_iff₀ hn]
    conv_rhs => rw [normSquared, mul_sum]
    refine sum_le_sum fun x _ => ?_
    by_cases hx : (marks x).Nonempty
    · rw [mul_comm (1 - ν)]
      exact mul_le_mul_of_nonneg_left (h _ hx) (Complex.normSq_nonneg _)
    · have hz : coeff N ψ x = 0 := by
        rw [coeff, ket, not_nonempty_iff_eq_empty.mp hx]
        unfold orthogonal at ho
        rw [ho, zero_div]
      rw [hz, map_zero, zero_mul, mul_zero]

#print axioms rate_exact
#print axioms gap_iff

end
end Comb.Quantum

