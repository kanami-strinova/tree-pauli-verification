import QState

/-!
# Perfect-completeness reduction for graph-state verification

Measurements are product Pauli settings chosen with positive real weights.
The accept probability may be an arbitrary randomized function of the row
and its entire outcome. The proof first uses only the marked graph states.
It then obtains those tests from the variational gap bound on the whole
orthogonal complement.
-/

namespace Comb.Quantum
open Finset
noncomputable section
set_option autoImplicit false

variable {V R : Type} [Fintype V] [DecidableEq V] [Fintype R]
    {N : V → Finset V} {P : R → V → Axis} {w : R → ℝ}
    {accept : R → (V → Bit) → ℝ}

/-- Row weights and conditional classical acceptance probabilities. -/
structure Rule (w : R → ℝ) (accept : R → (V → Bit) → ℝ) : Prop where
  pos : ∀ r, 0 < w r
  total : ∑ r, w r = 1
  valid : ∀ r a, 0 ≤ accept r a ∧ accept r a ≤ 1

def rowRate (p : V → Axis) (f : (V → Bit) → ℝ) (ψ : State V) : ℝ :=
  ∑ a, readout ψ p a * f a

def rate (P : R → V → Axis) (w : R → ℝ) (accept : R → (V → Bit) → ℝ) (ψ : State V) : ℝ :=
  ∑ r, w r * rowRate (P r) (accept r) ψ

private theorem row_upper (hs : ∀ i j, j ∈ N i ↔ i ∈ N j) (hl : ∀ i, i ∉ N i)
    (h : Rule w accept) (p : V → Axis) (r : R) :
    rowRate p (accept r) (graphState N ∅) ≤ 1 := by
  unfold rowRate
  simp_rw [graphState_readout]
  calc
    _ ≤ ∑ a, born N p ∅ a := sum_le_sum fun a _ =>
      mul_le_of_le_one_right (born_nonneg N p ∅ a) (h.valid r a).2
    _ = 1 := sum_born hs hl _ _

/-- Perfect completeness on average forces perfect completeness in each row. -/
theorem row_perfect (hs : ∀ i j, j ∈ N i ↔ i ∈ N j) (hl : ∀ i, i ∉ N i)
    (h : Rule w accept) (hc : rate P w accept (graphState N ∅) = 1) (r : R) :
    rowRate (P r) (accept r) (graphState N ∅) = 1 := by
  let f := fun s => rowRate (P s) (accept s) (graphState N ∅)
  have hnn (s : R) (_ : s ∈ univ) : 0 ≤ w s * (1 - f s) :=
    mul_nonneg (h.pos s).le (sub_nonneg.mpr (row_upper hs hl h _ _))
  have hz : (∑ s, w s * (1 - f s)) = 0 := by
    simp only [mul_sub, mul_one, sum_sub_distrib, h.total]
    exact sub_eq_zero.mpr hc.symm
  have he := (sum_eq_zero_iff_of_nonneg hnn).mp hz r (mem_univ r)
  exact (sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (h.pos r).ne')).symm

/-- Every passing row has exactly the target's distribution, so the total
weight of passing rows is bounded above by the actual average acceptance. -/
theorem passing_weight_le (hs : ∀ i j, j ∈ N i ↔ i ∈ N j) (hl : ∀ i, i ∉ N i)
    (h : Rule w accept) (hc : rate P w accept (graphState N ∅) = 1) (M : Finset V) :
    ∑ r ∈ passingRows N P M, w r ≤ rate P w accept (graphState N M) := by
  unfold rate
  refine le_trans (le_of_eq (sum_congr (s₂ := passingRows N P M) rfl ?_))
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) ?_)
  · intro r hr
    have he : rowRate (P r) (accept r) (graphState N M) =
        rowRate (P r) (accept r) (graphState N ∅) := by
      unfold rowRate
      simp_rw [graphState_readout, born_eq_of_passes hs hl (mem_passingRows.mp hr)]
    rw [he, row_perfect hs hl h hc, mul_one]
  · intro r _ _
    apply mul_nonneg (h.pos r).le
    unfold rowRate
    simp_rw [graphState_readout]
    exact sum_nonneg fun a _ => mul_nonneg (born_nonneg N _ M a) (h.valid r a).1

theorem optimal_of_marked (hs : ∀ i j, j ∈ N i ↔ i ∈ N j) (hl : ∀ i, i ∉ N i)
    (h : Rule w accept) (hc : rate P w accept (graphState N ∅) = 1)
    (hm : ∀ M : Finset V, M.Nonempty → rate P w accept (graphState N M) ≤ 1 / 3) :
    Optimal N P w :=
  ⟨h.pos, h.total, fun M hM => (passing_weight_le hs hl h hc M).trans (hm M hM)⟩

/-- Variational formulation of a verification gap of at least two thirds,
using pure states represented by arbitrary nonzero amplitude vectors. -/
def Gap (N : V → Finset V) (P : R → V → Axis) (w : R → ℝ)
    (accept : R → (V → Bit) → ℝ) : Prop :=
  rate P w accept (graphState N ∅) = 1 ∧
  ∀ ψ : State V, ψ ≠ 0 → orthogonal ψ (graphState N ∅) → rate P w accept ψ ≤ 1 / 3

theorem optimal_of_gap (hs : ∀ i j, j ∈ N i ↔ i ∈ N j) (hl : ∀ i, i ∉ N i)
    (h : Rule w accept) (hg : Gap N P w accept) : Optimal N P w :=
  optimal_of_marked hs hl h hg.1 fun M hM =>
    hg.2 _ (graphState_nonzero N M) (graphState_orthogonal N M hM)

#print axioms row_perfect
#print axioms passing_weight_le
#print axioms optimal_of_marked
#print axioms optimal_of_gap

end
end Comb.Quantum
