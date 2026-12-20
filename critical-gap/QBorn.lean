import Qubit

/-!
# From the computational amplitudes to a compatible-index expansion

The graph state is defined by putting a controlled-Z phase on each occupied
edge of the uniform superposition. The marked state additionally has a
Z phase on the marked sites. We evaluate the squared overlap with a product
measurement bra, without assuming a stabilizer expansion or a support rule.
-/

namespace Comb.Quantum
open Finset
open scoped ComplexConjugate
noncomputable section
set_option autoImplicit false

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The summand in the computational basis expansion of the overlap. -/
def term (N : V → Finset V) (p : V → Axis) (M : Finset V) (a t : V → Bit) : ℂ :=
  sign (marked N M t) * ∏ i, bra (p i) (a i) (t i)

/-- Squared norms of the unnormalised graph state and product bra. -/
def denominator (p : V → Axis) : ℝ :=
  2 ^ Fintype.card V * ∏ i, weight (p i)

/-- Born probability for readout a in setting p on the marked graph state. -/
def born (N : V → Finset V) (p : V → Axis) (M : Finset V) (a : V → Bit) : ℝ :=
  Complex.normSq (∑ t, term N p M a t) / denominator p

omit [DecidableEq V] in
theorem denominator_pos (p : V → Axis) : 0 < denominator p :=
  by
    classical
    apply mul_pos (pow_pos (by norm_num : (0 : ℝ) < 2) _)
    induction (univ : Finset V) using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih => rw [prod_insert hi]; exact mul_pos (weight_pos _) ih

theorem born_nonneg (N : V → Finset V) (p : V → Axis) (M : Finset V) (a : V → Bit) :
    0 ≤ born N p M a :=
  div_nonneg (Complex.normSq_nonneg _) (denominator_pos _).le

/-- Reindex the two computational strings by t and the offset x. -/
private theorem shift_sum (f : (V → Bit) → ℂ) :
    (Complex.normSq (∑ t, f t) : ℂ) = ∑ x, ∑ t, f (t + x) * conj (f t) := by
  rw [← Complex.mul_conj, map_sum, mul_sum, sum_comm (f := fun x t => f (t + x) * conj (f t))]
  refine sum_congr rfl fun t _ => ?_
  rw [← sum_mul]
  exact congrArg (· * conj (f t)) (Equiv.sum_comp (Equiv.addLeft t) f).symm

variable {N : V → Finset V}

/-- Factor the sum at each offset into its sign and one local trace per site. -/
private theorem offset_trace (hs : ∀ i j, j ∈ N i ↔ i ∈ N j) (hl : ∀ i, i ∉ N i)
    (p : V → Axis) (M : Finset V) (a x : V → Bit) :
    (∑ t, term N p M a (t + x) * conj (term N p M a t)) =
      sign (∑ i ∈ M, x i) * sign (quadratic N x) *
        ∏ i, traceBit (p i) (a i) (x i) (neighbor N x i) := by
  unfold traceBit
  rw [Fintype.prod_sum, mul_sum]
  refine sum_congr rfl fun t _ => ?_
  have hphase : sign (marked N M (t + x)) * sign (marked N M t) =
      sign (∑ i ∈ M, x i) * sign (quadratic N x) *
        ∏ i, sign (t i * neighbor N x i) := by
    rw [← sign_add, marked_shift hs hl, sign_add, sign_add, sign_sum univ]
  unfold term
  rw [map_mul, conj_sign, map_prod, mul_mul_mul_comm, hphase]
  simp only [Pi.add_apply, prod_mul_distrib]
  ac_rfl

/-- The full signed Pauli sum, before dropping zero factors. -/
theorem born_sum (hs : ∀ i j, j ∈ N i ↔ i ∈ N j) (hl : ∀ i, i ∉ N i)
    (p : V → Axis) (M : Finset V) (a : V → Bit) :
    (born N p M a : ℂ) * denominator p =
      ∑ x : V → Bit, sign (∑ i ∈ M, x i) * sign (quadratic N x) *
        ∏ i, traceBit (p i) (a i) (x i) (neighbor N x i) := by
  rw [← Complex.ofReal_mul, born, div_mul_cancel₀ _ (denominator_pos p).ne', shift_sum]
  exact sum_congr rfl fun x _ => offset_trace hs hl p M a x

#print axioms born_sum

omit [DecidableEq V] in
theorem trace_zero_of_incompatible {p : V → Axis} {x : V → Bit}
    (h : ¬ Compatible N p x) (a : V → Bit) :
    (∏ i, traceBit (p i) (a i) (x i) (neighbor N x i)) = 0 := by
  obtain ⟨i, hi⟩ := not_forall.mp h
  apply prod_eq_zero (mem_univ i)
  rw [traceBit_formula]
  cases he : p i <;> simp only [he] at hi ⊢ <;> exact if_neg hi

open scoped Classical in
/-- Compatibility follows from the local trace calculation. The sign of each
remaining term depends on the error M only through the binary marked parity. -/
theorem born_compatible_sum (hs : ∀ i j, j ∈ N i ↔ i ∈ N j) (hl : ∀ i, i ∉ N i)
    (p : V → Axis) (M : Finset V) (a : V → Bit) :
    (born N p M a : ℂ) * denominator p =
      ∑ x : V → Bit with Compatible N p x, sign (∑ i ∈ M, x i) * sign (quadratic N x) *
        ∏ i, traceBit (p i) (a i) (x i) (neighbor N x i) := by
  rw [born_sum hs hl]
  symm
  apply sum_subset (filter_subset _ _)
  intro x hx hn
  have h : ¬ Compatible N p x := fun h => hn (mem_filter.mpr ⟨hx, h⟩)
  rw [trace_zero_of_incompatible h, mul_zero]

/-- Passing implies equality of the full readout distributions. -/
theorem born_eq_of_passes (hs : ∀ i j, j ∈ N i ↔ i ∈ N j) (hl : ∀ i, i ∉ N i)
    {p : V → Axis} {M : Finset V} (hp : Passes N p M) (a : V → Bit) :
    born N p M a = born N p ∅ a := by
  classical
  apply Complex.ofReal_injective
  apply mul_right_cancel₀ (show (denominator p : ℂ) ≠ 0 from
    Complex.ofReal_ne_zero.mpr (denominator_pos p).ne')
  rw [born_compatible_sum hs hl, born_compatible_sum hs hl]
  refine sum_congr rfl fun x hx => ?_
  rw [hp x (mem_filter.mp hx).2, sum_empty]

/-- All outcomes together contribute zero at every nonzero offset. -/
private theorem trace_sum (p : V → Axis) (x : V → Bit) :
    (∑ a : V → Bit, ∏ i, traceBit (p i) (a i) (x i) (neighbor N x i)) =
      if x = 0 then (denominator p : ℂ) else 0 := by
  rw [← Fintype.prod_sum (fun i a => traceBit (p i) a (x i) (neighbor N x i))]
  simp only [traceBit_sum]
  by_cases hx : x = 0
  · subst x
    simp [neighbor, denominator, prod_mul_distrib]
  · rw [if_neg hx]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
    apply prod_eq_zero (mem_univ i)
    exact if_neg (fun h => hi h.1)

theorem sum_born (hs : ∀ i j, j ∈ N i ↔ i ∈ N j) (hl : ∀ i, i ∉ N i)
    (p : V → Axis) (M : Finset V) : ∑ a, born N p M a = 1 := by
  apply Complex.ofReal_injective
  apply mul_right_cancel₀ (show (denominator p : ℂ) ≠ 0 from
    Complex.ofReal_ne_zero.mpr (denominator_pos p).ne')
  rw [Complex.ofReal_sum, sum_mul, Complex.ofReal_one, one_mul]
  simp_rw [born_sum hs hl]
  rw [sum_comm]
  simp_rw [← mul_sum, trace_sum]
  simp [quadratic]

#print axioms born_compatible_sum
#print axioms born_eq_of_passes
#print axioms sum_born

end
end Comb.Quantum
