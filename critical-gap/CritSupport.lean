import CritBasis
namespace Comb.Quantum
open Finset
open scoped ComplexConjugate
noncomputable section
set_option autoImplicit false

variable {V : Type} [Fintype V] [DecidableEq V]


private def phase (p : Axis) (a x y : Bit) : ℂ :=
  if p = .Z then sign (a * y) else bra p a x

private theorem phase_identity (p : Axis) (a b x y : Bit)
    (hc : match p with
      | .X => y = 0
      | .Y => y = x
      | .Z => x = 0) :
    sign (b * y) * bra p a (b + x) = phase p a x y * bra p a b := by
  cases p <;> simp only at hc <;>
    rcases bit_cases a with rfl | rfl <;> rcases bit_cases b with rfl | rfl <;>
    rcases bit_cases x with rfl | rfl <;> rcases bit_cases y with rfl | rfl <;>
      simp [phase, bra, sign, add_self_binary, Complex.I_mul_I] at hc ⊢

variable {N : V → Finset V} {p : V → Axis}

private def character (N : V → Finset V) (p : V → Axis) (a x : V → Bit) : ℂ :=
  sign (quadratic N x) * ∏ i, phase (p i) (a i) (x i) (neighbor N x i)

private theorem eigen_amp (hs : ∀ i j, j ∈ N i ↔ i ∈ N j) (hl : ∀ i, i ∉ N i)
    (a x : V → Bit) (hc : Compatible N p x) (M : Finset V) :
    amp p (graphState N M) a =
      sign (∑ i ∈ M, x i) * character N p a x * amp p (graphState N M) a := by
  unfold amp graphState
  rw [mul_sum]
  refine (Equiv.sum_comp (Equiv.addRight x) (fun t =>
    sign (marked N M t) * ∏ i, bra (p i) (a i) (t i))).symm.trans ?_
  refine sum_congr rfl fun t _ => ?_
  change sign (marked N M (t + x)) * (∏ i, bra (p i) (a i) (t i + x i)) = _
  have he : sign (marked N M (t + x)) =
      sign (∑ i ∈ M, x i) * sign (quadratic N x) *
        (∏ i, sign (t i * neighbor N x i)) * sign (marked N M t) := by
    rw [← sign_sum, ← sign_add, ← sign_add, ← marked_shift hs hl, ← sign_add,
      add_assoc, add_self_binary, add_zero]
  have hf : (∏ i, sign (t i * neighbor N x i)) * (∏ i, bra (p i) (a i) (t i + x i)) =
      (∏ i, phase (p i) (a i) (x i) (neighbor N x i)) * ∏ i, bra (p i) (a i) (t i) := by
    rw [← prod_mul_distrib, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => phase_identity _ _ _ _ _ ?_
    have hi := hc i
    cases hp : p i <;> simp only [hp, neighbor] at hi ⊢ <;> exact hi
  rw [he, character]
  rw [mul_right_comm _ (sign (marked N M t)), mul_assoc _ (∏ i, sign _), hf]
  ac_rfl

theorem amp_vanish (hs : ∀ i j, j ∈ N i ↔ i ∈ N j) (hl : ∀ i, i ∉ N i)
    (a : V → Bit) (ha : amp p (graphState N ∅) a ≠ 0)
    (M : Finset V) (hm : ¬ Passes N p M) : amp p (graphState N M) a = 0 := by
  unfold Passes at hm
  push_neg at hm
  obtain ⟨x, hx, hm⟩ := hm
  have h := eigen_amp hs hl a x hx ∅
  rw [sum_empty, sign_zero, one_mul] at h
  have hch : character N p a x = 1 := mul_right_cancel₀ ha (h.symm.trans (one_mul _).symm)
  have h' := eigen_amp hs hl a x hx M
  rw [hch, mul_one, sign, if_neg hm, neg_one_mul] at h'
  have hz := eq_neg_iff_add_eq_zero.mp h'
  rw [← two_mul] at hz
  exact (mul_eq_zero.mp hz).resolve_left two_ne_zero

end
end Comb.Quantum

