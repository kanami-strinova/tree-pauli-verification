import CritConcMoment

/-!
Uniform permutation concentration for two separated sets. Right and left
composition by a transposition give the same Lipschitz condition.
-/
namespace Comb.Critical
open Finset Real Concentration
noncomputable section
set_option autoImplicit false

variable {α : Type} [Fintype α] [DecidableEq α]

omit [Fintype α] [DecidableEq α] in
private theorem separated_scores (f : Equiv.Perm α → ℝ)
    (A B : Finset (Equiv.Perm α)) {t c : ℝ}
    (hAB : ∀ a ∈ A, ∀ b ∈ B, t ≤ f b - f a) (hc : 0 ≤ c) :
    (A.card : ℝ) * B.card * exp (c*t) ≤ score f c B * score f (-c) A := by
  calc
    _ = ∑ a ∈ A, ∑ _b ∈ B, exp (c*t) := by
      rw [sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_assoc]
    _ ≤ ∑ a ∈ A, ∑ b ∈ B, exp (c*f b) * exp (-c*f a) := by
      refine sum_le_sum fun a ha => sum_le_sum fun b hb => ?_
      rw [← exp_add, neg_mul, ← sub_eq_add_neg, ← mul_sub]
      exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hAB a ha b hb) hc)
    _ = _ := by simp only [score, ← sum_mul, ← mul_sum]

/-- The stronger coefficient 4 comes from pairing opposite exponential
moments at every step of the revelation. The statement includes c = 0. -/
theorem perm_concentration_strong (f : Equiv.Perm α → ℝ)
    (hL : ∀ (σ : Equiv.Perm α) (i j : α), |f (σ * Equiv.swap i j) - f σ| ≤ 2)
    (A B : Finset (Equiv.Perm α)) {t c : ℝ}
    (hAB : ∀ a ∈ A, ∀ b ∈ B, t ≤ f b - f a) (hc : 0 ≤ c) (hc' : c ≤ 1/2) :
    (A.card : ℝ) * B.card * exp (c*t - 4*c^2*Fintype.card α) ≤
      (Fintype.card (Equiv.Perm α) : ℝ)^2 := by
  have hu : Block (univ : Finset (Equiv.Perm α)) univ :=
    ⟨fun _ _ _ _ j hj => (hj (mem_univ j)).elim, fun _ _ _ _ _ _ => mem_univ _⟩
  have hb := Concentration.bound f hL hc hc' hu
  unfold Bound at hb
  rw [card_univ, card_univ] at hb
  have hsub (S : Finset (Equiv.Perm α)) (x : ℝ) :
      score f x S ≤ score f x univ :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => exp_nonneg _
  rw [exp_sub, ← mul_div_assoc, div_le_iff₀ (exp_pos _)]
  exact (separated_scores f A B hAB hc).trans
    ((mul_le_mul (hsub B c) (hsub A (-c)) (score_nonneg _ _ _) (score_nonneg _ _ _)).trans hb)

/-- A relaxed form with room in both the exponent and parameter range. -/
theorem perm_concentration (f : Equiv.Perm α → ℝ)
    (hL : ∀ (σ : Equiv.Perm α) (i j : α), |f (σ * Equiv.swap i j) - f σ| ≤ 2)
    (A B : Finset (Equiv.Perm α)) {t c : ℝ}
    (hAB : ∀ a ∈ A, ∀ b ∈ B, t ≤ f b - f a) (hc : 0 < c) (hc' : c ≤ 1/8) :
    (A.card : ℝ) * B.card * exp (c*t - 16*c^2*Fintype.card α) ≤
      (Fintype.card (Equiv.Perm α) : ℝ)^2 := by
  refine le_trans ?_ (perm_concentration_strong f hL A B hAB hc.le (by linarith))
  refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr (sub_le_sub_left ?_ _)) (by positivity)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)) (Nat.cast_nonneg _)

omit [Fintype α] in
theorem swap_bound_of_left (f : Equiv.Perm α → ℝ)
    (hL : ∀ (σ : Equiv.Perm α) (i j : α), |f (Equiv.swap i j * σ) - f σ| ≤ 2)
    (σ : Equiv.Perm α) (i j : α) : |f (σ * Equiv.swap i j) - f σ| ≤ 2 := by
  have he : σ * Equiv.swap i j = Equiv.swap (σ i) (σ j) * σ := by
    ext x
    simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def, σ.injective.eq_iff, apply_ite σ]
  rw [he]
  exact hL _ _ _

theorem perm_concentration_left (f : Equiv.Perm α → ℝ)
    (hL : ∀ (σ : Equiv.Perm α) (i j : α), |f (Equiv.swap i j * σ) - f σ| ≤ 2)
    (A B : Finset (Equiv.Perm α)) {t c : ℝ}
    (hAB : ∀ a ∈ A, ∀ b ∈ B, t ≤ f b - f a) (hc : 0 < c) (hc' : c ≤ 1/8) :
    (A.card : ℝ) * B.card * exp (c*t - 16*c^2*Fintype.card α) ≤
      (Fintype.card (Equiv.Perm α) : ℝ)^2 :=
  perm_concentration f (swap_bound_of_left f hL) A B hAB hc hc'

#print axioms perm_concentration_strong
#print axioms perm_concentration
#print axioms perm_concentration_left
end
end Comb.Critical
