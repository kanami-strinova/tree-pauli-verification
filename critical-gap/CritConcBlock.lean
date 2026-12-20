import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exponential moments on symmetric groups by revealing one image at a time

We keep the positive and negative exponential sums together. When two
children of a revelation are exchanged, each cross product is bounded by
the same factor exp(2c), and their product is at most the square of the
inductive bound. Symmetrizing then costs at most exp(4c²) per position.
This argument uses only finite sums.
-/
namespace Comb.Critical.Concentration
open Finset Real
noncomputable section
set_option autoImplicit false

variable {c : ℝ}

private theorem cosh_bound (hc : 0 ≤ c) (hc' : c ≤ 1/2) :
    exp (2*c) + exp (-(2*c)) ≤ 2 * exp (4*c^2) := by
  have h : |2*c| ≤ 1 := abs_le.mpr ⟨by linarith,by linarith⟩
  have hn : |-(2*c)| ≤ 1 := by rwa [abs_neg]
  linarith only [(le_abs_self _).trans (abs_exp_sub_one_sub_id_le h),
    (le_abs_self _).trans (abs_exp_sub_one_sub_id_le hn), add_one_le_exp (4*c^2)]

/-- Two crossed products of the moments in a pair of children. -/
theorem cross_bound {a b m : ℝ} (hm : 0 ≤ m) (hc : 0 ≤ c) (hc' : c ≤ 1/2)
    (ha : a ≤ m * exp (2*c)) (hb : b ≤ m * exp (2*c)) (hab : a*b ≤ m^2) :
    a + b ≤ 2 * m * exp (4*c^2) := by
  rcases hm.eq_or_lt with he | hp
  · subst m
    simp only [zero_mul, mul_zero] at ha hb ⊢
    exact add_nonpos ha hb
  calc
    _ ≤ m * (exp (2*c) + exp (-(2*c))) := by
      apply le_of_mul_le_mul_right _ (mul_pos hp (exp_pos (2*c)))
      have hn := mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)
      have he : exp (-(2*c)) * exp (2*c) = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
      linarith only [hn, hab, congrArg (fun x => m^2 * x) he]
    _ ≤ _ := by
      rw [mul_assoc, mul_left_comm 2]
      exact mul_le_mul_of_nonneg_left (cosh_bound hc hc') hp.le

variable {α : Type} [DecidableEq α]
abbrev Perm (α : Type) := Equiv.Perm α

/-- A family with fixed values off the current set of unrevealed inputs,
closed under exchanging any two inputs inside it. -/
structure Block (S : Finset (Perm α)) (U : Finset α) : Prop where
  frozen : ∀ σ ∈ S, ∀ τ ∈ S, ∀ j ∉ U, σ j = τ j
  stable : ∀ σ ∈ S, ∀ j ∈ U, ∀ k ∈ U, σ * Equiv.swap j k ∈ S

/-- Reveal the position of the output y. -/
def fiber (S : Finset (Perm α)) (y i : α) : Finset (Perm α) :=
  S.filter (fun σ => σ.symm y = i)

variable {S : Finset (Perm α)} {U : Finset α} {y i j : α} {σ : Perm α}

@[simp] theorem mem_fiber : σ ∈ fiber S y i ↔ σ ∈ S ∧ y = σ i := by
  simp only [fiber,mem_filter, Equiv.symm_apply_eq]

theorem Block.maps (h : Block S U) (hσ : σ ∈ S) (hi : i ∈ U) :
    ∀ τ ∈ S, τ.symm (σ i) ∈ U := by
  intro τ hτ
  by_contra hn
  have he := h.frozen σ hσ τ hτ _ hn
  rw [Equiv.apply_symm_apply] at he
  exact hn (by rw [σ.injective he]; exact hi)

theorem Block.child (h : Block S U) (y i : α) : Block (fiber S y i) (U.erase i) := by
  constructor
  · intro σ hσ τ hτ j hj
    obtain ⟨hσ,hy⟩ := mem_fiber.mp hσ
    obtain ⟨hτ,hz⟩ := mem_fiber.mp hτ
    by_cases he : j = i
    · subst j; exact hy.symm.trans hz
    exact h.frozen σ hσ τ hτ j fun hu => hj (mem_erase.mpr ⟨he,hu⟩)
  · intro σ hσ j hj k hk
    obtain ⟨hσ,hy⟩ := mem_fiber.mp hσ
    obtain ⟨hji,hj⟩ := mem_erase.mp hj
    obtain ⟨hki,hk⟩ := mem_erase.mp hk
    exact mem_fiber.mpr ⟨h.stable σ hσ j hj k hk, by
      rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hji.symm hki.symm, hy]⟩

theorem Block.switch (h : Block S U) (hi : i ∈ U) (hj : j ∈ U)
    (σ : Perm α) (hσ : σ ∈ fiber S y i) : σ * Equiv.swap i j ∈ fiber S y j := by
  obtain ⟨hσ,hy⟩ := mem_fiber.mp hσ
  exact mem_fiber.mpr ⟨h.stable σ hσ i hi j hj, by
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_right, hy]⟩

theorem Block.reindex (h : Block S U) (hi : i ∈ U) (hj : j ∈ U)
    (y : α) (g : Perm α → ℝ) :
    ∑ σ ∈ fiber S y i, g (σ * Equiv.swap i j) = ∑ σ ∈ fiber S y j, g σ := by
  refine sum_bij' (fun σ _ => σ * Equiv.swap i j) (fun τ _ => τ * Equiv.swap j i)
    (h.switch hi hj) (h.switch hj hi) ?_ ?_ (fun _ _ => rfl)
  · intro σ _
    dsimp only
    rw [Equiv.swap_comm j i, mul_assoc, Equiv.swap_mul_self, mul_one]
  · intro τ _
    dsimp only
    rw [Equiv.swap_comm i j, mul_assoc, Equiv.swap_mul_self, mul_one]

theorem Block.same_card (h : Block S U) (hi : i ∈ U) (hj : j ∈ U) (y : α) :
    (fiber S y i).card = (fiber S y j).card := by
  simpa using h.reindex hi hj y (fun _ => 1)

def score (f : Perm α → ℝ) (c : ℝ) (S : Finset (Perm α)) : ℝ :=
  ∑ σ ∈ S, exp (c * f σ)

variable (f : Perm α → ℝ)
    (hL : ∀ (σ : Perm α) (i j : α), |f (σ * Equiv.swap i j) - f σ| ≤ 2)

omit [DecidableEq α] in
theorem score_nonneg (c : ℝ) (S : Finset (Perm α)) : 0 ≤ score f c S :=
  sum_nonneg fun _ _ => exp_nonneg _

include hL in
theorem Block.compare (h : Block S U) (hi : i ∈ U) (hj : j ∈ U)
    (y : α) (hc : 0 ≤ c) :
    score f c (fiber S y i) ≤ score f c (fiber S y j) * exp (2*c) := by
  unfold score
  rw [← h.reindex hi hj y (fun σ => exp (c*f σ)), sum_mul]
  refine sum_le_sum fun σ _ => ?_
  rw [← exp_add]
  apply exp_le_exp.mpr
  linarith only [mul_le_mul_of_nonneg_left (abs_sub_le_iff.mp (hL σ i j)).2 hc]

#print axioms cross_bound
#print axioms Block.compare
end
end Comb.Critical.Concentration
