import RowMass
import LocalWeight
import Matching

namespace Comb
open Finset
noncomputable section
set_option autoImplicit false

variable {Q V : Type} [Fintype V] [DecidableEq V] [Fintype Q] [AddCommGroup Q]
  [DecidableEq Q] (S : V → Type) [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]

def start (x : V → Q) (p : Sigma S) := x p.1

def sideClass (x g : V → Q) (F : Q × Q → ℕ) : Finset (Sigma S → Q) :=
  univ.filter fun y =>
    (∀ i, ∑ j, y ⟨i,j⟩ = g i) ∧ joint (start S x) y = F

theorem sideClass_weight (x g : V → Q) (F : Q × Q → ℕ)
    (ht : ∀ i, 2 ≤ Fintype.card (S i)) :
    ((sideClass S x g F).card : ℝ) * jointProd F ≤
      Real.sqrt (Fintype.card Q) ^ (Fintype.card (Sigma S) - 2 * Fintype.card V) *
        massProd (start S x) := by
  let f (y : Sigma S → Q) := ∏ i, coeff F (start S x i) (y i)
  let dest := univ.filter (fun y : Sigma S → Q => ∀ i, ∑ j, y ⟨i,j⟩ = g i)
  have hh : sideClass S x g F ⊆ dest := fun _ hy =>
    mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hy).2.1⟩
  have hf : ∀ y, 0 ≤ f y := fun _ => prod_nonneg fun _ _ => coeff_pos _ _ _
  have bound : ∑ y ∈ dest, f y ≤
      Real.sqrt (Fintype.card Q) ^ (Fintype.card (Sigma S) - 2 * Fintype.card V) := by
    rw [Fintype.card_sigma]
    apply le_trans _ (global_weight S (fun i b => coeff F (x i) b) g ht
      (fun i b => coeff_pos F (x i) b) (fun i => coeff_norm F (x i)))
    let e : (Sigma S → Q) ≃ (∀ i, S i → Q) :=
      ⟨fun y i j => y ⟨i,j⟩, fun y p => y p.1 p.2, fun _ => rfl, fun _ => rfl⟩
    unfold dest
    rw [sum_filter, sum_filter, ← e.sum_comp]
    refine le_of_eq (sum_congr rfl fun y _ => ?_)
    unfold f
    rw [Fintype.prod_sigma]
    rfl
  have hp : 0 ≤ massProd (start S x) := prod_nonneg fun _ _ => Real.sqrt_nonneg _
  calc
    _ = ∑ _y ∈ sideClass S x g F, jointProd F := by rw [sum_const, nsmul_eq_mul]
    _ = (∑ y ∈ sideClass S x g F, f y) * massProd (start S x) := by
      rw [sum_mul]
      exact sum_congr rfl fun y hy =>
        (coeff_identity (start S x) y F (mem_filter.mp hy).2.2).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right
      ((sum_le_sum_of_subset_of_nonneg hh fun y _ _ => hf y).trans bound) hp

end
end Comb
