import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod

/-!
# Counting bipartite pairings with prescribed endpoint labels

A color-preserving bijection restricts to a bijection on each color class.
Conversely, these restrictions can be chosen independently and glued.
For a port on either side the color is the ordered pair of labels, with
the left endpoint always listed first.
-/

namespace Comb

open Finset

variable {L R B Q : Type*}

section Colors

variable (f : L → B) (g : R → B)

/-- Restrict a matching to each color class, or glue its restrictions. -/
def colorEquivFibers :
    {σ : L ≃ R // ∀ i, g (σ i) = f i} ≃
      ((t : B) → ({i // f i = t} ≃ {j // g j = t})) where
  toFun σ _ := σ.val.subtypeEquiv fun i => by rw [σ.property i]
  invFun e := ⟨Equiv.ofFiberEquiv e, Equiv.ofFiberEquiv_map e⟩
  left_inv σ := by
    apply Subtype.ext
    apply Equiv.ext
    intro i
    rfl
  right_inv e := by
    funext t
    apply Equiv.ext
    rintro ⟨i, rfl⟩
    rfl

variable [Fintype L] [Fintype R] [DecidableEq B]

/-- Matching is possible exactly when all color frequencies agree. -/
theorem color_matching_iff :
    (∃ σ : L ≃ R, ∀ i, g (σ i) = f i) ↔
      ∀ t : B, #{i : L | f i = t} = #{j : R | g j = t} := by
  constructor
  · rintro ⟨σ, hσ⟩ t
    rw [← Fintype.card_subtype, ← Fintype.card_subtype]
    exact Fintype.card_congr (colorEquivFibers f g ⟨σ, hσ⟩ t)
  · intro h
    have hc (t : B) : Fintype.card {i // f i = t} = Fintype.card {j // g j = t} := by
      rw [Fintype.card_subtype, Fintype.card_subtype, h t]
    let σ := (colorEquivFibers f g).symm fun t => Fintype.equivOfCardEq (hc t)
    exact ⟨σ.val, σ.property⟩

variable [Fintype B] [DecidableEq L] [DecidableEq R]

/-- When a matching exists, every color contributes its own factorial. -/
theorem color_matching_count_eq (h : ∃ σ : L ≃ R, ∀ i, g (σ i) = f i) :
    #{σ : L ≃ R | ∀ i, g (σ i) = f i} = ∏ t : B, (#{i : L | f i = t}).factorial := by
  obtain ⟨σ, hσ⟩ := h
  rw [← Fintype.card_subtype, Fintype.card_congr (colorEquivFibers f g), Fintype.card_pi]
  refine prod_congr rfl fun t _ => ?_
  rw [Fintype.card_equiv (colorEquivFibers f g ⟨σ, hσ⟩ t), Fintype.card_subtype]

/-- The factorial product remains an upper bound without any feasibility assumption. -/
theorem color_matching_count_le :
    #{σ : L ≃ R | ∀ i, g (σ i) = f i} ≤ ∏ t : B, (#{i : L | f i = t}).factorial := by
  by_cases h : ∃ σ : L ≃ R, ∀ i, g (σ i) = f i
  · exact (color_matching_count_eq f g h).le
  · have he : (univ.filter fun σ : L ≃ R => ∀ i, g (σ i) = f i) = ∅ :=
      filter_eq_empty_iff.mpr fun σ _ hσ => h ⟨σ, hσ⟩
    rw [he, card_empty]
    exact Nat.zero_le _

end Colors

section Ports

variable (a : L → Q) (b : R → Q) (u : L → Q) (v : R → Q)

/-- The two endpoint requirements are a single color-preservation condition. -/
theorem matching_iff_color (σ : L ≃ R) :
    ((∀ i, b (σ i) = u i) ∧ ∀ j, a (σ.symm j) = v j) ↔
      ∀ i, (v (σ i), b (σ i)) = (a i, u i) := by
  constructor
  · intro h i
    exact Prod.ext (by simpa using (h.2 (σ i)).symm) (h.1 i)
  · intro h
    refine ⟨fun i => congrArg Prod.snd (h i), fun j => ?_⟩
    simpa using (congrArg Prod.fst (h (σ.symm j))).symm

variable [Fintype L] [Fintype R] [DecidableEq Q]

/-- The left and right tables must agree cell by cell, and this suffices. -/
theorem matching_iff_records :
    (∃ σ : L ≃ R, (∀ i, b (σ i) = u i) ∧ ∀ j, a (σ.symm j) = v j) ↔
      ∀ t : Q × Q, #{i : L | (a i, u i) = t} = #{j : R | (v j, b j) = t} := by
  simp_rw [matching_iff_color a b u v]
  exact color_matching_iff (fun i => (a i, u i)) (fun j => (v j, b j))

variable [Fintype Q] [DecidableEq L] [DecidableEq R]

/-- Exact count of compatible bipartite pairings if one exists. -/
theorem matching_count_eq
    (h : ∃ σ : L ≃ R, (∀ i, b (σ i) = u i) ∧ ∀ j, a (σ.symm j) = v j) :
    #{σ : L ≃ R | (∀ i, b (σ i) = u i) ∧ ∀ j, a (σ.symm j) = v j} =
      ∏ t : Q × Q, (#{i : L | (a i, u i) = t}).factorial := by
  simp_rw [matching_iff_color a b u v] at h ⊢
  exact color_matching_count_eq (fun i => (a i, u i)) (fun j => (v j, b j)) h

/-- Upper bound including incompatible tables and sides of different sizes. -/
theorem matching_count_le :
    #{σ : L ≃ R | (∀ i, b (σ i) = u i) ∧ ∀ j, a (σ.symm j) = v j} ≤
      ∏ t : Q × Q, (#{i : L | (a i, u i) = t}).factorial := by
  simp_rw [matching_iff_color a b u v]
  exact color_matching_count_le (fun i => (a i, u i)) (fun j => (v j, b j))

end Ports

#print axioms color_matching_iff
#print axioms color_matching_count_eq
#print axioms color_matching_count_le
#print axioms matching_iff_records
#print axioms matching_count_eq
#print axioms matching_count_le

end Comb
