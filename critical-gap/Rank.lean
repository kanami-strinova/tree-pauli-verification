import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Binary support independence bounds the rank

The support of a nonzero binary coefficient vector is a nonempty set.
Its linear combination is the unweighted sum on that support.
-/

namespace Comb

open Finset

set_option autoImplicit false

theorem binary_indepOn {V X : Type} (A : V → X → ZMod 2) (T : Finset V)
    (hind : ∀ S : Finset V, S ⊆ T → S.Nonempty → (∑ i ∈ S, A i) ≠ 0) :
    LinearIndepOn (ZMod 2) A (T : Set V) := by
  apply linearIndepOn_iff'.mpr
  intro U f hU hsum i hi
  by_contra hfi
  let S := U.filter fun j => f j ≠ 0
  have hST : S ⊆ T := fun _ hj => hU (mem_filter.mp hj).1
  apply hind S hST ⟨i, mem_filter.mpr ⟨hi, hfi⟩⟩
  calc
    ∑ j ∈ S, A j = ∑ j ∈ U, f j • A j := by
      unfold S
      rw [sum_filter]
      refine sum_congr rfl ?_
      intro j _
      by_cases hj : f j = 0
      · simp [hj]
      · have hone : f j = 1 := (by decide : ∀ a : ZMod 2, a ≠ 0 → a = 1) _ hj
        rw [if_pos hj, hone, one_smul]
    _ = 0 := hsum

theorem indep_rank {V X : Type} [Fintype X] (A : V → X → ZMod 2) (C T : Finset V)
    (hsub : T ⊆ C) (hind : ∀ S : Finset V, S ⊆ T → S.Nonempty → (∑ i ∈ S, A i) ≠ 0) :
    T.card ≤ Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (A '' (C : Set V))) := by
  classical
  have hlin : LinearIndependent (ZMod 2) (fun i : T => A i) := binary_indepOn A T hind
  rw [← Fintype.card_coe T, ← finrank_span_eq_card hlin]
  apply Submodule.finrank_mono
  apply Submodule.span_mono
  rintro _ ⟨i, rfl⟩
  exact ⟨i, hsub i.property, rfl⟩

#print axioms binary_indepOn
#print axioms indep_rank

end Comb
