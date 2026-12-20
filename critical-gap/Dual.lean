import Rank
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# From a binary label matrix to a space of vertex functions

Evaluate every linear functional on the span of the labels at every labelled
vertex. The resulting space has the rank of the label matrix. Its coordinate
functionals satisfy exactly the same linear relations as the labels.
-/

namespace Comb

open Finset
noncomputable section
set_option autoImplicit false

variable {V X : Type} (A : V → X → ZMod 2) (C : Finset V)

abbrev labelSpan := Submodule.span (ZMod 2) (A '' (C : Set V))

def coreLabel (i : C) : labelSpan A C :=
  ⟨A i, Submodule.subset_span ⟨i, i.property, rfl⟩⟩

def dualEval : Module.Dual (ZMod 2) (labelSpan A C) →ₗ[ZMod 2] (C → ZMod 2) where
  toFun φ i := φ (coreLabel A C i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Agreement on the labels forces agreement on their entire span. -/
theorem dualEval_injective : Function.Injective (dualEval A C) := by
  intro φ ψ h
  apply LinearMap.ext
  rintro ⟨x, hx⟩
  refine Submodule.span_induction
    (p := fun y hy => φ ⟨y, hy⟩ = ψ ⟨y, hy⟩) ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨i, hi, rfl⟩
    exact congrFun h ⟨i, hi⟩
  · change φ 0 = ψ 0
    rw [map_zero, map_zero]
  · intro a b ha hb ea eb
    change φ (⟨a, ha⟩ + ⟨b, hb⟩) = ψ (⟨a, ha⟩ + ⟨b, hb⟩)
    rw [map_add, map_add, ea, eb]
  · intro z a ha ea
    change φ (z • ⟨a, ha⟩) = ψ (z • ⟨a, ha⟩)
    rw [map_smul, map_smul, ea]

def dualSpace : Submodule (ZMod 2) (C → ZMod 2) := LinearMap.range (dualEval A C)

theorem dualSpace_finrank :
    Module.finrank (ZMod 2) (dualSpace A C) = Module.finrank (ZMod 2) (labelSpan A C) :=
  (LinearMap.finrank_range_of_inj (dualEval_injective A C)).trans Subspace.dual_finrank_eq

/-- One fixed coefficient works simultaneously for all vectors in the space. -/
theorem dualSpace_sum_iff (S : Finset C) (i : C) (z : ZMod 2) :
    (∀ x ∈ dualSpace A C, (∑ j ∈ S, x j) = z * x i) ↔
      (∑ j ∈ S, A j) = z • A i := by
  have he : ((∑ j ∈ S, coreLabel A C j) = z • coreLabel A C i) ↔
      (∑ j ∈ S, A j) = z • A i := by
    rw [Subtype.ext_iff, Submodule.coe_sum, Submodule.coe_smul]
    rfl
  rw [← he]
  constructor
  · intro h
    apply Module.eval_apply_injective (ZMod 2)
    apply LinearMap.ext
    intro φ
    change φ (∑ j ∈ S, coreLabel A C j) = φ (z • coreLabel A C i)
    rw [map_sum, map_smul]
    exact h _ (LinearMap.mem_range_self (dualEval A C) φ)
  · intro h x hx
    obtain ⟨φ, rfl⟩ := LinearMap.mem_range.mp hx
    change (∑ j ∈ S, φ (coreLabel A C j)) = z • φ (coreLabel A C i)
    rw [← map_sum, h, map_smul]

/-- A coordinate expressed as a linear functional on the subspace. -/
def coord {I : Type} (W : Submodule (ZMod 2) (I → ZMod 2)) (i : I) :
    Module.Dual (ZMod 2) W :=
  (LinearMap.proj i).comp W.subtype

@[simp] theorem coord_apply {I : Type} (W : Submodule (ZMod 2) (I → ZMod 2))
    (i : I) (x : W) : coord W i x = x.val i := rfl

theorem dualSpace_coord_eq_iff (i j : C) :
    coord (dualSpace A C) i = coord (dualSpace A C) j ↔ A i = A j := by
  rw [LinearMap.ext_iff]
  simp only [coord_apply, SetLike.forall]
  simpa only [sum_singleton, one_mul, one_smul] using dualSpace_sum_iff A C {i} j 1

theorem dualSpace_coord_zero_iff (i : C) :
    coord (dualSpace A C) i = 0 ↔ A i = 0 := by
  rw [LinearMap.ext_iff]
  simp only [coord_apply, SetLike.forall, LinearMap.zero_apply]
  simpa only [sum_singleton, zero_mul, zero_smul] using dualSpace_sum_iff A C {i} i 0

open scoped Classical in
/-- Multiplicity bounds for the labels transfer to all coordinate functionals,
including those which never occur. -/
theorem dualSpace_mult [Fintype X] (n : ℕ)
    (hm : ∀ a, (C.filter fun i => A i = a).card ^ 2 ≤ n)
    (φ : Module.Dual (ZMod 2) (dualSpace A C)) :
    (univ.filter fun i : C => coord (dualSpace A C) i = φ).card ^ 2 ≤ n := by
  let T := univ.filter fun i : C => coord (dualSpace A C) i = φ
  change T.card ^ 2 ≤ n
  rcases T.eq_empty_or_nonempty with he | ⟨i, hi⟩
  · simp [he]
  refine (Nat.pow_le_pow_left ?_ 2).trans (hm (A i))
  refine card_le_card_of_injOn Subtype.val ?_ (fun _ _ _ _ h => Subtype.ext h)
  intro j hj
  exact mem_filter.mpr ⟨j.property, (dualSpace_coord_eq_iff A C j i).mp
    ((mem_filter.mp hj).2.trans (mem_filter.mp hi).2.symm)⟩

/-- A single diagonal, chosen from the label equations, works on all of W. -/
theorem dualSpace_diagonal [DecidableEq V] (N : V → Finset V)
    (heq : ∀ i ∈ C, (∑ j ∈ C ∩ N i, A j) = 0 ∨ (∑ j ∈ C ∩ N i, A j) = A i) :
    ∃ z : C → ZMod 2, ∀ i : C, ∀ x ∈ dualSpace A C,
      (∑ j ∈ (C ∩ N i).subtype (· ∈ C), x j) = z i * x i := by
  have hex (i : C) : ∃ z : ZMod 2, (∑ j ∈ C ∩ N i, A j) = z • A i := by
    rcases heq i i.property with h | h
    · exact ⟨0, by rw [h, zero_smul]⟩
    · exact ⟨1, by rw [h, one_smul]⟩
  let z (i : C) := Classical.choose (hex i)
  have hz (i : C) : (∑ j ∈ C ∩ N i, A j) = z i • A i := Classical.choose_spec (hex i)
  refine ⟨z, fun i => (dualSpace_sum_iff A C _ i (z i)).mpr ?_⟩
  rw [sum_subtype_of_mem A (fun _ h => (mem_inter.mp h).1), hz]

#print axioms dualEval_injective
#print axioms dualSpace_finrank
#print axioms dualSpace_coord_eq_iff
#print axioms dualSpace_coord_zero_iff
#print axioms dualSpace_mult
#print axioms dualSpace_diagonal

end
end Comb
