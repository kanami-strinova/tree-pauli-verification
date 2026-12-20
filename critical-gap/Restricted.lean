import Mathlib.Combinatorics.SetFamily.LYM

namespace Comb

open Finset

/-- If every member of an antichain omits the same element, apply Sperner's
theorem on the smaller ground type obtained by deleting that element. -/
theorem sperner_omit {R : Type*} [Fintype R] (B : Finset (Finset R)) (r : R)
    (h : IsAntichain (· ⊆ ·) (B : Set (Finset R))) (hr : ∀ b ∈ B, r ∉ b) :
    B.card ≤ (Fintype.card R - 1).choose ((Fintype.card R - 1) / 2) := by
  classical
  let f := Finset.subtype (fun x : R => x ≠ r)
  have heq : ∀ a ∈ B, ∀ b ∈ B, f a ⊆ f b → a = b := by
    intro a ha b hb hab
    apply h.eq ha hb
    intro x hx
    have hx' : x ≠ r := fun e => hr a ha (e ▸ hx)
    exact mem_subtype.mp (hab (a := ⟨x, hx'⟩) (mem_subtype.mpr hx))
  have hinj : Set.InjOn f (B : Set (Finset R)) :=
    fun a ha b hb e => heq a ha b hb (le_of_eq e)
  have hanti : IsAntichain (· ⊆ ·) (B.image f : Set (Finset {x : R // x ≠ r})) := by
    intro a ha b hb hne hab
    obtain ⟨u, hu, rfl⟩ := mem_image.mp ha
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hb
    exact hne (congrArg f (heq u hu v hv hab))
  have hcard : Fintype.card {x : R // x ≠ r} = Fintype.card R - 1 := by
    exact (Fintype.card_subtype_compl (fun x : R => x = r)).trans
      (congrArg (Fintype.card R - ·) (Fintype.card_subtype_eq r))
  simpa only [card_image_of_injOn hinj, hcard] using hanti.sperner

end Comb
