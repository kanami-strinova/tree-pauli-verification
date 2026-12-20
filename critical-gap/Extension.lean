import Closure
import Config

namespace Comb
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false

variable {P L R : Type} [Fintype P] [DecidableEq P] [Fintype L] [Fintype R]

omit [Fintype P] in
def imageEquiv (f : L → P) (hf : Function.Injective f) : L ≃ ↥(univ.image f) :=
  Equiv.ofBijective (fun a => ⟨f a, mem_image_of_mem f (mem_univ _)⟩)
    ⟨fun _ _ h => hf (congrArg Subtype.val h), by
      rintro ⟨x,hx⟩
      obtain ⟨a, _, ha⟩ := mem_image.mp hx
      exact ⟨a, Subtype.ext ha⟩⟩

theorem extension_bound {Ω : Type} [Fintype Ω] (p : Ω → P ≃ P) (hp : Function.Injective p)
    (l : L → P) (r : R → P) (hl : Function.Injective l) (hr : Function.Injective r)
    (good : Finset (L ≃ R)) (T : ℕ) (ht : Fintype.card L = T) (hu : Fintype.card R = T) :
    #{σ : Ω | ∃ e ∈ good, ∀ i, p σ (l i) = r (e i)} ≤
      good.card * (Fintype.card P - T).factorial := by
  let I := univ.image l
  let J := univ.image r
  let a := imageEquiv l hl
  let b := imageEquiv r hr
  let lift : (L ≃ R) → (↥I ≃ ↥J) := fun e => a.symm.trans (e.trans b)
  let G := good.image lift
  have hi : I.card = T := by rw [show I = univ.image l from rfl,
    card_image_of_injective _ hl, card_univ, ht]
  have hj : J.card = T := by rw [show J = univ.image r from rfl,
    card_image_of_injective _ hr, card_univ, hu]
  have hc := closure_count I J G rfl (hi.trans hj.symm)
  rw [hi] at hc
  refine le_trans ?_ (hc.le.trans (Nat.mul_le_mul_right _ card_image_le))
  apply card_le_card_of_injOn p _ hp.injOn
  intro σ hσ
  obtain ⟨e, he, heq⟩ := (mem_filter.mp hσ).2
  refine mem_filter.mpr ⟨mem_univ _, lift e, mem_image_of_mem _ he, ?_⟩
  intro i
  obtain ⟨j, rfl⟩ := a.surjective i
  have hh : lift e (a j) = b (e j) := by
    exact congrArg b (congrArg e (a.symm_apply_apply j))
  rw [hh]
  exact heq j

#print axioms extension_bound
end
end Comb
