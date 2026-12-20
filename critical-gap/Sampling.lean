import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.Pi
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
Counting collisions among labels from an ordered sample of binary vectors.
The sample may contain repetitions, and its entries need not be independent
as vectors. The sample space gives equal weight to every ordered tuple.
-/

namespace Comb

open Finset

variable {V : Type*} (W : Submodule (ZMod 2) (V → ZMod 2))

/-- Read the same coordinate from each of the sampled vectors. -/
def sampleLabel {K : ℕ} (x : Fin K → W) (i : V) : Fin K → ZMod 2 :=
  fun k => (x k).val i

variable [Fintype W]

/-- The sample space is in bijection with the collision samples times all
binary strings. The string records the difference of the two labels. -/
theorem sample_collision_eq (K : ℕ) (i j : V) (h : ∃ w : W, w.val i ≠ w.val j) :
    (univ.filter fun x : Fin K → W => sampleLabel W x i = sampleLabel W x j).card *
      Fintype.card (Fin K → ZMod 2) = Fintype.card (Fin K → W) := by
  obtain ⟨w, hw⟩ := h
  have hw' : w.val i - w.val j = 1 :=
    (by decide : ∀ a : ZMod 2, a ≠ 0 → a = 1) _ (sub_ne_zero.mpr hw)
  let S := {x : Fin K → W // sampleLabel W x i = sampleLabel W x j}
  let enc : S × (Fin K → ZMod 2) → (Fin K → W) := fun z k => z.1.val k + z.2 k • w
  let diff : (Fin K → W) → (Fin K → ZMod 2) := fun y k => (y k).val i - (y k).val j
  have recover (z : S × (Fin K → ZMod 2)) : diff (enc z) = z.2 := by
    funext k
    have he : (z.1.val k).val i = (z.1.val k).val j := congrFun z.1.property k
    change (z.1.val k).val i + z.2 k * w.val i -
      ((z.1.val k).val j + z.2 k * w.val j) = z.2 k
    rw [add_sub_add_comm, ← mul_sub, hw', he, sub_self, zero_add, mul_one]
  rw [← Fintype.card_subtype, ← Fintype.card_prod]
  refine Fintype.card_of_bijective (f := enc) ⟨?_, ?_⟩
  · rintro ⟨x, b⟩ ⟨y, c⟩ hxy
    have hb : b = c := (recover (x, b)).symm.trans ((congrArg diff hxy).trans (recover (y, c)))
    subst c
    have hx : x = y := by
      apply Subtype.ext
      funext k
      exact add_right_cancel (show x.val k + b k • w = y.val k + b k • w from congrFun hxy k)
    rw [hx]
  · intro y
    let x : Fin K → W := fun k => y k - diff y k • w
    have hx : sampleLabel W x i = sampleLabel W x j := by
      funext k
      apply sub_eq_zero.mp
      change (y k).val i - diff y k * w.val i - ((y k).val j - diff y k * w.val j) = 0
      rw [sub_sub_sub_comm, ← mul_sub, hw', mul_one]
      exact sub_self _
    refine ⟨(⟨x, hx⟩, diff y), ?_⟩
    funext k
    exact sub_add_cancel _ _

theorem sample_collision_le (K : ℕ) (i j : V) (h : ∃ w : W, w.val i ≠ w.val j) :
    (univ.filter fun x : Fin K → W => sampleLabel W x i = sampleLabel W x j).card *
      Fintype.card (Fin K → ZMod 2) ≤ Fintype.card (Fin K → W) :=
  (sample_collision_eq W K i j h).le

/-- A binary space of dimension r has exactly 2^(Kr) ordered K-tuples. -/
theorem sample_card (K : ℕ) :
    Fintype.card (Fin K → W) = 2 ^ (K * Module.finrank (ZMod 2) W) := by
  rw [Fintype.card_fun, Fintype.card_fin,
    Fintype.card_congr (Module.finBasis (ZMod 2) W).equivFun.toEquiv,
    Fintype.card_fun, Fintype.card_fin, ZMod.card, ← Nat.pow_mul, Nat.mul_comm]

#print axioms sample_collision_eq
#print axioms sample_collision_le
#print axioms sample_card

end Comb
