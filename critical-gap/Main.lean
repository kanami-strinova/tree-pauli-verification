import Protocol
import Core
import Weights
import Restricted
import Mathlib.Algebra.BigOperators.Group.Finset.Pi

/-!
Four-regular graphs at the exact verification gap, in the binary compatible-index model.
The obstruction theorem is deterministic. The lower bound uses a graph rank hypothesis.
-/
namespace Comb
open Finset
set_option autoImplicit false

variable {V R : Type} [Fintype V] [DecidableEq V] [Fintype R]
    {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    {N : V → Finset V} {P : R → V → Axis} {w : R → 𝕜}

structure FourRegular (N : V → Finset V) : Prop where
  symm : ∀ i j, j ∈ N i ↔ i ∈ N j
  loopless : ∀ i, i ∉ N i
  deg : ∀ i, (N i).card = 4

/-- A graph property, independent of measurement protocols. -/
def RankBound (N : V → Finset V) : Prop :=
  ∀ (X : Type) [Fintype X] (C : Finset V) (A : V → X → ZMod 2), ¬ LargeCore N C A

/-- The central binomial bound for s positive-weight rows after omitting one. -/
def capacity (s : ℕ) := (s - 1).choose ((s - 1) / 2)

/-- A violation of the binomial lower bound forces a large induced subgraph
with a binary matrix of high rank. X indexes the solutions of the chosen row. -/
theorem obstruction (g : FourRegular N) (h : Optimal N P w)
    (hsmall : 128 * capacity (Fintype.card R) < Nat.log 2 (Fintype.card V)) :
    ∃ (X : Type) (_ : Fintype X) (C : Finset V) (A : V → X → ZMod 2), LargeCore N C A := by
  classical
  have hne (i : V) : (N i).Nonempty := card_pos.mp (by rw [g.deg]; decide)
  have hz (i : V) := zRows_weight h i (g.loopless i) (hne i)
  obtain ⟨r, hu⟩ := dense_row h.pos h.total hz
  let U := active (zRows P) r
  have ha (i : V) (hi : i ∈ U) : P r i ≠ Axis.Z :=
    fun e => mem_active.mp hi (mem_zRows.mpr e)
  have homit : ∀ b ∈ U.image (zRows P), r ∉ b := by
    intro b hb
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hb
    exact mem_active.mp hi
  have hub : (U.image (zRows P)).card ≤ capacity (Fintype.card R) :=
    sperner_omit _ r (patterns_antichain U h.pos hz) homit
  let X := {x : V → ZMod 2 // Compatible N (P r) x}
  letI : Fintype X := Fintype.ofInjective (fun x : X => x.val) Subtype.val_injective
  let A : V → X → ZMod 2 := fun i x => x.val i
  refine ⟨X, inferInstance, ?_⟩
  suffices ∃ C, LargeCore N C A by
    obtain ⟨C, hC⟩ := this
    exact ⟨C, A, hC⟩
  refine few_classes N U (zRows P) A g.symm g.loopless g.deg hu ?_ ?_ ?_ ?_
    ((Nat.mul_le_mul_left 128 hub).trans_lt hsmall)
  · intro i hi he
    obtain ⟨x, hx, hxi⟩ := active_nonzero h (g.loopless i) (hne i) (ha i hi)
    exact hxi (congrFun he (⟨x, hx⟩ : X))
  · intro i hi
    have trim (x : X) : (∑ j ∈ U ∩ N i, A j) x = ∑ j ∈ N i, x.val j := by
      rw [sum_apply]
      change (∑ j ∈ U ∩ N i, x.val j) = ∑ j ∈ N i, x.val j
      apply sum_subset inter_subset_right
      intro j hj hj'
      apply x.property.zero_of_z
      by_contra hnon
      exact hj' (mem_inter.mpr ⟨mem_active.mpr
        (fun e => hnon (mem_zRows.mp e)), hj⟩)
    cases hi' : P r i with
    | X =>
      left
      funext x
      rw [trim]
      simpa only [hi'] using x.property i
    | Y =>
      right
      funext x
      rw [trim]
      simpa only [hi'] using x.property i
    | Z => exact (ha i hi hi').elim
  · intro i hi j _ he hA
    by_contra hij
    obtain ⟨x, hx, hneq⟩ := group_distinguish h (g.loopless i) (hne i) (ha i hi) hij he.symm
    exact hneq (congrFun hA (⟨x, hx⟩ : X))
  · intro S hs hS hsame hzero
    obtain ⟨i, hi⟩ := hS
    obtain ⟨x, hx, hodd⟩ := group_independent h (g.loopless i) (hne i)
      (ha i (hs hi)) (show S.Nonempty from ⟨i, hi⟩) (fun j hj => hsame j hj i hi)
    have hz' := congrFun hzero (⟨x, hx⟩ : X)
    rw [sum_apply] at hz'
    exact hodd hz'

theorem binomial_lower (g : FourRegular N) (h : Optimal N P w) (hb : RankBound N) :
    Nat.log 2 (Fintype.card V) ≤ 128 * capacity (Fintype.card R) := by
  by_contra! hsmall
  obtain ⟨X, t, C, A, hc⟩ := obstruction g h hsmall
  exact hb X C A hc

/-- Integer logarithms, including all floors. -/
def iterated (n : ℕ) := 2 * Nat.log 2 (Nat.log 2 n) + Nat.log 2 (Nat.log 2 (Nat.log 2 n))

theorem four_regular_lower (g : FourRegular N) (h : Optimal N P w) (hb : RankBound N) :
    iterated (Fintype.card V) ≤ 2 * Fintype.card R + 14 := by
  have hr : 0 < Fintype.card R := by
    by_contra! hr
    have he : (univ : Finset R) = ∅ := card_eq_zero.mp (by rw [card_univ]; omega)
    have ht := h.total
    rw [he, sum_empty] at ht
    exact zero_ne_one ht
  have hp := log_gain128_sharp _ (Fintype.card R - 1) (binomial_lower g h hb)
  unfold iterated
  omega

#print axioms obstruction
#print axioms binomial_lower
#print axioms four_regular_lower
end Comb
