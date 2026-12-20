import Rank
import Peel
import Density
import Sizes
import Mathlib.Data.Fintype.Pi
import Mathlib.Combinatorics.Pigeonhole

/-!
A deterministic obstruction. A protocol with too few active patterns
produces a large induced subgraph with a high-rank binary labelling.
No distribution on graphs is used here.
-/
namespace Comb
open Finset
set_option autoImplicit false

variable {V X B : Type} [Fintype V] [DecidableEq V] [Fintype X]

/-- The integer parameter for degree four. -/
def samples (n : ℕ) := Nat.log 2 n / 10

/-- The rows of the label matrix obey the adjacency-plus-diagonal equations.
A row of the matrix is a vector indexed by X. -/
structure LargeCore (N : V → Finset V) (C : Finset V) (A : V → X → ZMod 2) : Prop where
  large : Fintype.card V ^ 3 ≤ C.card ^ 4
  minDeg : ∀ i ∈ C, 2 ≤ (C ∩ N i).card
  nz : ∀ i ∈ C, A i ≠ 0
  eqn : ∀ i ∈ C, (∑ j ∈ C ∩ N i, A j) = 0 ∨ (∑ j ∈ C ∩ N i, A j) = A i
  mult : ∀ x, (C.filter fun i => A i = x).card ^ 2 ≤ Fintype.card V
  high : 12 * C.card ≤ samples (Fintype.card V) *
    Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (A '' (C : Set V)))

omit [Fintype V] [DecidableEq V] in
/-- The class size is bounded by the rank, even after restricting to a subset. -/
theorem classes_rank [DecidableEq B] (U C : Finset V) (Z : V → B) (A : V → X → ZMod 2)
    (hs : C ⊆ U)
    (hind : ∀ S : Finset V, S ⊆ U → S.Nonempty →
      (∀ i ∈ S, ∀ j ∈ S, Z i = Z j) → (∑ i ∈ S, A i) ≠ 0) :
    C.card ≤ Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (A '' (C : Set V))) *
      (U.image Z).card := by
  refine (card_le_mul_card_image (f := Z) C _ ?_).trans
    (Nat.mul_le_mul_left _ (card_le_card (image_subset_image hs)))
  intro b _
  apply indep_rank A C _ (filter_subset _ _)
  intro S hS hne
  apply hind S (hS.trans ((filter_subset _ _).trans hs)) hne
  intro i hi j hj
  exact (mem_filter.mp (hS hi)).2.trans (mem_filter.mp (hS hj)).2.symm

omit [Fintype V] [DecidableEq V] in
/-- Every label occurs in at most one vertex per pattern. -/
theorem label_mult [DecidableEq B] (U C : Finset V) (Z : V → B) (A : V → X → ZMod 2)
    (hs : C ⊆ U)
    (hsep : ∀ i ∈ U, ∀ j ∈ U, Z i = Z j → A i = A j → i = j)
    (x : X → ZMod 2) :
    (C.filter fun i => A i = x).card ≤ (U.image Z).card := by
  refine card_le_card_of_injOn Z ?_ ?_
  · exact fun i hi => mem_image_of_mem Z (hs (mem_filter.mp hi).1)
  · intro i hi j hj he
    obtain ⟨hi', hei⟩ := mem_filter.mp hi
    obtain ⟨hj', hej⟩ := mem_filter.mp hj
    exact hsep i (hs hi') j (hs hj') he (hei.trans hej.symm)

/-- An explicit obstruction from a dense active set with too few patterns. -/
theorem few_classes [DecidableEq B] (N : V → Finset V) (U : Finset V)
    (Z : V → B) (A : V → X → ZMod 2)
    (hsymm : ∀ i j, j ∈ N i ↔ i ∈ N j) (hloop : ∀ i, i ∉ N i)
    (hreg : ∀ i, (N i).card = 4) (hu : 2 * Fintype.card V ≤ 3 * U.card)
    (hnz : ∀ i ∈ U, A i ≠ 0)
    (heq : ∀ i ∈ U, (∑ j ∈ U ∩ N i, A j) = 0 ∨ (∑ j ∈ U ∩ N i, A j) = A i)
    (hsep : ∀ i ∈ U, ∀ j ∈ U, Z i = Z j → A i = A j → i = j)
    (hind : ∀ S : Finset V, S ⊆ U → S.Nonempty →
      (∀ i ∈ S, ∀ j ∈ S, Z i = Z j) → (∑ i ∈ S, A i) ≠ 0)
    (hsmall : 128 * (U.image Z).card < Nat.log 2 (Fintype.card V)) :
    ∃ C : Finset V, LargeCore N C A := by
  have hn : 0 < Fintype.card V := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, Nat.log_zero_right] at hsmall
    omega
  have hmax (i : V) (_ : i ∈ U) : (U ∩ N i).card ≤ 4 :=
    (card_le_card inter_subset_right).trans (hreg i).le
  have htwo (x : X → ZMod 2) : x + x = 0 := by
    funext k
    exact (by decide : ∀ a : ZMod 2, a + a = 0) (x k)
  obtain ⟨C, hs, hmin, hC, hc⟩ := peel_core N U A hsymm hloop hmax htwo hnz heq
    (active_density N U hsymm hreg hu)
  have hsize : U.card ≤ 2 * C.card * (U.image Z).card := by
    rw [Nat.mul_comm (2 * C.card)]
    exact (card_le_mul_card_image (f := A) U _ fun x _ =>
      label_mult U U Z A Subset.rfl hsep x).trans (Nat.mul_le_mul_left _ hc)
  obtain ⟨hbig, hmul, _, hj⟩ := core_sizes _ _ _ _ hn hu hsize hsmall
  refine ⟨C, hbig, hmin, fun i hi => hnz i (hs hi), hC, ?_, ?_⟩
  · exact fun x => (Nat.pow_le_pow_left (label_mult U C Z A hs hsep x) 2).trans hmul
  · let k := Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (A '' (C : Set V)))
    calc
      12 * C.card ≤ 12 * (k * (U.image Z).card) :=
        Nat.mul_le_mul_left _ (classes_rank U C Z A hs hind)
      _ = 12 * (U.image Z).card * k := by rw [Nat.mul_comm k, Nat.mul_assoc]
      _ ≤ _ := Nat.mul_le_mul_right k hj

#print axioms few_classes
end Comb
