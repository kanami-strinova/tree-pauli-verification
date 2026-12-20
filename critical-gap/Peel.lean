import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card

/-!
# Peeling low-degree vertices with binary labels

An active vertex carries a nonzero label in an additive group of exponent two.
The sum of its active neighbors' labels is zero or the vertex's own label.
Deleting a leaf preserves this condition because its label equals its neighbor's.
Deleting an isolated vertex can lose a label, which we charge to the degree surplus.
-/

namespace Comb
open Finset

variable {V M : Type*} [DecidableEq V]

/-- Deleting a vertex of induced degree `d` removes exactly `2 * d` incidences. -/
theorem degree_sum_erase (N : V → Finset V) (S : Finset V)
    (hsymm : ∀ i j, j ∈ N i ↔ i ∈ N j) (hloop : ∀ i, i ∉ N i)
    {i : V} (hi : i ∈ S) :
    (∑ j ∈ S, (S ∩ N j).card) =
      (∑ j ∈ S.erase i, (S.erase i ∩ N j).card) + 2 * (S ∩ N i).card := by
  have hsub : S ∩ N i ⊆ S.erase i := by
    intro j hj
    obtain ⟨hjS, hjN⟩ := mem_inter.mp hj
    exact mem_erase.mpr ⟨fun h => hloop i (h ▸ hjN), hjS⟩
  have hcount :
      (∑ j ∈ S.erase i, if j ∈ S ∩ N i then 1 else 0) = (S ∩ N i).card := by
    rw [← sum_filter (fun j => j ∈ S ∩ N i) (fun _ => (1 : ℕ)),
      filter_mem_eq_inter, inter_eq_right.mpr hsub, ← card_eq_sum_ones]
  have hdeg : ∀ j ∈ S.erase i, (S ∩ N j).card =
      (S.erase i ∩ N j).card + (if j ∈ S ∩ N i then 1 else 0) := by
    intro j hj
    have he : j ∈ S ∩ N i ↔ i ∈ S ∩ N j := by
      simp only [mem_inter, (mem_erase.mp hj).2, hi, true_and, hsymm i j]
    rw [erase_inter]
    by_cases h : j ∈ S ∩ N i
    · rw [if_pos h, card_erase_add_one (he.mp h)]
    · rw [if_neg h, erase_eq_of_not_mem (mt he.mpr h), add_zero]
  rw [← sum_erase_add S (fun j => (S ∩ N j).card) hi,
    sum_congr rfl hdeg, sum_add_distrib, hcount]
  omega

variable [AddCommGroup M]

/-- At a vertex with at most one active neighbor, the equation forces
the label of every such neighbor to equal the vertex's own label. -/
private theorem low_degree_label (N : V → Finset V) (S : Finset V) (A : V → M)
    (hnz : ∀ i ∈ S, A i ≠ 0)
    (heq : ∀ i ∈ S, (∑ j ∈ S ∩ N i, A j) = 0 ∨ (∑ j ∈ S ∩ N i, A j) = A i)
    {i : V} (hi : i ∈ S) (hle : (S ∩ N i).card ≤ 1) :
    ∀ j ∈ S ∩ N i, A j = A i := by
  intro j hj
  have hs : S ∩ N i = {j} :=
    eq_singleton_iff_unique_mem.mpr ⟨hj, fun _ hk => card_le_one_iff.mp hle hk hj⟩
  have h := heq i hi
  rw [hs, sum_singleton] at h
  exact h.resolve_left (hnz j (mem_inter.mp hj).1)

/-- Only the surviving neighbor of a deleted leaf can have its equation changed.
The deleted summand toggles the two allowed right hand sides. -/
private theorem equation_erase (N : V → Finset V) (S : Finset V) (A : V → M)
    (hsymm : ∀ i j, j ∈ N i ↔ i ∈ N j) (htwo : ∀ x : M, x + x = 0)
    (heq : ∀ i ∈ S, (∑ j ∈ S ∩ N i, A j) = 0 ∨ (∑ j ∈ S ∩ N i, A j) = A i)
    {i : V} (hlabel : ∀ j ∈ S ∩ N i, A j = A i) :
    ∀ j ∈ S.erase i, (∑ k ∈ S.erase i ∩ N j, A k) = 0 ∨
      (∑ k ∈ S.erase i ∩ N j, A k) = A j := by
  intro j hj
  have hjS := (mem_erase.mp hj).2
  have h := heq j hjS
  rw [erase_inter]
  by_cases hij : i ∈ S ∩ N j
  · have he := hlabel j (mem_inter.mpr ⟨hjS, (hsymm i j).mpr (mem_inter.mp hij).2⟩)
    rw [← sum_erase_add _ A hij, ← he] at h
    rcases h with h | h
    · exact Or.inr (add_right_cancel (h.trans (htwo (A j)).symm))
    · exact Or.inl (add_right_cancel (h.trans (zero_add (A j)).symm))
  · rw [erase_eq_of_not_mem hij]
    exact h


variable [DecidableEq M]

omit [AddCommGroup M] in
/-- A leaf loses one incident edge but no label. An isolated vertex loses
no edges and at most one distinct label. -/
private theorem image_card_erase (N : V → Finset V) (S : Finset V) (A : V → M)
    (hloop : ∀ i, i ∉ N i) {i : V} (hi : i ∈ S) (hle : (S ∩ N i).card ≤ 1)
    (hlabel : ∀ j ∈ S ∩ N i, A j = A i) :
    (S.image A).card + (S ∩ N i).card ≤ ((S.erase i).image A).card + 1 := by
  have he : S.image A = insert (A i) ((S.erase i).image A) := by
    rw [← image_insert, insert_erase hi]
  by_cases h : 0 < (S ∩ N i).card
  · obtain ⟨j, hj⟩ := card_pos.mp h
    obtain ⟨hjS, hjN⟩ := mem_inter.mp hj
    have hm : A i ∈ (S.erase i).image A :=
      mem_image.mpr ⟨j, mem_erase.mpr ⟨fun heq => hloop i (heq ▸ hjN), hjS⟩, hlabel j hj⟩
    rw [he, insert_eq_of_mem hm]
    omega
  · rw [he, Nat.eq_zero_of_not_pos h, add_zero]
    exact card_insert_le _ _

/-- Peeling retains a minimum-degree-two subset with the same type of label
equation. Its degree sum pays for all distinct original labels, up to the
original deficit in incidences below two per vertex. -/
theorem peel_core_balance (N : V → Finset V) (U : Finset V) (A : V → M)
    (hsymm : ∀ i j, j ∈ N i ↔ i ∈ N j) (hloop : ∀ i, i ∉ N i)
    (htwo : ∀ x : M, x + x = 0) (hnz : ∀ i ∈ U, A i ≠ 0)
    (heq : ∀ i ∈ U, (∑ j ∈ U ∩ N i, A j) = 0 ∨ (∑ j ∈ U ∩ N i, A j) = A i) :
    ∃ C : Finset V, C ⊆ U ∧ (∀ i ∈ C, 2 ≤ (C ∩ N i).card) ∧
      (∀ i ∈ C, (∑ j ∈ C ∩ N i, A j) = 0 ∨ (∑ j ∈ C ∩ N i, A j) = A i) ∧
      2 * (U.image A).card + (∑ i ∈ U, (U ∩ N i).card) ≤
        2 * U.card + (∑ i ∈ C, (C ∩ N i).card) := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    by_cases h : ∀ i ∈ U, 2 ≤ (U ∩ N i).card
    · refine ⟨U, Subset.rfl, h, heq, ?_⟩
      have hcard : (U.image A).card ≤ U.card := card_image_le
      omega
    simp only [not_forall, not_le] at h
    obtain ⟨i, hi, hsmall⟩ := h
    have hle : (U ∩ N i).card ≤ 1 := by omega
    have hlabel := low_degree_label N U A hnz heq hi hle
    have heq' := equation_erase N U A hsymm htwo heq hlabel
    obtain ⟨C, hsub, hmin, hC, hbalance⟩ :=
      ih (U.erase i) (erase_ssubset hi) (fun j hj => hnz j (mem_erase.mp hj).2) heq'
    refine ⟨C, hsub.trans (erase_subset _ _), hmin, hC, ?_⟩
    have hcard := card_erase_add_one hi
    have hdeg := degree_sum_erase N U hsymm hloop hi
    have hlabels := image_card_erase N U A hloop hi hle hlabel
    omega

private theorem sum_le_four_card (S : Finset V) (f : V → ℕ)
    (h : ∀ i ∈ S, f i ≤ 4) : (∑ i ∈ S, f i) ≤ 4 * S.card := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih =>
    have hi' := h i (mem_insert_self _ _)
    have hS := ih (fun j hj => h j (mem_insert_of_mem hj))
    rw [sum_insert hi, card_insert_of_not_mem hi]
    omega

/-- In a loopless symmetric graph of induced maximum degree four and average
degree at least two, the number of distinct active labels is at most twice
the size of a surviving minimum-degree-two subset. -/
theorem peel_core (N : V → Finset V) (U : Finset V) (A : V → M)
    (hsymm : ∀ i j, j ∈ N i ↔ i ∈ N j) (hloop : ∀ i, i ∉ N i)
    (hmax : ∀ i ∈ U, (U ∩ N i).card ≤ 4)
    (htwo : ∀ x : M, x + x = 0) (hnz : ∀ i ∈ U, A i ≠ 0)
    (heq : ∀ i ∈ U, (∑ j ∈ U ∩ N i, A j) = 0 ∨ (∑ j ∈ U ∩ N i, A j) = A i)
    (hd : 2 * U.card ≤ ∑ i ∈ U, (U ∩ N i).card) :
    ∃ C : Finset V, C ⊆ U ∧ (∀ i ∈ C, 2 ≤ (C ∩ N i).card) ∧
      (∀ i ∈ C, (∑ j ∈ C ∩ N i, A j) = 0 ∨ (∑ j ∈ C ∩ N i, A j) = A i) ∧
      (U.image A).card ≤ 2 * C.card := by
  obtain ⟨C, hsub, hmin, hC, hbalance⟩ := peel_core_balance N U A hsymm hloop htwo hnz heq
  refine ⟨C, hsub, hmin, hC, ?_⟩
  have hb : (∑ i ∈ C, (C ∩ N i).card) ≤ 4 * C.card := sum_le_four_card C (fun i => (C ∩ N i).card) (by
    intro i hi
    exact (card_le_card (inter_subset_inter hsub Subset.rfl)).trans (hmax i (hsub hi)))
  omega

end Comb
