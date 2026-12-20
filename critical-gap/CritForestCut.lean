import CritCompress

/-!
# The deterministic events forced by a large induced forest

The two bounds use only symmetric adjacency and the leaf characterization
of an induced forest. No regularity or probability hypothesis is needed.
-/

namespace Comb.Critical
open Finset
set_option autoImplicit false
variable {V : Type} [DecidableEq V] {N : V → Finset V} {A B F U : Finset V}

private theorem cut_swap (hs : ∀ i j, j ∈ N i ↔ i ∈ N j) (A B : Finset V) :
    (∑ j ∈ B, (A ∩ N j).card) = ∑ i ∈ A, (B ∩ N i).card := by
  simp only [← filter_mem_eq_inter, card_eq_sum_ones, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp only [hs j i]

private theorem cut_bound (hs : ∀ i j, j ∈ N i ↔ i ∈ N j)
    (hf : Forest N F) (m : ℕ) (hA : A ⊆ F) (hB : B ⊆ F)
    (hm : A.card + B.card ≤ m) :
    (∑ j ∈ B, (A ∩ N j).card) ≤ A.card + B.card := by
  induction m generalizing A B with
  | zero =>
    have h : B = ∅ := card_eq_zero.mp (by omega)
    simp [h]
  | succ m ih =>
    by_cases he : (A ∪ B).Nonempty
    · obtain ⟨v, hv, hd⟩ := hf _ (union_subset hA hB) he
      rcases mem_union.mp hv with h | h
      · have hc := card_erase_add_one h
        have ht := ih ((erase_subset v A).trans hA) hB (by omega)
        rw [cut_swap hs] at ht ⊢
        have hv' : (B ∩ N v).card ≤ 1 :=
          (card_le_card (inter_subset_inter_right subset_union_right)).trans hd
        rw [← sum_erase_add _ _ h]
        omega
      · have hc := card_erase_add_one h
        have ht := ih hA ((erase_subset v B).trans hB) (by omega)
        have hv' : (A ∩ N v).card ≤ 1 :=
          (card_le_card (inter_subset_inter_right subset_union_left)).trans hd
        rw [← sum_erase_add _ _ h]
        omega
    · have h : B = ∅ := not_nonempty_iff_eq_empty.mp
        (fun hb => he (hb.mono subset_union_right))
      simp [h]

/-- Every pair of retained shores spans at most the total number of
retained vertices in crossing edges. -/
theorem forest_cut (hs : ∀ i j, j ∈ N i ↔ i ∈ N j)
    (hf : Forest N F) (hA : A ⊆ F) (hB : B ⊆ F) :
    (∑ j ∈ B, (A ∩ N j).card) ≤ A.card + B.card :=
  cut_bound hs hf _ hA hB le_rfl

/-- At most |A| retained opposite vertices can be hit twice or more. -/
theorem forest_multi_hit (hs : ∀ i j, j ∈ N i ↔ i ∈ N j)
    (hf : Forest N F) (hA : A ⊆ F) (hB : B ⊆ F) :
    (B.filter fun j => 2 ≤ (A ∩ N j).card).card ≤ A.card := by
  let T := B.filter fun j => 2 ≤ (A ∩ N j).card
  have hT : T ⊆ F := (filter_subset _ _).trans hB
  have hh : T.card * 2 ≤ A.card + T.card := by
    calc
      _ = ∑ _j ∈ T, 2 := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ j ∈ T, (A ∩ N j).card :=
        sum_le_sum (fun _ hj => (mem_filter.mp hj).2)
      _ ≤ _ := forest_cut hs hf hA hT
  change T.card ≤ A.card
  omega

/-- If more than one shore's worth of vertices are retained, the same
test over *all* opposite vertices costs at most twice |A|. -/
theorem forest_two_hit (hs : ∀ i j, j ∈ N i ↔ i ∈ N j)
    (hf : Forest N F) (hA : A ⊆ F) (hB : B ⊆ F)
    (hU : B ⊆ U) (hsize : U.card ≤ A.card + B.card) :
    (U.filter fun j => (A ∩ N j).card = 2).card ≤ 2 * A.card := by
  let T := B.filter fun j => 2 ≤ (A ∩ N j).card
  have hT : T.card ≤ A.card := forest_multi_hit hs hf hA hB
  have hc : U.card = (U \ B).card + B.card := (card_sdiff_add_card_eq_card hU).symm
  refine le_trans (card_le_card (t := T ∪ (U \ B)) ?_) ((card_union_le _ _).trans (by omega))
  intro j hj
  obtain ⟨hu, ht⟩ := mem_filter.mp hj
  by_cases hb : j ∈ B
  · exact mem_union_left _ (mem_filter.mpr ⟨hb, ht.ge⟩)
  · exact mem_union_right _ (mem_sdiff.mpr ⟨hu, hb⟩)

#print axioms forest_cut
#print axioms forest_multi_hit
#print axioms forest_two_hit

end Comb.Critical
