import CritRepair
import CritRepairTail

/-!
# Expansion and colour repair with high probability

The switching argument counts only simple configurations. The exact
constant graph multiplicity therefore cancels, for every fixed d.
-/

namespace Comb.Critical
open Finset Filter Real
open scoped Classical Topology
noncomputable section
set_option autoImplicit false

/-- Expansion up to a fixed fraction of the shore size.
Sets may include vertices of both shores. -/
def SmallExpansion (d K : ℕ) : Event := fun N G =>
  ∀ T : Finset (Sites N), K*T.card ≤ N → (d-2)*T.card ≤ (T.biUnion G).card

namespace Repair
variable {d N K : ℕ}

private def targets (σ : ForestPair d N) (A : Finset (Fin N)) :=
  A.biUnion fun i => (univ : Finset (Fin d)).image fun j => (σ (i,j)).1

private theorem target_expansion (σ : ForestPair d N) (hs : Pair.SimpleConfig σ)
    (hn : σ ∉ traps d N K) (hk : d ≤ K)
    (A : Finset (Fin N)) (ha : K*A.card ≤ N) :
    (d-2)*A.card ≤ (targets σ A).card := by
  by_contra! he
  have hm : 0 < A.card := Nat.pos_of_ne_zero fun hz => by rw [hz,mul_zero] at he; omega
  have hl : (d-2)*A.card ≤ N := (Nat.mul_le_mul_right _ (by omega : d-2 ≤ K)).trans ha
  obtain ⟨B,hB,hc⟩ := exists_superset_card_eq he.le (by rw [Fintype.card_fin]; exact hl)
  apply hn
  refine mem_biUnion.mpr ⟨A.card, mem_filter.mpr ⟨mem_range.mpr
    (Nat.lt_succ_of_le ((card_le_univ A).trans_eq (Fintype.card_fin _))),hm,ha⟩,?_⟩
  refine mem_biUnion.mpr ⟨(A,B),mem_product.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,rfl⟩,
    mem_powersetCard.mpr ⟨subset_univ _,hc⟩⟩,mem_filter.mpr ⟨mem_univ _,hs,?_⟩⟩
  rintro ⟨i,j⟩ hij
  exact hB (mem_biUnion.mpr ⟨i,(mem_product.mp hij).1,mem_image.mpr ⟨j,mem_univ _,rfl⟩⟩)

theorem config_expansion (σ : Pair.Cfg (Fin N) d) (hk : d ≤ K)
    (hl : σ.val ∉ traps d N K) (hr : σ.val.symm ∉ traps d N K) :
    SmallExpansion d K N (Pair.cfgGraph σ) := by
  intro T ht
  let A := univ.filter fun i : Fin N => Sum.inl i ∈ T
  let B := univ.filter fun i : Fin N => Sum.inr i ∈ T
  have he : T.card = A.card + B.card := by
    have he := Fintype.sum_sum_type (fun i : Sites N => if i ∈ T then 1 else (0 : ℕ))
    rw [← sum_filter, filter_mem_eq_inter, univ_inter, ← card_eq_sum_ones] at he
    unfold A B
    rw [card_filter, card_filter]
    exact he
  rw [he, Nat.mul_add] at ht ⊢
  have hs : Pair.SimpleConfig σ.val.symm := by
    intro i j k h
    exact Pair.nbr_injective σ (.inr i) (congrArg Sum.inl h)
  have ha := target_expansion σ.val σ.property hl hk A (by omega)
  have hb := target_expansion σ.val.symm hs hr hk B (by omega)
  let X : Finset (Sites N) := (targets σ.val A).image Sum.inr
  let Y : Finset (Sites N) := (targets σ.val.symm B).image Sum.inl
  have hxy : Disjoint X Y := by
    rw [disjoint_left]
    intro i hi hj
    obtain ⟨a,_,rfl⟩ := mem_image.mp hi
    obtain ⟨b,_,he⟩ := mem_image.mp hj
    cases he
  have hsub : X ∪ Y ⊆ T.biUnion (Pair.cfgGraph σ) := by
    intro z hz
    rcases mem_union.mp hz with hx | hy
    · obtain ⟨x,hh,rfl⟩ := mem_image.mp hx
      obtain ⟨i,hi,hj⟩ := mem_biUnion.mp hh
      obtain ⟨j,_,rfl⟩ := mem_image.mp hj
      exact mem_biUnion.mpr ⟨.inl i,(mem_filter.mp hi).2,mem_image.mpr ⟨j,mem_univ _,rfl⟩⟩
    · obtain ⟨x,hh,rfl⟩ := mem_image.mp hy
      obtain ⟨i,hi,hj⟩ := mem_biUnion.mp hh
      obtain ⟨j,_,rfl⟩ := mem_image.mp hj
      exact mem_biUnion.mpr ⟨.inr i,(mem_filter.mp hi).2,mem_image.mpr ⟨j,mem_univ _,rfl⟩⟩
  refine le_trans ?_ (card_le_card hsub)
  rw [card_union_of_disjoint hxy]
  unfold X Y
  rw [card_image_of_injective _ Sum.inr_injective, card_image_of_injective _ Sum.inl_injective]
  exact Nat.add_le_add ha hb

/-- A finite failure bound after summing over both orientations. -/
theorem expansion_tail (hd : 2 ≤ d) (hK : 4 ≤ K) (hKd : d ≤ K)
    (hl : 4 * loss d ≤ K) (hN : 8*d ≤ N) :
    (((sample d N).filter fun G => ¬ SmallExpansion d K N G).card : ℝ) ≤
      (sample d N).card * (16 * loss d / N) := by
  let S := traps d N K
  let E := univ.filter fun σ : Pair.Cfg (Fin N) d => ¬ SmallExpansion d K N (Pair.cfgGraph σ)
  have hs : E.image Subtype.val ⊆ S ∪ S.image Equiv.symm := by
    intro x hx
    obtain ⟨σ,hσ,rfl⟩ := mem_image.mp hx
    by_cases ha : σ.val ∈ S
    · exact mem_union_left _ ha
    have hb : σ.val.symm ∈ S := by
      by_contra hn
      exact (mem_filter.mp hσ).2 (config_expansion σ hKd ha hn)
    exact mem_union_right _ (mem_image.mpr ⟨_,hb,rfl⟩)
  have he : E.card ≤ S.card + S.card := by
    rw [← card_image_of_injective _ Subtype.val_injective]
    exact (card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))
  have he' := Nat.cast_le (α := ℝ) |>.mpr he
  unfold E at he'
  rw [Pair.cfg_sample_filter d (fun G => ¬ SmallExpansion d K N G),
    Nat.cast_mul, Nat.cast_add] at he'
  have hb := traps_bound hd hK hKd hl hN
  rw [Pair.cfg_sample_card, Nat.cast_mul] at hb
  apply le_of_mul_le_mul_left _ (Nat.cast_pos (α := ℝ) |>.mpr
    (Nat.pow_pos (n := size N) (Nat.factorial_pos d)))
  refine he'.trans ((add_le_add hb hb).trans_eq ?_)
  ring

end Repair

/-- For fixed d the same reciprocal threshold works for the whole
sequence of labelled simple regular bipartite graphs. -/
theorem expansion_whp (d : ℕ) (hd : 2 ≤ d) :
    ∃ K : ℕ, 0 < K ∧ Whp d (SmallExpansion d K) := by
  obtain ⟨k,hk⟩ := exists_nat_gt (4 * Repair.loss d)
  let K := k+d+4
  have hK : 4 ≤ K := by unfold K; omega
  have hKd : d ≤ K := by unfold K; omega
  have hK' : 4 * Repair.loss d ≤ K := hk.le.trans (Nat.cast_le.mpr (by unfold K; omega))
  refine ⟨K,by omega,?_⟩
  intro δ hδ
  have ht : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (8*d),
    ht.eventually_ge_atTop (16 * Repair.loss d / δ)] with N hn h
  have hp : 0 < N := by omega
  have hsmall : 16 * Repair.loss d / N ≤ δ := by
    rw [div_le_iff₀ (by positivity : 0 < (N : ℝ))]
    linarith only [(div_le_iff₀ hδ).mp h]
  refine ⟨cyclic_sample_nonempty hp (by omega),?_⟩
  have hbad := Repair.expansion_tail hd hK hKd hK' hn
  have he := filter_card_add_filter_neg_card_eq_card (s := sample d N) (SmallExpansion d K N)
  have hh := congrArg (Nat.cast (R := ℝ)) he
  rw [Nat.cast_add] at hh
  linarith only [hh, hbad.trans (mul_le_mul_of_nonneg_left hsmall
    (Nat.cast_nonneg (α := ℝ) (sample d N).card))]

/-- The high probability repair guarantee holds simultaneously for
all choices of deleted vertices and partial colourings. -/
theorem repair_whp (d : ℕ) (hd : 2 ≤ d) :
    ∃ K : ℕ, 0 < K ∧ Whp d (fun N G =>
      ∀ U T : Finset (Sites N), K*T.card ≤ N →
        ∀ (k : ℕ) (f : Sites N → Fin k), StrongOn G (U \ T) f →
          ∃ g : Sites N → Fin (k+(2*d+1)), StrongOn G U g ∧
            ∀ v ∉ T, g v = finSumFinEquiv (Sum.inl (f v))) := by
  obtain ⟨K,hK,hw⟩ := expansion_whp d hd
  refine ⟨K,hK,hw.mono ?_⟩
  intro N G hG he U T ht k f hf
  exact repair_coloring hG.symm hG.deg (fun S hs =>
    he S ((Nat.mul_le_mul_left K (card_le_card hs)).trans ht)) f hf

#print axioms Repair.config_expansion
#print axioms Repair.expansion_tail
#print axioms expansion_whp
#print axioms repair_whp

end
end Comb.Critical
