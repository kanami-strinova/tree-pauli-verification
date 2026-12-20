import CritConclusion
import CritRepairPalette
import CritRepairFew
import CritKLSecond

/-!
# Transfer of partial colourings

Use a witness colouring in each orientation of the matching. Delete the
neighbours of all defective centres. On the two shores together the
number removed is at most N/K when each orientation uses parameter 2K.
The exceptional probability bound tolerates polynomial conditioning.
-/

namespace Comb.Critical
open Finset Filter Real
open scoped Classical Topology
noncomputable section
set_option autoImplicit false

variable {N d k K : ℕ}

/-- Colourings of the two shores may be chosen independently. -/
theorem almost_of_few_bad (σ : Pair.Cfg (Fin N) d)
    (hl : FewBad k (2*K) σ.val) (hr : FewBad k (2*K) σ.val.symm) :
    Almost k K N (Pair.cfgGraph σ) := by
  obtain ⟨x,hx⟩ := hl
  obtain ⟨y,hy⟩ := hr
  let A := univ.filter fun i => ¬ Function.Injective (fun j => x (σ.val (i,j)).1)
  let B := univ.filter fun i => ¬ Function.Injective (fun j => y (σ.val.symm (i,j)).1)
  let U := A.biUnion fun i => Pair.cfgGraph σ (.inl i)
  let W := B.biUnion fun i => Pair.cfgGraph σ (.inr i)
  have hU : U.card ≤ A.card * d := card_biUnion_le.trans
    (sum_const_nat fun i _ => (Pair.cfgRegular σ).deg (.inl i)).le
  have hW : W.card ≤ B.card * d := card_biUnion_le.trans
    (sum_const_nat fun i _ => (Pair.cfgRegular σ).deg (.inr i)).le
  change 2*K*d*A.card ≤ N at hx
  change 2*K*d*B.card ≤ N at hy
  refine ⟨U ∪ W,Sum.elim y x,?_,?_⟩
  · refine (Nat.mul_le_mul_left K ((card_union_le _ _).trans (Nat.add_le_add hU hW))).trans ?_
    linarith only [hx,hy]
  · rintro (i|i) c hc hc' e _ he' he
    · have h : Function.Injective (fun j => x (σ.val (i,j)).1) := by
        by_contra hn
        exact (mem_sdiff.mp hc).2 (mem_union_left _ (mem_biUnion.mpr
          ⟨i,mem_filter.mpr ⟨mem_univ _,hn⟩,hc'⟩))
      obtain ⟨p,_,rfl⟩ := mem_image.mp hc'
      obtain ⟨q,_,rfl⟩ := mem_image.mp he'
      exact congrArg (Pair.nbr σ (.inl i)) (h (a₁ := p) (a₂ := q) he).symm
    · have h : Function.Injective (fun j => y (σ.val.symm (i,j)).1) := by
        by_contra hn
        exact (mem_sdiff.mp hc).2 (mem_union_right _ (mem_biUnion.mpr
          ⟨i,mem_filter.mpr ⟨mem_univ _,hn⟩,hc'⟩))
      obtain ⟨p,_,rfl⟩ := mem_image.mp hc'
      obtain ⟨q,_,rfl⟩ := mem_image.mp he'
      exact congrArg (Pair.nbr σ (.inr i)) (h (a₁ := p) (a₂ := q) he).symm

/-- Reversal is a permutation of the unconditioned pairing sample.
A union bound suffices for the two witnesses. -/
theorem almost_pair_count (d N k K : ℕ) :
    (univ.filter fun σ : Pair.Cfg (Fin N) d => ¬ Almost k K N (Pair.cfgGraph σ)).card ≤
      2 * (univ.filter fun σ : CritKL.Perm N d => ¬ FewBad k (2*K) σ).card := by
  let S := univ.filter fun σ : CritKL.Perm N d => ¬ FewBad k (2*K) σ
  let E := univ.filter fun σ : Pair.Cfg (Fin N) d => ¬ Almost k K N (Pair.cfgGraph σ)
  have he : E.image Subtype.val ⊆ S ∪ S.image Equiv.symm := by
    intro a ha
    obtain ⟨σ,hσ,rfl⟩ := mem_image.mp ha
    by_cases h : FewBad k (2*K) σ.val
    · have hr : ¬ FewBad k (2*K) σ.val.symm := fun hh =>
        (mem_filter.mp hσ).2 (almost_of_few_bad σ h hh)
      exact mem_union_right _ (mem_image.mpr ⟨σ.val.symm,mem_filter.mpr ⟨mem_univ _,hr⟩,rfl⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h⟩)
  change E.card ≤ 2 * S.card
  rw [← card_image_of_injective _ Subtype.val_injective, two_mul]
  exact (card_le_card he).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))

/-- Polynomial simplicity costs preserve exponential rarity at fixed d.
Use the existing tail estimate with two extra factors at least one. -/
private theorem few_bad_vanishes (d : ℕ) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun N : ℕ => forestSimpleCost d N * (2 * exp (-c*N))) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (forest_tail_tendsto d (neg_neg_of_pos hc)) ?_ ?_
  · intro N
    unfold forestSimpleCost
    positivity
  · intro N
    dsimp only [forestTail]
    rw [mul_comm (-c) (N : ℝ)]
    apply mul_le_mul_of_nonneg_left _ (by unfold forestSimpleCost; positivity)
    apply mul_le_mul_of_nonneg_right _ (exp_nonneg _)
    have hn : 0 ≤ (N : ℝ) := Nat.cast_nonneg N
    have hd : 0 ≤ (N : ℝ)*d := by positivity
    exact le_trans (le_mul_of_one_le_right (by norm_num : (0:ℝ) ≤ 2)
      (by linarith : 1 ≤ (N : ℝ)+1)) (le_mul_of_one_le_right (by positivity) (by linarith))

/-- A one-shore exponential bound in the unconditioned configuration
model yields simultaneous partial colourings in the uniform simple model. -/
theorem transfer_partial {k d : ℕ} (hd : 2 ≤ d)
    (h : ∀ K : ℕ, 0 < K → ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop,
      ((univ.filter fun σ : CritKL.Perm N d => ¬ FewBad k K σ).card : ℝ) ≤
        (Fintype.card (CritKL.Perm N d) : ℝ) * exp (-c*N)) :
    ∀ K : ℕ, 0 < K → Whp d (Almost k K) := by
  intro K hK
  obtain ⟨c,hc,ht⟩ := h (2*K) (by positivity)
  intro δ hδ
  filter_upwards [ht, eventually_gt_atTop d, eventually_gt_atTop (2*(d*d)),
    (few_bad_vanishes d hc).eventually_lt_const hδ] with N hN hn hs htail
  have hsize := hs.trans_le (Nat.le_mul_of_pos_right N (by omega : 0 < d))
  have hpair : ((univ.filter fun σ : Pair.Cfg (Fin N) d =>
      ¬ Almost k K N (Pair.cfgGraph σ)).card : ℝ) ≤
      (Fintype.card (ForestPair d N) : ℝ) * (2 * exp (-c*N)) := by
    have hh := Nat.cast_le (α := ℝ) |>.mpr (almost_pair_count d N k K)
    rw [Nat.cast_mul,Nat.cast_ofNat] at hh
    exact hh.trans ((mul_le_mul_of_nonneg_left hN (by norm_num : (0:ℝ) ≤ 2)).trans_eq
      (mul_left_comm _ _ _))
  have hbad := forest_transfer hsize (fun G => ¬ Almost k K N G)
    (2 * exp (-c*N)) (by positivity) hpair
  refine ⟨cyclic_sample_nonempty (by omega) hn.le,?_⟩
  have he := filter_card_add_filter_neg_card_eq_card (s := sample d N) (Almost k K N)
  have hh := congrArg (Nat.cast (R := ℝ)) he
  rw [Nat.cast_add] at hh
  linarith only [hh, hbad.trans (mul_le_mul_of_nonneg_left htail.le
    (Nat.cast_nonneg (α := ℝ) (sample d N).card))]

#print axioms almost_of_few_bad
#print axioms almost_pair_count
#print axioms transfer_partial

end
end Comb.Critical
