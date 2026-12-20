import CritCompressTables
import CritUpper

/-!
Pass from an exponential first moment on the actual uniform sample to the
thin-core event used in the spectral-gap upper bound.
-/
namespace Comb.Critical
open Finset Filter
open scoped Classical Topology
noncomputable section
set_option autoImplicit false

variable {N d D : ℕ}

/-- Consecutive cyclic shifts witness nonemptiness of the labelled sample. -/
theorem cyclic_sample_nonempty (hN : 0 < N) (hd : d ≤ N) : (sample d N).Nonempty := by
  letI : NeZero N := ⟨hN.ne'⟩
  let G : Graph N := fun i => match i with
    | Sum.inl x => univ.image fun j : Fin d => Sum.inr (x + Fin.castLE hd j)
    | Sum.inr x => univ.image fun j : Fin d => Sum.inl (x - Fin.castLE hd j)
  refine ⟨G, mem_filter.mpr ⟨mem_univ _, ?_, ?_, ?_, ?_⟩⟩
  · rintro (x | x) (y | y) <;> simp [G, sub_eq_iff_eq_add, eq_sub_iff_add_eq, eq_comm]
  · rintro (x | x)
    · change (univ.image (fun j : Fin d => (Sum.inr (x + Fin.castLE hd j) : Sites N))).card = d
      rw [card_image_of_injective, card_univ, Fintype.card_fin]
      exact fun _ _ h => Fin.castLE_injective hd (add_left_cancel (Sum.inr.inj h))
    · change (univ.image (fun j : Fin d => (Sum.inl (x - Fin.castLE hd j) : Sites N))).card = d
      rw [card_image_of_injective, card_univ, Fintype.card_fin]
      exact fun _ _ h => Fin.castLE_injective hd (sub_right_inj.mp (Sum.inl.inj h))
  · intro i j; simp [G]
  · intro i j; simp [G]

/-- The only first moment required here. The constant exponent may depend
on the degree but must be fixed before letting the shore size grow. -/
def CoreMoment (d D : ℕ) : Prop :=
  ∀ᶠ N in atTop, (∑ G ∈ sample d N, coreMass G d) ≤ (sample d N).card * 2 ^ (D * size N)

/-- The union over all bad cores is already included in the table score. -/
theorem sample_rank_tail (hk : 0 < coreSamples (size N))
    (hm : (∑ G ∈ sample d N, coreMass G d) ≤ (sample d N).card * 2 ^ (D * size N)) :
    ((sample d N).filter fun G => ¬ CoreRank G (coreBudget (D+1) (size N))).card *
      2 ^ size N ≤ (sample d N).card := by
  let p := fun G : Graph N => ¬ CoreRank G (coreBudget (D+1) (size N))
  have hdeg (G : sample d N) (i : Sites N) : (G.val i).card ≤ d :=
    ((mem_filter.mp G.property).2.deg i).le
  have h := core_failure_tail (D := D) (fun G : sample d N => G.val) hdeg hk (by
    rw [sum_coe_sort (sample d N) (fun G => coreMass G d), Fintype.card_coe]
    exact hm)
  change (univ.filter fun G : sample d N => p G.val).card * 2^size N ≤
    Fintype.card ↥(sample d N) at h
  rw [card_filter, sum_coe_sort (sample d N) (fun G => if p G then 1 else 0),
    Fintype.card_coe] at h
  rw [card_filter]
  exact h

private theorem tiny_failure {Ω : Type} (S : Finset Ω) (p : Ω → Prop)
    (δ : ℝ) (k n : ℕ) (hδ : 1 / ((k : ℝ) + 1) < δ) (hk : k ≤ n)
    (h : (S.filter fun x => ¬ p x).card * 2^n ≤ S.card) :
    (1 - δ) * (S.card : ℝ) ≤ (S.filter p).card := by
  have hle : k+1 ≤ 2^n := hk.trans_lt Nat.lt_two_pow_self
  have hbad : ((S.filter fun x => ¬ p x).card : ℝ) * ((k : ℝ) + 1) ≤ S.card := by
    exact_mod_cast (Nat.mul_le_mul_left _ hle).trans h
  have hsum : ((S.filter p).card : ℝ) + ((S.filter fun x => ¬ p x).card : ℝ) = S.card := by
    exact_mod_cast filter_card_add_filter_neg_card_eq_card (s := S) p
  have hbad' := (le_div_iff₀ (by positivity)).mpr hbad
  have hδ' := mul_le_mul_of_nonneg_right hδ.le (Nat.cast_nonneg (α := ℝ) S.card)
  rw [div_mul_eq_mul_div, one_mul] at hδ'
  linarith only [hsum, hbad'.trans hδ']

theorem CoreMoment.thin (h : CoreMoment d D) (δ : ℝ) (hδ : 0 < δ) : Whp d (Thin δ) := by
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  have ht : Tendsto size atTop atTop := by
    refine tendsto_atTop_mono (f := id) ?_ tendsto_id
    intro n; simp [size, Sites]
  filter_upwards [h, eventually_ge_atTop d, eventually_gt_atTop 0,
    ht.eventually (eventually_ge_atTop k), ht.eventually (eventually_ge_atTop (2^8)),
    ht.eventually ((rowBudget_tendsto (D+1)).eventually_lt_const hδ)]
    with N hm hd hN hn hs hb
  have hk' : 0 < coreSamples (size N) :=
    (Nat.le_div_iff_mul_le (by decide : 0 < 8)).mpr (Nat.le_log_of_pow_le Nat.one_lt_two hs)
  have hp : 0 < (size N : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2^8) hs)
  have he := tiny_failure (sample d N) (fun G => CoreRank G (coreBudget (D+1) (size N)))
    ε k _ hk hn (sample_rank_tail hk' hm)
  refine ⟨cyclic_sample_nonempty hN hd, he.trans (Nat.cast_le.mpr (card_le_card ?_))⟩
  intro G hG
  obtain ⟨hmem, hr⟩ := mem_filter.mp hG
  exact mem_filter.mpr ⟨hmem, _, hr, ((div_lt_iff₀ hp).mp hb).le⟩

theorem upper_of_coreMoment (h : CoreMoment d D) {q : ℝ} (hq : 0 ≤ q)
    (hf : Whp d (Sparse q)) : gamma d ≤ q :=
  upper hq h.thin hf

#print axioms cyclic_sample_nonempty
#print axioms sample_rank_tail
#print axioms CoreMoment.thin
#print axioms upper_of_coreMoment

end
end Comb.Critical
