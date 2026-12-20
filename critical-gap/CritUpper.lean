import CritModel
import CritCompressCore

namespace Comb.Critical
open Finset Filter Quantum
open scoped Classical Topology
noncomputable section
set_option autoImplicit false

abbrev size (N : ℕ) := Fintype.card (Sites N)

theorem Whp.inter {d : ℕ} {E F : Event} (h : Whp d E) (g : Whp d F) :
    Whp d (fun N G => E N G ∧ F N G) := by
  intro δ hδ
  filter_upwards [h (δ/2) (half_pos hδ), g (δ/2) (half_pos hδ)] with N he hf
  refine ⟨he.1, ?_⟩
  dsimp
  have ht := card_union_add_card_inter ((sample d N).filter (E N)) ((sample d N).filter (F N))
  have hu := card_le_card (union_subset (filter_subset (E N) (sample d N))
    (filter_subset (F N) (sample d N)))
  have ht' := congrArg Nat.cast (α := ℕ) (β := ℝ) ht
  rw [Nat.cast_add, Nat.cast_add] at ht'
  have hu' := (Nat.cast_le (α := ℝ)).mpr hu
  refine le_trans (b := (↑(((sample d N).filter (E N) ∩ (sample d N).filter (F N)).card) : ℝ)) ?_ (Nat.cast_le.mpr (card_le_card ?_))
  · linarith [he.2, hf.2]
  · intro G hG; simp at hG ⊢; tauto

def Thin (δ : ℝ) : Event := fun N G =>
  ∃ B : ℕ, CoreRank G B ∧ (rowBudget (size N) B : ℝ) ≤ δ * size N

def Sparse (q : ℝ) : Event := fun N G =>
  ∀ F, Forest G F → (F.card : ℝ) ≤ q * size N

theorem finite_cap {d S N : ℕ} {G : Graph N} {δ q ν : ℝ} (hN : 0 < N)
    (hG : Regular d G) (ha : Achieves S ν N G) (hν : ν ∈ Set.Icc (0:ℝ) 1)
    (hc : Thin δ N G) (hf : Sparse q N G) :
    ν ≤ q + 2 ^ S * S * δ := by
  obtain ⟨R, _, hS, P, w, hw, ht, hg⟩ := (achieves_iff hG).mp ha
  obtain ⟨B, hB, hb⟩ := hc
  have h := compress_core hB hG.symm (fun r => (hw r).le) ht hν.1 hg hf
  have hp : (0:ℝ) < size N := by
    apply Nat.cast_pos.mpr
    simp [size, Sites, hN]
  have hpow : (2:ℝ) ^ Fintype.card R ≤ 2 ^ S := pow_le_pow_right₀ (by norm_num) hS
  have herr : ν * ↑(2 ^ Fintype.card R * (Fintype.card R * rowBudget (size N) B) : ℕ) ≤
      (2:ℝ) ^ S * S * δ * size N := by
    push_cast
    rw [mul_assoc ((2:ℝ) ^ S * S)]
    refine (mul_le_of_le_one_left (by positivity) hν.2).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul (mul_le_mul hpow (Nat.cast_le.mpr hS) (by positivity) (by positivity))
      hb (by positivity) (by positivity)
  apply le_of_mul_le_mul_right _ hp
  rw [add_mul]
  rw [mul_sub] at h
  exact (sub_le_iff_le_add.mp h).trans (add_le_add_left herr _)

/-- A constant row budget can be chosen arbitrarily large, before N tends
to infinity. The proof never needs a maximizer of the supremum. -/
theorem upper {d : ℕ} {q : ℝ} (hq : 0 ≤ q)
    (hc : ∀ δ : ℝ, 0 < δ → Whp d (Thin δ)) (hf : Whp d (Sparse q)) :
    gamma d ≤ q := by
  apply gamma_le hq
  rintro ν hν ⟨S, ha⟩
  by_contra! h
  let D : ℝ := 2 ^ S * S
  have hp : 0 < D + 1 := by unfold D; positivity
  let δ := (ν - q) / (D+1)
  have hδ : 0 < δ := div_pos (sub_pos.mpr h) hp
  obtain ⟨N, hN, G, hG, ha', hc', hf'⟩ :=
    ((eventually_gt_atTop 0).and (ha.meet ((hc δ hδ).inter hf))).exists
  have hv : ν ≤ q + D * δ := finite_cap hN hG ha' hν hc' hf'
  have he : δ * (D + 1) = ν - q := div_mul_cancel₀ _ hp.ne'
  linarith

#print axioms upper

end
end Comb.Critical

