import CritInnerEmbed

/-!
At gap three fifths an all-active row can be mixed with the protocols
that delete one cycle vertex. Only the six-or-more possible deletions
and their forest property are needed.
-/
namespace Comb.Critical.Inner
open Finset Quantum
open scoped Classical
noncomputable section
set_option autoImplicit false

variable {V : Type} [DecidableEq V] {G : V → Finset V} {A C M : Finset V}
    (p : ∀ i : C, Patch G (A.erase i.val) (2/3))

abbrev Mix := Unit ⊕ (Σ i, (p i).R)

def mixP : Mix p → V → Axis
  | .inl _ => parityRow G A
  | .inr r => (p r.1).P r.2

def mixW : Mix p → ℝ
  | .inl _ => 1/10
  | .inr r => (9 / (10 * (C.card : ℝ))) * (p r.1).w r.2

private theorem residual (hm : M.Nonempty) (hs : M ⊆ A) (i : C)
    (hn : M ≠ {i.val}) :
    ∑ r ∈ passingRows G (p i).P M, (p i).w r ≤ 1/3 := by
  have he : (M ∩ A.erase i.val).Nonempty := by
    by_contra h
    apply hn
    have hz (j : V) (hj : j ∈ M) : j = i.val := by
      by_contra hj'
      exact h ⟨j,mem_inter.mpr ⟨hj,mem_erase.mpr ⟨hj',hs hj⟩⟩⟩
    obtain ⟨j,hj⟩ := hm
    exact eq_singleton_iff_unique_mem.mpr ⟨hz _ hj ▸ hj,hz⟩
  exact ((p i).restrict M he).trans (by norm_num)

private theorem mix_loss (hc : 6 ≤ C.card) (hm : M.Nonempty) (hs : M ⊆ A) :
    ∑ r ∈ passingRows G (mixP p) M, mixW p r ≤ 1 - 3/5 := by
  have hc' : (6:ℝ) ≤ C.card := by exact_mod_cast hc
  have hp : (0:ℝ) < C.card := by linarith
  let cost := fun i : C => ∑ r ∈ passingRows G (p i).P M, (p i).w r
  have hz : (∑ r ∈ passingRows G (mixP p) M, mixW p r) =
      (if Passes G (parityRow G A) M then (1:ℝ)/10 else 0) +
        9 / (10 * (C.card : ℝ)) * ∑ i, cost i := by
    rw [passingRows, sum_filter, Fintype.sum_sum_type, Fintype.sum_sigma, Fintype.sum_unique,
      mul_sum]
    apply congrArg₂ (· + ·) rfl
    refine sum_congr rfl fun i _ => ?_
    simp only [mixP, mixW, cost, passingRows, sum_filter, mul_sum, mul_ite, mul_zero]
  rw [hz]
  by_cases h : ∃ i : C, M = {i.val}
  · obtain ⟨i,hi⟩ := h
    have hno : ¬Passes G (parityRow G A) M := by
      have hi' : i.val ∈ M := by rw [hi]; simp
      exact detected (Subset.refl _) (fun _ hj _ _ hk => iff_of_true hj hk)
        hi' (hs hi') fun _ hj _ => mem_singleton.mp (hi ▸ hj)
    rw [if_neg hno, zero_add]
    have hb : (∑ j, cost j) ≤ ∑ j : C, ((1:ℝ)/3 + if j = i then 2/3 else 0) := by
      refine sum_le_sum fun j _ => ?_
      by_cases he : j = i
      · rw [if_pos he, show (1:ℝ)/3 + 2/3 = 1 by norm_num, ← (p j).total]
        exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => ((p j).pos _).le
      · rw [if_neg he, add_zero]
        exact residual p hm hs j (fun hj => he (Subtype.ext (singleton_injective (hj.symm.trans hi))))
    rw [sum_add_distrib, sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul,
      Fintype.sum_ite_eq'] at hb
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith
  · push_neg at h
    have hb : (∑ i, cost i) ≤ ∑ _i : C, (1:ℝ)/3 :=
      sum_le_sum fun i _ => residual p hm hs i (h i)
    rw [sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul] at hb
    have hb' : 9 / (10 * (C.card : ℝ)) * ∑ i, cost i ≤ 3/10 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      linarith
    split <;> linarith

def mix (hc : 6 ≤ C.card) : Patch G A (3/5) where
  R := Mix p
  P := mixP p
  w := mixW p
  pos := by
    have hp : (0:ℝ) < C.card := Nat.cast_pos.mpr (by omega)
    rintro (_ | ⟨i,r⟩)
    · norm_num [mixW]
    · exact mul_pos (by positivity) ((p i).pos r)
  total := by
    have hp : (0:ℝ) < C.card := Nat.cast_pos.mpr (by omega)
    rw [Fintype.sum_sum_type, Fintype.sum_sigma, Fintype.sum_unique]
    simp only [mixW, ← mul_sum, Patch.total, mul_one, sum_const, card_univ, Fintype.card_coe,
      nsmul_eq_mul]
    field_simp
    ring
  off := by
    rintro (_ | ⟨i,r⟩) j hj
    · simp [mixP, parityRow, hj]
    · exact (p i).off r j fun h => hj (mem_erase.mp h).2
  bound := fun _ => mix_loss p hc

def Small (G : V → Finset V) (A : Finset V) : Prop :=
  ∃ a : Patch G A (3/5), Fintype.card a.R ≤ 1 + A.card * 2^A.card

theorem long_cycle (hs : ∀ i j, j ∈ G i ↔ i ∈ G j) (hl : ∀ i, i ∉ G i)
    (hC : C ⊆ A) (hc : 6 ≤ C.card) (hf : ∀ i ∈ C, Forest G (A.erase i)) :
    Small G A := by
  choose a _ha hb using fun i : C => forest_ready hs hl (hf i i.property)
  refine ⟨mix a hc, ?_⟩
  change Fintype.card (Unit ⊕ (Σ i, (a i).R)) ≤ _
  rw [Fintype.card_sum, Fintype.card_unit, Fintype.card_sigma]
  have hb' (i : C) : Fintype.card (a i).R ≤ 2^A.card :=
    (hb i).trans (Nat.pow_le_pow_right Nat.zero_lt_two (card_le_card (erase_subset _ _)))
  refine Nat.add_le_add_left ((sum_le_sum (s:=univ) (fun i _ => hb' i)).trans ?_) _
  rw [sum_const, card_univ, Fintype.card_coe, smul_eq_mul]
  exact Nat.mul_le_mul_right _ (card_le_card hC)


omit [DecidableEq V] in
theorem Ready.small (ha : Ready G A) : Small G A := by
  obtain ⟨a, _, hc⟩ := ha
  let b : Patch G A (3/5) :=
    {a with bound := fun M hm hs => (a.bound M hm hs).trans (by norm_num)}
  refine ⟨b,hc.trans ?_⟩
  by_cases h : A.card = 0
  · simp [h]
  exact (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero h)).trans (Nat.le_add_left _ _)

/-- A bounded inner component can be a forest, grow from a four-cycle, or
have six distinct vertices whose individual deletion leaves a forest. -/
def Piece (G : V → Finset V) (A : Finset V) : Prop :=
  Forest G A ∨ (∃ e : Fin 4 ↪ V, Induced square G e ∧ Grows G (univ.image e) A) ∨
    (∃ C ⊆ A, 6 ≤ C.card ∧ ∀ i ∈ C, Forest G (A.erase i))

theorem Piece.small (hs : ∀ i j, j ∈ G i ↔ i ∈ G j) (hl : ∀ i, i ∉ G i)
    (hp : Piece G A) : Small G A := by
  rcases hp with hf | ⟨e,he,hg⟩ | ⟨C,hc,hn,hf⟩
  · exact (forest_ready hs hl hf).small
  · exact (square_grown hs hl e he hg).small
  · exact long_cycle hs hl hc hn hf

#print axioms Piece.small

#print axioms long_cycle
end
end Comb.Critical.Inner
