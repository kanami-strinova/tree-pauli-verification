import CritUpperFinal

namespace Comb.Critical
open Finset Filter Quantum
open scoped Classical Topology
noncomputable section
set_option autoImplicit false

variable {d N S : ℕ} {G : Graph N} {ν : ℝ}

/-- Equivalence to directly counting distinct settings even if repeated
settings are followed by different classical accept functions. -/
theorem distinct_iff (hG : Regular d G) : Achieves S ν N G ↔
    ∃ (R : Type) (_ : Fintype R) (P : R → Sites N → Axis)
      (w : R → ℝ) (accept : R → (Sites N → Bit) → ℝ),
      (univ.image P).card ≤ S ∧ Rule w accept ∧ GapAt G P w accept ν := by
  constructor
  · rintro ⟨R, _, hs, P, w, f, hh⟩
    exact ⟨R, inferInstance, P, w, f,
      card_image_le.trans (by rwa [card_univ]), hh⟩
  rintro ⟨R, _, P, w, f, hs, hf, hg⟩
  obtain ⟨hp, ht, hb⟩ := (gap_iff hG.symm hG.loopless P w ν).mp ⟨f, hf, hg⟩
  let s : R → ↥(univ.image P) := fun r => ⟨P r, mem_image_of_mem _ (mem_univ r)⟩
  let W (b : ↥(univ.image P)) := ∑ r with s r = b, w r
  refine (achieves_iff hG).mpr ⟨↥(univ.image P), inferInstance,
    by rwa [Fintype.card_coe], Subtype.val, W, ?_, (sum_fiberwise univ s w).trans ht, ?_⟩
  · intro b
    obtain ⟨r, _, hr⟩ := mem_image.mp b.property
    exact sum_pos (fun r _ => hp r) ⟨r, mem_filter.mpr ⟨mem_univ _, Subtype.ext hr⟩⟩
  · intro M hM
    unfold W
    rw [sum_fiberwise_eq_sum_filter]
    refine le_trans (le_of_eq (sum_congr ?_ (fun _ _ => rfl))) (hb M hM)
    ext r
    simp only [mem_filter, mem_univ, true_and, mem_passingRows, s]

def shore : Sites N → Bool
  | .inl _ => true
  | .inr _ => false

def two (b : Bool) (i : Sites N) := if shore i = b then Axis.X else Axis.Z

theorem two_rows (hG : Regular d G) : Achieves 2 (1/2) N G := by
  refine (achieves_iff hG).mpr ⟨Bool, inferInstance, le_of_eq Fintype.card_bool, two,
    fun _ => 1/2, fun _ => by norm_num, by norm_num [Fintype.sum_bool], ?_⟩
  rintro M ⟨i, hi⟩
  let x : Sites N → Bit := fun j => if j = i then 1 else 0
  have hx : Compatible G (two (shore i)) x := by
    intro j
    unfold two
    by_cases hj : shore j = shore i
    · rw [if_pos hj]
      have hn : i ∉ G j := by
        cases i <;> cases j <;> simp [shore] at hj ⊢
        · exact hG.left _ _
        · exact hG.right _ _
      exact sum_eq_zero (f := x) fun k hk => if_neg fun (he : k = i) => hn (he ▸ hk)
    · rw [if_neg hj]
      exact if_neg fun he => hj (congrArg shore he)
  have hs : passingRows G two M ⊆ {!shore i} := by
    intro b hb
    have hn : b ≠ shore i := by
      rintro rfl'
      rw [rfl'] at hb
      have hz := mem_passingRows.mp hb x hx
      simp [x, hi] at hz
    simp [Bool.eq_not_of_ne hn]
  refine (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by norm_num)).trans ?_
  norm_num

theorem baseline (d : ℕ) : (1:ℝ)/2 ≤ gamma d := by
  refine le_gamma ⟨2, ?_⟩ (by constructor <;> norm_num)
  intro δ hδ
  filter_upwards [eventually_gt_atTop d] with N hN
  refine ⟨cyclic_sample_nonempty (by omega) hN.le, ?_⟩
  rw [filter_true_of_mem (s := sample d N) (p := Achieves 2 (1/2) N) (fun G hG => two_rows (mem_filter.mp hG).2)]
  exact mul_le_of_le_one_left (Nat.cast_nonneg _) (by linarith)

theorem gamma_tends_half : Tendsto gamma atTop (𝓝 (1/2)) := by
  have h : Tendsto (fun d => 1/2 + (2+1)*scale d) atTop (𝓝 (1/2)) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ)/2)).add (scale_zero.const_mul (2+1))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall baseline) (critical_upper 1 zero_lt_one)

#print axioms distinct_iff
#print axioms baseline
#print axioms gamma_tends_half

end
end Comb.Critical

