import Critical

/-!
# Probability formulation and the two sides of the threshold

The upper side here is a high probability failure statement at each fixed
budget. It uses a finite bound, not a converse based on a supremum alone.
-/
namespace Comb.Critical
open Finset Filter Quantum
open scoped Classical Topology
noncomputable section
set_option autoImplicit false


variable {d S N : ℕ} {ν q : ℝ} {G : Graph N}

/-- Probability under the uniform labelled sample, with zero assigned to
the finitely many empty sample sizes. -/
def chance (d : ℕ) (E : Event) (N : ℕ) : ℝ :=
  ((sample d N).filter (E N)).card / ((sample d N).card : ℝ)

theorem whp_iff (d : ℕ) (E : Event) :
    Whp d E ↔ Tendsto (chance d E) atTop (𝓝 1) := by
  constructor
  · intro h
    apply tendsto_order.mpr
    constructor
    · intro a ha
      filter_upwards [h ((1-a)/2) (by linarith)] with N hn
      have hp : (0:ℝ) < (sample d N).card := Nat.cast_pos.mpr (card_pos.mpr hn.1)
      exact lt_of_lt_of_le (by linarith : a < 1 - (1-a)/2) ((le_div_iff₀ hp).mpr hn.2)
    · intro a ha
      refine Eventually.of_forall fun N => lt_of_le_of_lt ?_ ha
      exact div_le_one_of_le₀ (Nat.cast_le.mpr (card_le_card (filter_subset _ _))) (by positivity)
  · intro h δ hδ
    filter_upwards [eventually_gt_atTop d, h.eventually_const_lt (show 1-δ < 1 by linarith)]
      with N hN hh
    have hn := cyclic_sample_nonempty (by omega) hN.le
    exact ⟨hn,(le_div_iff₀ (Nat.cast_pos.mpr (card_pos.mpr hn))).mp hh.le⟩

theorem below_supremum (hv : 0 < ν) (h : ν < gamma d) : Attain d ν := by
  by_contra! hn
  apply not_le.mpr h
  refine gamma_le hv.le ?_
  rintro t _ ⟨S, hw⟩
  by_contra! hh
  apply hn
  refine ⟨S, hw.mono ?_⟩
  rintro N G _ ⟨R,_,hs,P,w,f,hr,hc,hg⟩
  exact ⟨R,inferInstance,hs,P,w,f,hr,hc,fun ψ hψ he =>
    (hg ψ hψ he).trans (sub_le_sub_left hh.le _)⟩

theorem above_forest (hd : 0 < d) (hf : Whp d (Sparse q)) (h : q < ν)
    (hu : ν ∈ Set.Icc (0:ℝ) 1) (S : ℕ) :
    Tendsto (chance d (Achieves S ν)) atTop (𝓝 0) := by
  let D : ℝ := 2 ^ S * S
  have hp : 0 < D + 1 := by unfold D; positivity
  let δ := (ν - q) / (D+1)
  have hδ : 0 < δ := div_pos (sub_pos.mpr h) hp
  have hw := (thin_whp hd δ hδ).inter hf
  apply tendsto_order.mpr
  refine ⟨fun a ha => .of_forall (fun _ => ha.trans_le (by unfold chance; positivity)),?_⟩
  intro a ha
  filter_upwards [hw (a/2) (half_pos ha), eventually_gt_atTop 0] with N hh hN
  let A := (sample d N).filter (Achieves S ν N)
  let E : Event := fun n g => Thin δ n g ∧ Sparse q n g
  letI : DecidablePred (E N) := fun x => Classical.propDecidable (E N x)
  let B := @Finset.filter _ (E N) (fun x => Classical.propDecidable (E N x)) (sample d N)
  have hB : (1-a/2)*((sample d N).card:ℝ) ≤ B.card := hh.2
  have hs : Disjoint A B := by
    refine disjoint_left.mpr fun G ha' hb' => ?_
    obtain ⟨hG,ha⟩ := mem_filter.mp ha'
    obtain ⟨_,hc,hf'⟩ := (Finset.mem_filter (p := E N)).mp hb'
    have hv : ν ≤ q + D * δ := finite_cap hN (mem_filter.mp hG).2 ha hu hc hf'
    have he : δ * (D + 1) = ν - q := div_mul_cancel₀ _ hp.ne'
    linarith
  have hc : A.card + B.card ≤ (sample d N).card := by
    rw [← card_union_of_disjoint hs]
    exact card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
  have hc' := (Nat.cast_le (α := ℝ)).mpr hc
  rw [Nat.cast_add] at hc'
  have hh' : (0:ℝ) < (sample d N).card := Nat.cast_pos.mpr (card_pos.mpr hh.1)
  apply (div_lt_iff₀ hh').mpr
  change (A.card:ℝ) < _
  nlinarith only [hc',hB,mul_pos ha hh']

/-- Finite constant budget below the threshold. For every fixed budget,
the probability of success tends to zero above the threshold. -/
theorem critical_threshold (ε : ℝ) (hε : 0 < ε) (h₂ : ε < 2) :
    ∀ᶠ d : ℕ in atTop,
      (∃ S : ℕ, Tendsto (chance d (Achieves S (1/2 + (2-ε)*scale d))) atTop (𝓝 1)) ∧
      (∀ S : ℕ, Tendsto (chance d (Achieves S (1/2 + (2+ε)*scale d))) atTop (𝓝 0)) := by
  have ht : Tendsto (fun d => 1/2+(2+ε)*scale d) atTop (𝓝 (1/2)) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ)/2)).add (scale_zero.const_mul (2+ε))
  filter_upwards [eventually_gt_atTop 1, forest_whp (ε/2) (half_pos hε),
    ht.eventually_lt_const (show (1:ℝ)/2 < 1 by norm_num),
    critical_gap_constant_two.eventually_const_lt (show 2-ε < 2 by linarith)] with d hd hf hu hh
  have hp := scale_pos hd
  constructor
  · have hv : 0 < 1/2+(2-ε)*scale d := by
      have := sub_pos.mpr h₂
      positivity
    rw [show (d:ℝ)^2 / Real.log d * (gamma d - 1/2) =
        (gamma d - 1/2) / scale d by rw [scale, div_div_eq_mul_div]; ring,
      lt_div_iff₀ hp] at hh
    obtain ⟨S,hS⟩ := below_supremum hv (show 1/2+(2-ε)*scale d < gamma d by linarith)
    exact ⟨S,(whp_iff _ _).mp hS⟩
  · exact above_forest (by omega) hf (by nlinarith [mul_pos hε hp])
      ⟨by positivity,hu.le⟩

#print axioms critical_threshold

end
end Comb.Critical

