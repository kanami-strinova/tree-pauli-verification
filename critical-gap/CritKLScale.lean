import CritKL

/-!
# Scale of the entropy penalty

Fix η > 0 before sending d to infinity. We keep the ceiling in the colour count,
and compare the coefficients after division by d².
-/

namespace Comb.CritKL

open Real Filter
open scoped Topology

set_option autoImplicit false
noncomputable section

def colours (η : ℝ) (d : ℕ) : ℕ :=
  ⌈(1 + η) * (d : ℝ)^2 / (4 * log d)⌉₊

theorem log_power_vanishes (m : ℕ) :
    Tendsto (fun d : ℕ => (log d)^m / d) atTop (𝓝 0) := by
  simpa only [Function.comp_def, one_mul, add_zero] using
    (tendsto_pow_log_div_mul_add_atTop 1 0 m one_ne_zero).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))

private theorem log_vanishes :
    Tendsto (fun d : ℕ => log d / d) atTop (𝓝 0) := by
  simpa only [pow_one] using log_power_vanishes 1

private theorem log_sq_vanishes :
    Tendsto (fun d : ℕ => log d / (d : ℝ)^2) atTop (𝓝 0) := by
  simpa only [div_div, sq] using
    log_vanishes.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))

private theorem d_gt_one : ∀ᶠ d : ℕ in atTop, 1 < (d : ℝ) :=
  tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop _)

theorem colours_scaled {η : ℝ} (hη : 0 < η) :
    Tendsto (fun d : ℕ => (colours η d : ℝ) * (log d / (d : ℝ)^2))
      atTop (𝓝 ((1 + η) / 4)) := by
  have h := log_sq_vanishes.const_add ((1 + η) / 4)
  rw [add_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_
  · filter_upwards [d_gt_one] with d hd
    have hl := log_pos hd
    have hn := zero_lt_one.trans hd
    calc
      _ = ((1 + η) * (d : ℝ)^2 / (4 * log d)) * (log d / (d : ℝ)^2) := by
        field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity)
  · filter_upwards [d_gt_one] with d hd
    have hl := log_pos hd
    have hn := zero_lt_one.trans hd
    calc
      _ ≤ ((1 + η) * (d : ℝ)^2 / (4 * log d) + 1) * (log d / (d : ℝ)^2) :=
        mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (by positivity)).le (by positivity)
      _ = _ := by field_simp; ring

theorem colours_large {η : ℝ} (hη : 0 < η) :
    ∀ᶠ d : ℕ in atTop, 10 * d < colours η d := by
  have h := log_vanishes.const_mul 10
  rw [mul_zero] at h
  filter_upwards [d_gt_one, h.eventually_lt (colours_scaled hη) (by positivity)] with d hd hk
  have hl := log_pos hd
  have hn := zero_lt_one.trans hd
  have he : 10 * (log d / (d : ℝ)) = 10 * (d : ℝ) * (log d / (d : ℝ)^2) := by
    field_simp; ring
  rw [he] at hk
  exact_mod_cast (lt_of_mul_lt_mul_right hk (by positivity))

theorem log_colours_scaled {η : ℝ} (hη : 0 < η) :
    Tendsto (fun d : ℕ => (log (colours η d) - 1) / log d) atTop (𝓝 2) := by
  have ht := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have h₁ := (((colours_scaled hη).log (by positivity)).sub_const 1).div_atTop ht
  have h₂ := isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp ht
  have h := (h₁.sub h₂).add_const 2
  rw [sub_zero, zero_add] at h
  apply h.congr'
  filter_upwards [d_gt_one, colours_large hη] with d hd hk
  have hl := log_pos hd
  have hn := zero_lt_one.trans hd
  have hk' : 0 < (colours η d : ℝ) := by exact_mod_cast (show 0 < colours η d by omega)
  simp only [Function.comp_apply, id_eq]
  rw [log_mul hk'.ne' (by positivity), log_div hl.ne' (by positivity), log_pow]
  push_cast
  field_simp
  ring

theorem entropy_coefficient_scaled {η : ℝ} (hη : 0 < η) :
    Tendsto (fun d : ℕ => (colours η d : ℝ) * (log (colours η d) - 1) / (d : ℝ)^2)
      atTop (𝓝 ((1 + η) / 2)) := by
  have h := (colours_scaled hη).mul (log_colours_scaled hη)
  rw [show (1 + η) / 4 * 2 = (1 + η) / 2 by ring] at h
  apply h.congr'
  filter_upwards [d_gt_one] with d hd
  have hl := log_pos hd
  have hn := zero_lt_one.trans hd
  field_simp
  ring

def matchingCoeff (d : ℕ) (e : ℝ) : ℝ :=
  (d : ℝ) * (d - 1 : ℝ) / 2 * (1 + e)

theorem matching_coefficient_scaled {e : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0)) :
    Tendsto (fun d : ℕ => matchingCoeff d (e d) / (d : ℝ)^2) atTop (𝓝 (1 / 2)) := by
  have h₁ := (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have h := ((h₁.const_sub 1).div_const 2).mul (he.const_add 1)
  rw [sub_zero, add_zero, mul_one] at h
  apply h.congr'
  filter_upwards [d_gt_one] with d hd
  have hn := zero_lt_one.trans hd
  unfold matchingCoeff
  field_simp
  ring

/-- The coefficient inequality used in the overlap optimization, derived with
the rounded value of k and any vanishing relative matching error. -/
theorem coefficients_eventually {η : ℝ} (hη : 0 < η) {e : ℕ → ℝ}
    (he : Tendsto e atTop (𝓝 0)) :
    ∀ᶠ d : ℕ in atTop, matchingCoeff d (e d) <
      (colours η d : ℝ) * (log (colours η d) - 1) := by
  filter_upwards [(matching_coefficient_scaled he).eventually_lt
    (entropy_coefficient_scaled hη) (by linarith)] with d hd
  exact lt_of_not_ge fun hn => (not_lt.mpr (div_le_div_of_nonneg_right hn (sq_nonneg _))) hd

/-- Any fixed logarithmic power in the numerator is sufficient. -/
theorem coefficients_log_error {η : ℝ} (hη : 0 < η) (C : ℝ) (m : ℕ) :
    ∀ᶠ d : ℕ in atTop, matchingCoeff d (C * ((log d)^m / d)) <
      (colours η d : ℝ) * (log (colours η d) - 1) := by
  exact coefficients_eventually hη (by simpa using (log_power_vanishes m).const_mul C)

theorem eventual_optimizer {η : ℝ} (hη : 0 < η) {e : ℕ → ℝ}
    (he : Tendsto e atTop (𝓝 0)) :
    ∀ᶠ d : ℕ in atTop, ∀ F : Table (colours η d) → ℝ,
      0 < F (uniform (colours η d)) →
      (∀ p, Balanced p → log (F p / F (uniform (colours η d))) ≤
        matchingCoeff d (e d) * distSq p) →
      IsGreatest (exponent F '' {p | Balanced p}) 0 ∧
      ∀ p, Balanced p → p ≠ uniform (colours η d) → exponent F p < 0 := by
  filter_upwards [colours_large hη, coefficients_eventually hη he] with d hd hc
  have hk : 0 < colours η d := by omega
  intro F hu hm
  exact ⟨exponent_max hk hu hm hc.le, fun p hp hn => exponent_neg hk hp hn (hm p hp) hc⟩

#print axioms entropy_coefficient_scaled
#print axioms coefficients_log_error
#print axioms eventual_optimizer

end
end Comb.CritKL
