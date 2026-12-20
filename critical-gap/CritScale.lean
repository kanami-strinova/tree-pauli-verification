import CritModel
namespace Comb.Critical
open Finset Filter Quantum
open scoped Classical Topology
noncomputable section
set_option autoImplicit false


def scale (d : ℕ) : ℝ := Real.log d / (d : ℝ)^2
def palette (η : ℝ) (d : ℕ) := ⌈(1+η)/4 / scale d⌉₊ + 2*d + 1

theorem scale_pos {d : ℕ} (hd : 1 < d) : 0 < scale d :=
  div_pos (Real.log_pos (by exact_mod_cast hd)) (pow_pos (Nat.cast_pos.mpr (show 0 < d by omega)) _)

theorem palette_pos (η : ℝ) (d : ℕ) : (0:ℝ) < palette η d :=
  Nat.cast_pos.mpr (Nat.succ_pos _)

private theorem log_d : Tendsto (fun d : ℕ => Real.log d / d) atTop (𝓝 0) :=
  Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop

private theorem inv_d : Tendsto (fun d : ℕ => (d:ℝ)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop

theorem scale_zero : Tendsto scale atTop (𝓝 0) := by
  unfold scale
  simpa [div_eq_mul_inv, pow_two, mul_assoc] using log_d.mul inv_d

/-- The exact integer ceiling and all repair colours disappear on this scale. -/
theorem palette_limit {η : ℝ} (hη : 0 < η) :
    Tendsto (fun d => (palette η d : ℝ) * scale d) atTop (𝓝 ((1+η)/4)) := by
  have hu : Tendsto (fun d : ℕ => (1+η)/4 + 2 * (Real.log d / d) + 2 * scale d)
      atTop (𝓝 ((1+η)/4)) := by
    simpa using ((tendsto_const_nhds (x := (1+η)/4)).add (log_d.const_mul 2)).add
      (scale_zero.const_mul 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · filter_upwards [eventually_gt_atTop 1] with d hd
    apply (div_le_iff₀ (scale_pos hd)).mp
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (by unfold palette; omega))
  · filter_upwards [eventually_gt_atTop 1] with d hd
    have hs := scale_pos hd
    have h := Nat.ceil_lt_add_one (show 0 ≤ (1+η)/4 / scale d by positivity)
    have h' := (mul_lt_mul_of_pos_right h hs)
    rw [add_mul, div_mul_cancel₀ _ hs.ne', one_mul] at h'
    have he : (d:ℝ) * scale d = Real.log d / d := by
      have hp : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
      unfold scale
      field_simp
      ring
    unfold palette
    push_cast
    linarith

def target (η : ℝ) (d : ℕ) : ℝ :=
  (1 - 1 / (d:ℝ)^2) * ((1 + (1-2*η) / palette η d) / 2)

theorem target_limit {η : ℝ} (hη : 0 < η) :
    Tendsto (fun d => (target η d - 1/2) / scale d) atTop (𝓝 (2 * (1-2*η)/(1+η))) := by
  have hl : Tendsto (fun d : ℕ => (Real.log d)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have ha : Tendsto (fun d : ℕ => 1 - ((d:ℝ)⁻¹)^2) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub (inv_d.pow 2)
  have hd := ((ha.mul_const ((1-2*η)/2)).div (palette_limit hη) (by positivity)).sub
    (hl.div_const 2)
  rw [show 1 * ((1-2*η)/2) / ((1+η)/4) - 0/2 = 2 * (1-2*η)/(1+η) by
    field_simp; ring] at hd
  apply hd.congr'
  filter_upwards [eventually_gt_atTop 1] with d hd
  have hp : (1:ℝ) < d := by exact_mod_cast hd
  have h0 := Real.log_pos hp
  have hk := palette_pos η d
  dsimp [target, scale]
  field_simp
  ring


theorem target_unit {η : ℝ} {d : ℕ} (hd : 1 < d) (hη : 0 < η) (hη' : η < 1/2) :
    target η d ∈ Set.Icc (0:ℝ) 1 := by
  have hk : 1 ≤ (palette η d : ℝ) := by exact_mod_cast (show 1 ≤ palette η d by unfold palette; omega)
  have h1 : 1 < (d:ℝ) := by exact_mod_cast hd
  have he : 1 ≤ (d:ℝ)^2 := one_le_pow₀ h1.le
  have ha : 0 ≤ 1 - 1 / (d:ℝ)^2 := sub_nonneg.mpr ((div_le_iff₀ (by positivity)).mpr (by rw [one_mul]; exact he))
  have hb : 0 ≤ (1-2*η)/palette η d := div_nonneg (by linarith) (by positivity)
  have hc : (1-2*η)/palette η d ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  unfold target
  exact ⟨mul_nonneg ha (by positivity),
    mul_le_one₀ (sub_le_self _ (by positivity)) (by positivity) (by linarith)⟩

#print axioms target_limit

end
end Comb.Critical

