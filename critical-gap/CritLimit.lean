import CritLayers
import CritUpper

namespace Comb.Critical
open Finset Filter Quantum
open scoped Classical Topology
noncomputable section
set_option autoImplicit false


/-- Three inputs remain explicit. No interchange of the limits in N and d. -/
theorem critical_of_layers
    (hc : ∀ᶠ d : ℕ in atTop, ∀ δ : ℝ, 0 < δ → Whp d (Thin δ))
    (hf : ∀ ε : ℝ, 0 < ε → ∀ᶠ d : ℕ in atTop, Whp d (Sparse (1/2 + (2+ε)*scale d)))
    (hl : ∀ η : ℝ, 0 < η → η < 1/2 → ∀ᶠ d : ℕ in atTop,
      ∃ S : ℕ, Whp d (Layers (d^2) S (outsideGap η d))) :
    Tendsto (fun d : ℕ => (d:ℝ)^2 / Real.log d * (gamma d - 1/2)) atTop (𝓝 2) := by
  have he (d : ℕ) : (d:ℝ)^2 / Real.log d * (gamma d - 1/2) =
      (gamma d - 1/2) / scale d := by
    rw [scale, div_div_eq_mul_div]
    ring
  simp_rw [he]
  apply tendsto_order.mpr
  constructor
  · intro z hz
    let η := min (1/4) ((2-z)/12)
    have hη : 0 < η := lt_min (by norm_num) (by linarith)
    have hη' : η < 1/2 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have hh : z < 2*(1-2*η)/(1+η) := by
      have hb : η ≤ (2-z)/12 := min_le_right _ _
      rw [lt_div_iff₀ (by positivity)]
      nlinarith
    filter_upwards [eventually_gt_atTop 1, hl η hη hη',
      (target_limit hη).eventually_const_lt hh] with d hd hw hd'
    obtain ⟨S, h⟩ := hw
    exact hd'.trans_le (div_le_div_of_nonneg_right
      (sub_le_sub (gamma_layers hd hη hη' h) le_rfl) (scale_pos hd).le)
  · intro z hz
    let ε := (z-2)/2
    have hε : 0 < ε := by unfold ε; linarith
    filter_upwards [eventually_gt_atTop 1, hc, hf ε hε] with d hd hcd hfd
    have hp := scale_pos hd
    have h := upper (by positivity) hcd hfd
    apply lt_of_le_of_lt (b := 2+ε)
    · apply (div_le_iff₀ hp).mpr
      linarith
    · unfold ε
      linarith

#print axioms critical_of_layers

end
end Comb.Critical

