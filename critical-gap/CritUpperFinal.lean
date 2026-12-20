import CritCompressMoment
import CritForestWhp
import CritLimit

namespace Comb.Critical
open Finset Filter Quantum
open scoped Classical Topology
noncomputable section
set_option autoImplicit false


/-- No graph, moment, or protocol hypothesis. -/
theorem critical_upper (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ d : ℕ in atTop, gamma d ≤ 1/2 + (2+ε) * (Real.log d / (d:ℝ)^2) := by
  filter_upwards [eventually_gt_atTop 0, forest_upper ε hε] with d hd h
  exact h (thin_whp hd)

/-- Epsilon formulation of the normalized upper limit. -/
theorem critical_upper_scaled (b : ℝ) (hb : 2 < b) :
    ∀ᶠ d : ℕ in atTop, (d:ℝ)^2 / Real.log d * (gamma d - 1/2) < b := by
  filter_upwards [eventually_gt_atTop 1, critical_upper ((b-2)/2) (by linarith)] with d hd h
  rw [show (d:ℝ)^2 / Real.log d * (gamma d - 1/2) =
      (gamma d - 1/2) / scale d by rw [scale, div_div_eq_mul_div]; ring]
  apply (div_lt_iff₀ (scale_pos hd)).mpr
  unfold scale
  have hp := scale_pos hd
  unfold scale at hp
  nlinarith

#print axioms critical_upper
#print axioms critical_upper_scaled

end
end Comb.Critical

