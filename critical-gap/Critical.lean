import CritTail
import CritKLSufficient
import CritRepairTransfer
import CritRegions

/-!
# The critical constant

The only additional imports are the concentration/tail step, the
configuration-model second moment, the switchings/repair argument
and the short-cycle regions. No external mathematical hypotheses.
-/
namespace Comb.Critical
open Finset Filter Quantum
open scoped Classical Topology
noncomputable section
set_option autoImplicit false


theorem partial_colouring : NearlyColoured := by
  intro η hη _
  filter_upwards [CritKL.configuration_success hη, CritKL.colours_large hη,
      eventually_ge_atTop 2] with d hw hk hd
  obtain ⟨L,hL,h⟩ := hw
  letI : NeZero (CritKL.colours η d) := ⟨by omega⟩
  exact transfer_partial hd (few_bad_exp (k := CritKL.colours η d)
    (by omega : 0 < d) hL h)

theorem strong_colour (η : ℝ) (hη : 0 < η) (hh : η < 1/2) :
    ∀ᶠ d : ℕ in atTop, Whp d (Coloured (palette η d)) := by
  filter_upwards [partial_colouring η hη hh, eventually_ge_atTop 2] with d hh' hd
  exact colour_whp hd η hh'

/-- Natural logarithm. The inner high-probability limit and row budget
are bound inside gamma before the outer degree limit. -/
theorem critical_gap_constant_two :
    Tendsto (fun d : ℕ => (d:ℝ)^2 / Real.log d * (gamma d - 1/2)) atTop (𝓝 2) :=
  critical_of_partial partial_colouring

#print axioms partial_colouring
#print axioms strong_colour
#print axioms critical_gap_constant_two

end
end Comb.Critical

