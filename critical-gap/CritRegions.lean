import CritCluster
import CritRepairFour

namespace Comb.Critical
open Finset Filter Quantum
open scoped Classical Topology
noncomputable section
set_option autoImplicit false


theorem all_regions : LocalRegions := by
  filter_upwards [eventually_ge_atTop 2] with d hd
  intro L
  let k := (1+d)^L
  let H := innerSize d k (depthLimit L d k)
  refine ⟨Inner.innerCap H, (small_sparse_whp d H hd).mono ?_⟩
  intro N G hG hs
  exact decompose hG (fun C hC => four_core hG C hC.ne hC.deg hC.minimal)
    (by omega) le_rfl rfl hs

theorem critical_of_partial (h : NearlyColoured) :
    Tendsto (fun d : ℕ => (d:ℝ)^2 / Real.log d * (gamma d - 1/2)) atTop (𝓝 2) :=
  critical_two h all_regions

#print axioms all_regions
#print axioms critical_of_partial

end
end Comb.Critical

