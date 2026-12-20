import CritKLSecond

namespace Comb.Critical

open Finset
open scoped Classical
set_option autoImplicit false

/-- A colouring with few left vertices witnessing a repeated neighbour colour.
Each such vertex can cost at most d deletions on the opposite shore. -/
def FewBad (k K : ℕ) {N d : ℕ} (σ : CritKL.Perm N d) : Prop :=
  ∃ x : CritKL.Coloring N k,
    K*d*(univ.filter fun i => ¬ Function.Injective (fun j => x (σ (i,j)).1)).card ≤ N

end Comb.Critical
