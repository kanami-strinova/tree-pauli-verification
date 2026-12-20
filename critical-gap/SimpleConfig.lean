import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Prod

namespace Comb

/-- Four labelled ports at each vertex on one side of the bipartition. -/
abbrev Pin (A : Type) := A × Fin 4

/-- No two edges at a left vertex lead to the same right vertex. -/
def SimpleConfig {A : Type} (σ : Pin A ≃ Pin A) : Prop :=
  ∀ i : A, Function.Injective (fun k : Fin 4 => (σ (i, k)).1)

instance {A : Type} [Fintype A] [DecidableEq A] (σ : Pin A ≃ Pin A) :
    Decidable (SimpleConfig σ) := by
  unfold SimpleConfig Function.Injective
  exact inferInstance

end Comb
