import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sets

namespace Comb

open Finset

/-- Double-count incidences ending in the active set. Of the four incidences
per active vertex, at most four per inactive vertex can cross the cut. -/
theorem active_density {V : Type*} [Fintype V] [DecidableEq V]
    (N : V → Finset V) (U : Finset V)
    (hsymm : ∀ i j, j ∈ N i ↔ i ∈ N j) (hreg : ∀ i, (N i).card = 4)
    (hu : 2 * Fintype.card V ≤ 3 * U.card) :
    2 * U.card ≤ ∑ i ∈ U, (U ∩ N i).card := by
  have hall : (∑ i : V, (U ∩ N i).card) = U.card * 4 := by
    calc
      _ = ∑ i : V, ∑ j ∈ U, if i ∈ N j then 1 else 0 := by
        refine sum_congr rfl (fun i _ => ?_)
        rw [← filter_mem_eq_inter, card_eq_sum_ones, sum_filter]
        exact sum_congr rfl (fun j _ => by simp only [hsymm i j])
      _ = ∑ j ∈ U, ∑ i : V, if i ∈ N j then 1 else 0 := sum_comm
      _ = U.card * 4 := by
        apply sum_const_nat
        intro j _
        rw [← sum_filter (fun i => i ∈ N j) (fun _ => (1 : ℕ)),
          filter_mem_eq_inter, univ_inter, ← card_eq_sum_ones, hreg]
  have hout : (∑ i ∈ Uᶜ, (U ∩ N i).card) ≤ Uᶜ.card * 4 := by
    calc
      _ ≤ ∑ i ∈ Uᶜ, (N i).card := sum_le_sum fun _ _ => card_le_card inter_subset_right
      _ = Uᶜ.card * 4 := sum_const_nat fun i _ => hreg i
  rw [← sum_add_sum_compl U] at hall
  have hsize := card_add_card_compl U
  omega

end Comb
