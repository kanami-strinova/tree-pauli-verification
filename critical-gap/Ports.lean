import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sets

namespace Comb

open Finset

set_option autoImplicit false

variable {V : Type} [Fintype V] [DecidableEq V]

/-- An oriented incidence in the induced subgraph on `C`, with the initial
vertex bundled as a member of `C`. -/
def ports (N : V → Finset V) (C : Finset V) :=
  (univ : Finset (C × V)).filter fun p => p.2 ∈ C ∩ N p.1

/-- Count the ports satisfying any restriction on their initial vertex. -/
theorem port_filter_card (N : V → Finset V) (C : Finset V)
    (p : C → Prop) [DecidablePred p] :
    #{j : ports N C | p j.val.1} = ∑ i : C with p i, (C ∩ N i).card := by
  rw [card_filter, sum_coe_sort (ports N C) (fun j => if p j.1 then 1 else 0)]
  unfold ports
  rw [sum_filter, Fintype.sum_prod_type, sum_filter]
  refine sum_congr rfl (fun i _ => ?_)
  by_cases hi : p i
  · simp only [if_pos hi, ← card_filter, filter_mem_eq_inter, univ_inter]
  · simp [hi]

/-- No class can contribute more than four ports for each of its vertices. -/
theorem port_mult {B : Type} [DecidableEq B] (N : V → Finset V) (C : Finset V)
    (c : C → B) (M : ℕ) (hreg : ∀ i, (N i).card = 4)
    (hm : ∀ b, (univ.filter fun i => c i = b).card ≤ M) (i : ports N C) :
    (univ.filter fun j : ports N C => c j.val.1 = c i.val.1).card ≤ 4 * M := by
  rw [port_filter_card N C (fun j => c j = c i.val.1)]
  calc
    _ ≤ ∑ _j : C with c _j = c i.val.1, 4 :=
      sum_le_sum fun j _ => (card_le_card inter_subset_right).trans (hreg j).le
    _ ≤ 4 * M := by
      rw [sum_const_nat (m := 4) (fun _ _ => rfl), mul_comm]
      exact Nat.mul_le_mul_left 4 (hm _)

/-- The total number of ports is the sum of the induced degrees. -/
theorem port_card (N : V → Finset V) (C : Finset V) :
    Fintype.card (ports N C) = ∑ i ∈ C, (C ∩ N i).card := by
  have h := port_filter_card N C (fun _ => True)
  simpa only [filter_true_of_mem (fun _ _ => trivial), card_univ,
    sum_coe_sort C (fun i => (C ∩ N i).card)] using h

/-- Induced degrees between two and four give linear bounds on the port count. -/
theorem port_bounds (N : V → Finset V) (C : Finset V)
    (hreg : ∀ i, (N i).card = 4) (hmin : ∀ i ∈ C, 2 ≤ (C ∩ N i).card) :
    2 * C.card ≤ Fintype.card (ports N C) ∧ Fintype.card (ports N C) ≤ 4 * C.card := by
  rw [port_card]
  constructor
  · calc
      2 * C.card = ∑ _i ∈ C, 2 := by
        rw [sum_const_nat (m := 2) (fun _ _ => rfl), mul_comm]
      _ ≤ _ := sum_le_sum hmin
  · calc
      _ ≤ ∑ _i ∈ C, 4 :=
        sum_le_sum fun i _ => (card_le_card inter_subset_right).trans (hreg i).le
      _ = 4 * C.card := by rw [sum_const_nat (m := 4) (fun _ _ => rfl), mul_comm]

end Comb
