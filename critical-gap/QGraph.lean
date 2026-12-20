import Protocol
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# Computational basis phases of a marked graph state

The sign of each amplitude is the parity of the occupied edges plus the
parity at the marked vertices. Orient edges by any fixed numbering so each
undirected edge contributes exactly once.
-/

namespace Comb.Quantum

open Finset
noncomputable section
set_option autoImplicit false

abbrev Bit := ZMod 2

variable {V : Type} [Fintype V]

def forward (N : V → Finset V) (i : V) : Finset V :=
  (N i).filter fun j => Fintype.equivFin V i < Fintype.equivFin V j

def quadratic (N : V → Finset V) (t : V → Bit) : Bit :=
  ∑ i, ∑ j ∈ forward N i, t i * t j

def marked (N : V → Finset V) (M : Finset V) (t : V → Bit) : Bit :=
  quadratic N t + ∑ i ∈ M, t i

def neighbor (N : V → Finset V) (x : V → Bit) (i : V) : Bit :=
  ∑ j ∈ N i, x j

variable {N : V → Finset V}

private theorem split_edges (hs : ∀ i j, j ∈ N i ↔ i ∈ N j) (hl : ∀ i, i ∉ N i)
    (f : V → V → Bit) :
    (∑ i, ∑ j ∈ N i, f i j) = ∑ i, ∑ j ∈ forward N i, (f i j + f j i) := by
  classical
  suffices ∀ i, (∑ j ∈ N i, f i j) =
      (∑ j ∈ forward N i, f i j) + ∑ j : V, if i ∈ forward N j then f i j else 0 by
    simp_rw [this, sum_add_distrib]
    congr 1
    rw [sum_comm]
    simp_rw [← sum_filter, filter_mem_eq_inter, univ_inter]
  intro i
  have hrev : (N i).filter (fun j => ¬ Fintype.equivFin V i < Fintype.equivFin V j) =
      univ.filter fun j => i ∈ forward N j := by
    ext j
    simp only [mem_filter, mem_univ, true_and, forward, hs i j]
    by_cases hij : i = j
    · subst j
      simp [hl]
    have hn := (Fintype.equivFin V).injective.ne hij
    exact and_congr_right fun _ => by rw [not_lt, le_iff_lt_or_eq, or_iff_left (Ne.symm hn)]
  rw [← sum_filter, ← hrev]
  exact (sum_filter_add_sum_filter_not (N i) _ _).symm

theorem quadratic_add (hs : ∀ i j, j ∈ N i ↔ i ∈ N j) (hl : ∀ i, i ∉ N i)
    (t x : V → Bit) :
    quadratic N (t + x) = quadratic N t + quadratic N x + ∑ i, t i * neighbor N x i := by
  have hcross : (∑ i, t i * neighbor N x i) =
      ∑ i, ∑ j ∈ forward N i, (t i * x j + t j * x i) := by
    simp only [neighbor, mul_sum]
    exact split_edges hs hl (fun i j => t i * x j)
  rw [hcross]
  unfold quadratic
  simp only [← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp only [Pi.add_apply]
  ring

theorem marked_shift (hs : ∀ i j, j ∈ N i ↔ i ∈ N j) (hl : ∀ i, i ∉ N i)
    (M : Finset V) (t x : V → Bit) :
    marked N M (t + x) + marked N M t =
      (∑ i ∈ M, x i) + quadratic N x + ∑ i, t i * neighbor N x i := by
  unfold marked
  rw [quadratic_add hs hl]
  simp only [Pi.add_apply, sum_add_distrib]
  conv_rhs => rw [← zero_add (∑ i ∈ M, x i), ← add_self_binary (quadratic N t + ∑ i ∈ M, t i)]
  ac_rfl

#print axioms marked_shift

end
end Comb.Quantum
