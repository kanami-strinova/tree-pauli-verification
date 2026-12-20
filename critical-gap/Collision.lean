import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sets
import Mathlib.Tactic.Ring

/-!
# Counting collisions in a finite family of labelings

The collision count includes both orientations and the diagonal. We first
bound it below for every sample by Cauchy–Schwarz, then average the excess
over this floor. All bounds use natural numbers, including the threshold
for the fraction of good samples.
-/

namespace Comb
open Finset

set_option autoImplicit false

variable {Ω P Q B : Type*} [Fintype P] [DecidableEq Q]

/-- Ordered pairs of half-edges with matching labels in a given sample. -/
def collision (tag : Ω → P → Q) (ω : Ω) : ℕ :=
  ∑ i : P, #{j : P | tag ω j = tag ω i}

variable [Fintype Q]

/-- Each label contributes the square of the size of its fiber. -/
theorem collision_eq_sum_sq (tag : Ω → P → Q) (ω : Ω) :
    collision tag ω = ∑ x : Q, (#{i : P | tag ω i = x}) ^ 2 := by
  unfold collision
  rw [← sum_fiberwise univ (tag ω)]
  refine sum_congr rfl ?_
  intro x _
  rw [pow_two]
  apply sum_const_nat
  intro i hi
  rw [(mem_filter.mp hi).2]

/-- Cauchy–Schwarz gives a deterministic lower bound, even for empty types. -/
theorem collision_lower (tag : Ω → P → Q) (ω : Ω) :
    Fintype.card P * Fintype.card P ≤ Fintype.card Q * collision tag ω := by
  let n := fun x : Q => #{i : P | tag ω i = x}
  have hs : (∑ x : Q, n x) = Fintype.card P := by
    simpa [n] using sum_card_fiberwise_eq_card_filter univ univ (tag ω)
  have h := sum_mul_sq_le_sq_mul_sq univ (fun _ : Q => (1 : ℕ)) n
  simp only [one_mul, hs, one_pow, ← card_eq_sum_ones, card_univ] at h
  rw [collision_eq_sum_sq, ← pow_two]
  exact h

variable [Fintype Ω]

omit [Fintype Q] in
/-- Summing the matching counts first over half-edges or first over samples
counts the same triples. -/
theorem collision_sum_swap (tag : Ω → P → Q) :
    (∑ ω : Ω, collision tag ω) =
      ∑ i : P, ∑ j : P, #{ω : Ω | tag ω j = tag ω i} := by
  unfold collision
  rw [sum_comm]
  refine sum_congr rfl (fun i _ => ?_)
  simp only [card_filter]
  exact sum_comm

variable [DecidableEq B]

/-- Equal-class pairs may collide on every sample. For the rest we use
the assumed bound on the number of samples yielding a collision. -/
theorem collision_sum_upper (c : P → B) (tag : Ω → P → Q) (M : ℕ)
    (hclass : ∀ i : P, #{j : P | c j = c i} ≤ M)
    (hdiff : ∀ i j : P, c i ≠ c j →
      #{ω : Ω | tag ω i = tag ω j} * Fintype.card Q ≤ Fintype.card Ω) :
    (∑ ω : Ω, Fintype.card Q * collision tag ω) ≤
      Fintype.card Ω * (Fintype.card P * Fintype.card P +
        Fintype.card Q * M * Fintype.card P) := by
  let q := Fintype.card Q
  let L := Fintype.card P
  let n := Fintype.card Ω
  have hpair (i j : P) : q * #{ω : Ω | tag ω j = tag ω i} ≤
      n + (if c j = c i then q * n else 0) := by
    by_cases h : c j = c i
    · rw [if_pos h]
      exact le_trans (Nat.mul_le_mul_left q (card_le_univ _)) (Nat.le_add_left _ _)
    · rw [if_neg h, add_zero, mul_comm]
      exact hdiff j i h
  have hrow (i : P) :
      q * (∑ j : P, #{ω : Ω | tag ω j = tag ω i}) ≤ L * n + M * (q * n) := by
    rw [mul_sum]
    refine le_trans (sum_le_sum (fun j _ => hpair i j)) ?_
    rw [sum_add_distrib, ← sum_filter (fun j => c j = c i) (fun _ => q * n),
      sum_const_nat (m := n) (fun _ _ => rfl),
      sum_const_nat (m := q * n) (fun _ _ => rfl), card_univ]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (hclass i)) _
  rw [← mul_sum, collision_sum_swap, mul_sum]
  refine le_trans (sum_le_sum (fun i _ => hrow i)) ?_
  rw [sum_const_nat (m := L * n + M * (q * n)) (fun _ _ => rfl), card_univ]
  change L * (L * n + M * (q * n)) ≤ n * (L * L + q * M * L)
  exact le_of_eq (by ring)

/-- An integer form of Markov's inequality applied to the excess over a floor.
The additional unit on bad samples handles a zero excess budget as well. -/
theorem half_le_twice_excess (f : Ω → ℕ) (a b : ℕ)
    (hmin : ∀ ω, a ≤ f ω) (hsum : (∑ ω, f ω) ≤ Fintype.card Ω * (a + b)) :
    Fintype.card Ω ≤ 2 * #{ω : Ω | f ω ≤ a + 2 * b} := by
  classical
  let G := univ.filter (fun ω : Ω => f ω ≤ a + 2 * b)
  have hpoint (ω : Ω) : a + (if ω ∈ Gᶜ then 2 * b + 1 else 0) ≤ f ω := by
    by_cases h : ω ∈ Gᶜ
    · rw [if_pos h]
      have hbad : ¬ f ω ≤ a + 2 * b :=
        fun hgood => (mem_compl.mp h) (mem_filter.mpr ⟨mem_univ _, hgood⟩)
      omega
    · rw [if_neg h, add_zero]
      exact hmin ω
  have htot := (sum_le_sum (s := univ) (fun ω _ => hpoint ω)).trans hsum
  rw [sum_add_distrib, ← sum_filter (fun ω => ω ∈ Gᶜ) (fun _ => 2 * b + 1),
    filter_mem_eq_inter, univ_inter, sum_const_nat (m := a) (fun _ _ => rfl),
    sum_const_nat (m := 2 * b + 1) (fun _ _ => rfl), card_univ,
    Nat.mul_add (Fintype.card Ω) a b] at htot
  have hbudget := Nat.le_of_add_le_add_left htot
  change Fintype.card Ω ≤ 2 * G.card
  by_contra hsmall
  have hsize := card_add_card_compl G
  have hbig : Fintype.card Ω ≤ 2 * Gᶜ.card := by omega
  have hpos : 0 < Gᶜ.card := by omega
  have hmul := Nat.mul_le_mul_right b hbig
  have heq : Gᶜ.card * (2 * b + 1) = 2 * Gᶜ.card * b + Gᶜ.card := by ring
  omega

/-- At least half the samples have collision count at most the deterministic
floor plus twice the excess allowed by the size of each class, after scaling
all collision counts by the alphabet size. -/
theorem collision_half (c : P → B) (tag : Ω → P → Q) (M : ℕ)
    (hclass : ∀ i : P, #{j : P | c j = c i} ≤ M)
    (hdiff : ∀ i j : P, c i ≠ c j →
      #{ω : Ω | tag ω i = tag ω j} * Fintype.card Q ≤ Fintype.card Ω) :
    Fintype.card Ω ≤ 2 * #{ω : Ω | Fintype.card Q * collision tag ω ≤
      Fintype.card P * Fintype.card P + 2 * Fintype.card Q * M * Fintype.card P} := by
  rw [mul_assoc 2 (Fintype.card Q) M, mul_assoc 2]
  exact half_le_twice_excess (fun ω => Fintype.card Q * collision tag ω)
    (Fintype.card P * Fintype.card P) (Fintype.card Q * M * Fintype.card P)
    (collision_lower tag) (collision_sum_upper c tag M hclass hdiff)

end Comb
