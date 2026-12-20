import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Factorial ratio bound for an occupancy vector

Bounding each factorial after multiplying by the appropriate power of
`exp 1` makes the exponential factors cancel when the entries sum to `T`.
The estimates also cover empty classes and total size zero.
-/

namespace Comb
open Finset

set_option autoImplicit false

/-- The exponential tangent bound at `1/n`, raised to the power `n`. -/
private theorem pow_step_lower (n : ℕ) :
    ((n : ℝ) + 1) ^ n ≤ (n : ℝ) ^ n * Real.exp 1 := by
  by_cases hn : n = 0
  · simp [hn]
  have hne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have h : (n : ℝ) + 1 ≤ n * Real.exp (1 / n) := by
    calc
      _ = (n : ℝ) * (1 / n + 1) := by
        rw [mul_add, mul_one_div_cancel hne, mul_one, add_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (Nat.cast_nonneg _)
  have hp := pow_le_pow_left₀ (by positivity) h n
  rw [mul_pow, ← Real.exp_nat_mul, mul_one_div_cancel hne] at hp
  exact hp

/-- The tangent bound at `-1/(n+1)` gives the reverse comparison
when the exponent is raised from `n` to `n+1`. -/
private theorem pow_step_upper (n : ℕ) :
    (n : ℝ) ^ (n + 1) * Real.exp 1 ≤ ((n : ℝ) + 1) ^ (n + 1) := by
  have hpos : 0 < (n : ℝ) + 1 := by positivity
  have h : (n : ℝ) * Real.exp (1 / (n + 1)) ≤ n + 1 := by
    apply (le_div_iff₀ (Real.exp_pos _)).mp
    rw [div_eq_mul_inv, ← Real.exp_neg]
    calc
      _ = ((n : ℝ) + 1) * (-(1 / (n + 1)) + 1) := by
        rw [mul_add, mul_neg, mul_one_div_cancel hpos.ne', mul_one]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) hpos.le
  have hp := pow_le_pow_left₀ (by positivity) h (n + 1)
  rw [mul_pow, ← Real.exp_nat_mul, Nat.cast_succ, mul_one_div_cancel hpos.ne'] at hp
  exact hp

/-- Elementary lower estimate, in a form without division. -/
theorem factorial_exp_lower (n : ℕ) :
    (n : ℝ) ^ n ≤ (n.factorial : ℝ) * Real.exp 1 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
    calc
      _ = ((n : ℝ) + 1) * ((n : ℝ) + 1) ^ n := pow_succ' _ _
      _ ≤ ((n : ℝ) + 1) * ((n : ℝ) ^ n * Real.exp 1) :=
        mul_le_mul_of_nonneg_left (pow_step_lower n) (by positivity)
      _ ≤ ((n : ℝ) + 1) * ((n.factorial * Real.exp 1 ^ n) * Real.exp 1) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ih (Real.exp_pos _).le)
          (by positivity)
      _ = _ := by rw [pow_succ]; ring

private theorem factorial_exp_upper_pos (n : ℕ) (hn : 1 ≤ n) :
    (n.factorial : ℝ) * Real.exp 1 ^ n ≤ 4 * n * (n : ℝ) ^ n := by
  induction n, hn using Nat.le_induction with
  | base =>
    have he : Real.exp 1 ≤ 4 := by
      have h := pow_step_upper 1
      norm_num at h
      exact h
    simpa using he
  | succ n hn ih =>
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
    calc
      _ = ((n : ℝ) + 1) * ((n.factorial : ℝ) * Real.exp 1 ^ n) * Real.exp 1 := by
        rw [pow_succ]
        ring
      _ ≤ ((n : ℝ) + 1) * (4 * n * (n : ℝ) ^ n) * Real.exp 1 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ih (by positivity))
          (Real.exp_pos _).le
      _ = 4 * ((n : ℝ) + 1) * ((n : ℝ) ^ (n + 1) * Real.exp 1) := by
        rw [pow_succ]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_step_upper n) (by positivity)

/-- The factor `4 * (n + 1)` allows zero-size classes as well. -/
theorem factorial_exp_upper (n : ℕ) :
    (n.factorial : ℝ) * Real.exp 1 ^ n ≤ 4 * ((n : ℝ) + 1) * (n : ℝ) ^ n := by
  by_cases h : n = 0
  · norm_num [h]
  refine (factorial_exp_upper_pos n (by omega)).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right zero_le_one) (by norm_num)) (by positivity)

/-- A factorial ratio estimate with one polynomial factor per class. -/
theorem factorial_ratio {B : Type} [Fintype B] (f : B → ℕ) (T : ℕ)
    (hs : ∑ b, f b = T) :
    ((∏ b, (f b).factorial : ℕ) : ℝ) * (T : ℝ) ^ T ≤
      (T.factorial : ℝ) * (4 * (T + 1 : ℝ)) ^ (Fintype.card B) *
        ∏ b, (f b : ℝ) ^ (f b) := by
  have hclass (b : B) :
      ((f b).factorial : ℝ) * Real.exp 1 ^ f b ≤
        4 * (T + 1 : ℝ) * (f b : ℝ) ^ f b := by
    have hb : f b ≤ T :=
      (single_le_sum (f := f) (fun _ _ => Nat.zero_le _) (mem_univ b)).trans_eq hs
    exact (factorial_exp_upper (f b)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (add_le_add (Nat.cast_le.mpr hb) le_rfl) (by norm_num)) (by positivity))
  have hp := prod_le_prod (s := univ) (fun b _ => by positivity)
    (fun b _ => hclass b)
  rw [prod_mul_distrib, prod_mul_distrib, prod_pow_eq_pow_sum, hs,
    prod_const, card_univ] at hp
  rw [Nat.cast_prod]
  calc
    _ ≤ (∏ b, ((f b).factorial : ℝ)) * ((T.factorial : ℝ) * Real.exp 1 ^ T) :=
      mul_le_mul_of_nonneg_left (factorial_exp_lower T)
        (prod_nonneg (fun _ _ => Nat.cast_nonneg _))
    _ = (T.factorial : ℝ) * ((∏ b, ((f b).factorial : ℝ)) * Real.exp 1 ^ T) :=
      mul_left_comm _ _ _
    _ ≤ _ := by
      rw [mul_assoc (T.factorial : ℝ) ((4 * (T + 1 : ℝ)) ^ Fintype.card B)]
      exact mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg _)

end Comb
