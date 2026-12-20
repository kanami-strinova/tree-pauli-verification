import CritCompressCore
import Mathlib.Data.Nat.Log
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Positivity

/-!
The exact integer cost is negligible for each fixed degree and row cap.
For every integer multiplier the proof gives explicit sufficient thresholds
on n, and then derives the real limit.
-/

namespace Comb.Critical
open Filter
open scoped Topology
set_option autoImplicit false

/-- The number of independent samples used in the general-degree bound. -/
def coreSamples (n : ℕ) : ℕ := Nat.log 2 n / 8

/-- Uniform allowance for the rank of a large induced core. -/
def coreBudget (D n : ℕ) : ℕ := D * n / coreSamples n

/-- A finite form of the sublinear estimate. -/
theorem rowBudget_mul_le (D n a : ℕ) (h₁ : (2*a)^4 ≤ n)
    (h₂ : 2^((2*a*D)*8) ≤ n) :
    a * rowBudget n (coreBudget D n) ≤ n := by
  have hk : 2*a*D ≤ coreSamples n :=
    (Nat.le_div_iff_mul_le (by decide : 0 < 8)).mpr (Nat.le_log_of_pow_le Nat.one_lt_two h₂)
  have hlarge : 2*a * coreBudget D n ≤ n := by
    by_cases hd : D = 0
    · simp [coreBudget, hd]
    refine Nat.le_of_mul_le_mul_left ?_ (Nat.pos_of_ne_zero hd)
    rw [← Nat.mul_assoc, Nat.mul_comm D (2*a)]
    exact (Nat.mul_le_mul_right _ hk).trans (Nat.mul_div_le _ _)
  have hsmall : 2*a * (n^3).sqrt.sqrt ≤ n := by
    apply (Nat.pow_le_pow_iff_left (by decide : 4 ≠ 0)).mp
    rw [Nat.mul_pow, show 4 = 2*2 by rfl, Nat.pow_mul (n^3).sqrt.sqrt]
    calc
      _ ≤ n * n^3 := Nat.mul_le_mul h₁
        ((Nat.pow_le_pow_left (Nat.sqrt_le' _) _).trans (Nat.sqrt_le' _))
      _ = n^(2*2) := by rw [Nat.mul_comm]; rfl
  have hv : n.sqrt ≤ (n^3).sqrt.sqrt := by
    rw [Nat.le_sqrt', Nat.le_sqrt', ← Nat.pow_mul]
    calc
      _ ≤ n^2 := by rw [Nat.pow_mul]; exact Nat.pow_le_pow_left (Nat.sqrt_le' _) _
      _ ≤ n^3 := by
        by_cases hn : n = 0
        · simp [hn]
        exact Nat.pow_le_pow_right (Nat.pos_of_ne_zero hn) (by decide)
  have hb : 2*a * max (n^3).sqrt.sqrt (coreBudget D n) ≤ n := by
    rw [← Nat.mul_max_mul_left]
    exact max_le hsmall hlarge
  have hf := (Nat.mul_le_mul_left (2*a) hv).trans hsmall
  rw [Nat.mul_assoc] at hb hf
  rw [rowBudget, Nat.mul_add]
  omega

theorem rowBudget_eventually (D a : ℕ) :
    ∀ᶠ n : ℕ in atTop, a * rowBudget n (coreBudget D n) ≤ n := by
  filter_upwards [eventually_ge_atTop ((2*a)^4), eventually_ge_atTop (2^((2*a*D)*8))]
    with n h₁ h₂
  exact rowBudget_mul_le D n a h₁ h₂

/-- The normalized rank cost tends to zero without any restrictions on the
graph sequence. The rank hypothesis itself is separate. -/
theorem rowBudget_tendsto (D : ℕ) :
    Tendsto (fun n : ℕ => (rowBudget n (coreBudget D n) : ℝ) / n) atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun x hx => .of_forall (fun _ => hx.trans_le (by positivity)), ?_⟩
  intro ε hε
  obtain ⟨a, ha⟩ := exists_nat_one_div_lt hε
  filter_upwards [rowBudget_eventually D (a + 1), eventually_gt_atTop (0 : ℕ)] with n hb hn
  refine lt_of_le_of_lt ?_ ha
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, mul_comm]
  exact_mod_cast hb

/-- The row cap is fixed before taking the limit. -/
theorem compression_loss_tendsto (D S : ℕ) :
    Tendsto (fun n : ℕ =>
      ((2 ^ S * (S * rowBudget n (coreBudget D n)) : ℕ) : ℝ) / n) atTop (𝓝 0) := by
  have h := (rowBudget_tendsto D).const_mul ((2 ^ S * S : ℕ) : ℝ)
  simp only [mul_zero] at h
  simpa only [Nat.mul_assoc, ← mul_div_assoc, ← Nat.cast_mul] using h

#print axioms rowBudget_mul_le
#print axioms rowBudget_tendsto
#print axioms compression_loss_tendsto
end Comb.Critical
