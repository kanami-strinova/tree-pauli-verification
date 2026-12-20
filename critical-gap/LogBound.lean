import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Log

/-!
An integer estimate for the middle binomial coefficient used below
for iterated floor logarithms. No positivity assumptions on `n` or `s` are needed.
-/

namespace Comb

/-- The even case follows from the central binomial recurrence after squaring. -/
theorem centralBinom_sq_bound (m : ℕ) :
    m.centralBinom ^ 2 * (2 * m + 1) ≤ 2 ^ (2 * (2 * m)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have ha : (2 * m + 1) * (2 * m + 3) ≤ 4 * (m + 1) ^ 2 := by
      calc
        _ ≤ (2 * m + 1) * (2 * m + 3) + 1 := Nat.le_succ _
        _ = _ := by ring
    refine Nat.le_of_mul_le_mul_left (c := (m + 1) ^ 2) ?_ (Nat.pow_pos (Nat.succ_pos _))
    calc
      (m + 1) ^ 2 * ((m + 1).centralBinom ^ 2 * (2 * (m + 1) + 1)) =
          ((m + 1) * (m + 1).centralBinom) ^ 2 * (2 * (m + 1) + 1) := by
            rw [Nat.mul_pow, Nat.mul_assoc]
      _ = 4 * ((2 * m + 1) * (2 * m + 3)) * (m.centralBinom ^ 2 * (2 * m + 1)) := by
            rw [Nat.succ_mul_centralBinom_succ]
            ring
      _ ≤ 4 * (4 * (m + 1) ^ 2) * 2 ^ (2 * (2 * m)) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ ha) ih
      _ = (m + 1) ^ 2 * 2 ^ (2 * (2 * (m + 1))) := by
            rw [show 2 * (2 * (m + 1)) = 2 * (2 * m) + 4 by omega, Nat.pow_add]
            ring

/-- The middle binomial coefficient squared is at most `4^s / (s+1)`. -/
theorem middle_choose_sq_bound (s : ℕ) :
    s.choose (s / 2) ^ 2 * (s + 1) ≤ 2 ^ (2 * s) := by
  have hs : s = 2 * (s / 2) ∨ s = 2 * (s / 2) + 1 := by omega
  generalize s / 2 = m at *
  rcases hs with rfl | rfl
  · exact centralBinom_sq_bound m
  · -- In an odd row the two equal maxima add to the next central coefficient.
    have hc : (m + 1).centralBinom = 2 * (2 * m + 1).choose m := by
      rw [Nat.centralBinom, show 2 * (m + 1) = 2 * m + 1 + 1 by omega,
        Nat.choose_succ_succ', Nat.choose_symm_half, ← Nat.two_mul]
    refine Nat.le_of_mul_le_mul_left (c := 4) ?_ (by decide)
    calc
      4 * ((2 * m + 1).choose m ^ 2 * (2 * m + 1 + 1)) =
          (m + 1).centralBinom ^ 2 * (2 * m + 1 + 1) := by rw [hc]; ring
      _ ≤ (m + 1).centralBinom ^ 2 * (2 * (m + 1) + 1) :=
            Nat.mul_le_mul_left _ (by omega)
      _ ≤ 2 ^ (2 * (2 * (m + 1))) := centralBinom_sq_bound (m + 1)
      _ = 4 * 2 ^ (2 * (2 * m + 1)) := by
            rw [show 2 * (2 * (m + 1)) = 2 + 2 * (2 * m + 1) by omega, Nat.pow_add]

#print axioms middle_choose_sq_bound
end Comb
