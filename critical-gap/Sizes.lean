import LogBound

namespace Comb

/-- The numerical bounds used when the number of classes is small. -/
theorem core_sizes (n a j m : ℕ) (hn : 0 < n) (ha : 2 * n ≤ 3 * a)
    (haj : a ≤ 2 * m * j) (hj : 128 * j < Nat.log 2 n) :
    n ^ 3 ≤ m ^ 4 ∧ j ^ 2 ≤ n ∧ 0 < m ∧ 12 * j ≤ Nat.log 2 n / 10 := by
  have hnm : n ≤ m * (3 * j) := by
    rw [Nat.mul_assoc] at haj
    rw [Nat.mul_left_comm]
    omega
  have hprod := hn.trans_le hnm
  have hj' : 0 < 3 * j := Nat.pos_of_mul_pos_left hprod
  -- Raising 3j ≤ 2^(3j) to the fourth power costs just 12j in the exponent.
  have h4 : (3 * j) ^ 4 ≤ n := by
    calc
      (3 * j) ^ 4 ≤ (2 ^ (3 * j)) ^ 4 := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
      _ = 2 ^ (3 * j * 4) := (Nat.pow_mul _ _ _).symm
      _ ≤ n := Nat.pow_le_of_le_log hn.ne' (by omega)
  refine ⟨?_, ?_, Nat.pos_of_mul_pos_right hprod, by omega⟩
  · refine Nat.le_of_mul_le_mul_right (c := n) ?_ hn
    calc
      n ^ 3 * n = n ^ 4 := (Nat.pow_succ n 3).symm
      _ ≤ (m * (3 * j)) ^ 4 := Nat.pow_le_pow_left hnm _
      _ = m ^ 4 * (3 * j) ^ 4 := Nat.mul_pow _ _ _
      _ ≤ m ^ 4 * n := Nat.mul_le_mul_left _ h4
  · calc
      j ^ 2 ≤ (3 * j) ^ 2 := Nat.pow_le_pow_left (by omega) _
      _ ≤ (3 * j) ^ 4 := Nat.pow_le_pow_right hj' (by decide)
      _ ≤ n := h4

/-- Sharp uniform constant for the given hypothesis, attained at `s=0`, `n=2^128`. -/
theorem log_gain128_sharp (n s : ℕ) (h : Nat.log 2 n ≤ 128 * s.choose (s / 2)) :
    2 * Nat.log 2 (Nat.log 2 n) + Nat.log 2 (Nat.log 2 (Nat.log 2 n)) ≤ 2 * s + 16 := by
  generalize Nat.log 2 n = x at *
  by_cases hx : x = 0
  · simp [hx]
  let y := Nat.log 2 x
  change 2 * y + Nat.log 2 y ≤ 2 * s + 16
  have hb : 2 ^ (2 * y) * (s + 1) ≤ 2 ^ (2 * s + 14) := by
    calc
      2 ^ (2 * y) * (s + 1) = (2 ^ y) ^ 2 * (s + 1) := by
        rw [Nat.mul_comm 2 y, Nat.pow_mul]
      _ ≤ (128 * s.choose (s / 2)) ^ 2 * (s + 1) :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left ((Nat.pow_log_le_self 2 hx).trans h) _)
      _ = 2 ^ 14 * (s.choose (s / 2) ^ 2 * (s + 1)) := by
        rw [Nat.mul_pow, Nat.mul_assoc, show 128 ^ 2 = 2 ^ 14 by decide]
      _ ≤ 2 ^ 14 * 2 ^ (2 * s) := Nat.mul_le_mul_left _ (middle_choose_sq_bound s)
      _ = 2 ^ (2 * s + 14) := by rw [Nat.pow_add, Nat.mul_comm]
  have hy : 2 * y ≤ 2 * s + 14 :=
    (Nat.pow_le_pow_iff_right Nat.one_lt_two).mp
      ((Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans hb)
  have hz : 2 ^ Nat.log 2 y < (s + 1) * 2 ^ 3 := by
    by_cases hy0 : y = 0
    · rw [hy0, Nat.log_zero_right, Nat.pow_zero]
      omega
    exact (Nat.pow_log_le_self 2 hy0).trans_lt (by omega)
  have hlt : 2 * y + Nat.log 2 y < 2 * s + 14 + 3 := by
    apply (Nat.pow_lt_pow_iff_right Nat.one_lt_two).mp
    calc
      2 ^ (2 * y + Nat.log 2 y) = 2 ^ (2 * y) * 2 ^ Nat.log 2 y := Nat.pow_add _ _ _
      _ < 2 ^ (2 * y) * ((s + 1) * 2 ^ 3) :=
        Nat.mul_lt_mul_of_pos_left hz (Nat.pow_pos Nat.zero_lt_two)
      _ = 2 ^ (2 * y) * (s + 1) * 2 ^ 3 := (Nat.mul_assoc _ _ _).symm
      _ ≤ 2 ^ (2 * s + 14) * 2 ^ 3 := Nat.mul_le_mul_right _ hb
      _ = 2 ^ (2 * s + 14 + 3) := (Nat.pow_add _ _ _).symm
  omega

/-- No smaller uniform constant follows from the numerical premise alone. -/
theorem log_gain128_optimal (C : ℕ)
    (H : ∀ n s : ℕ, Nat.log 2 n ≤ 128 * s.choose (s / 2) →
      2 * Nat.log 2 (Nat.log 2 n) + Nat.log 2 (Nat.log 2 (Nat.log 2 n)) ≤ 2 * s + C) :
    16 ≤ C := by
  have h := H (2 ^ 128) 0 (by rw [Nat.log_pow Nat.one_lt_two]; simp)
  have h7 : Nat.log 2 128 = 7 := Nat.log_pow Nat.one_lt_two 7
  have h2 : Nat.log 2 7 = 2 := Nat.log_eq_of_pow_le_of_lt_pow (by decide) (by decide)
  simp only [Nat.log_pow Nat.one_lt_two, h7, h2] at h
  omega

#print axioms core_sizes
#print axioms log_gain128_sharp
#print axioms log_gain128_optimal
end Comb
