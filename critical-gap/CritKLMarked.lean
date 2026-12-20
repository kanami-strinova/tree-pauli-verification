import CritKLOcc

/-!
# The first moment of unused mass without a variance estimate

The marked-pair expansion separates one-position terms from distinct-position
terms. For the second group, the uniform part is proportional to the old
mean and the error involves only individual line squares. Their weighted
expectations are controlled by the probability that a single line was used.
-/

namespace Comb.CritKL
open Finset Real Filter
open scoped Topology
set_option autoImplicit false
noncomputable section

variable {k s d : ℕ} {p q : Table k} {t : ℝ}

def excess (k d : ℕ) := varianceError 64 k d

theorem excess_nonneg (k d : ℕ) : 0 ≤ excess k d := by
  unfold excess varianceError
  positivity

private theorem cost_bound (hd : 0 < d) (hk : 4*d ≤ k) :
    (1 + 2 * ((d:ℝ) / k)) * (1 / reserve k d) +
      (d:ℝ) * crossCost k d * 4 ≤ 1 + excess k d := by
  have hp : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hx : (d:ℝ) / k ≤ 1 := by
    rw [div_le_iff₀ hp, one_mul]
    exact_mod_cast (show d ≤ k by omega)
  have h₁ := mul_le_mul_of_nonneg_left (inv_reserve hd hk).2.2
    (show 0 ≤ 1 + 2 * ((d:ℝ) / k) by positivity)
  have h₂ := mul_le_mul_of_nonneg_left hx (show 0 ≤ (d:ℝ) / k by positivity)
  have h₃ : 0 ≤ (d:ℝ)^3 / (k:ℝ)^2 := by positivity
  have h₄ : 0 ≤ (d:ℝ) / k := by positivity
  unfold crossCost excess varianceError
  simp only [div_eq_mul_inv, ← inv_pow] at h₁ h₂ h₃ h₄ ⊢
  linarith only [h₁,h₂,h₃,h₄]

private theorem cross_previous (hd : 0 < d) (hk : 4*d ≤ k)
    (hp : Balanced p) (ht : t ∈ Set.Icc (0 : ℝ) 1) (hs : s < d)
    (hm : SmallMean p t d (s-1)) :
    (s : ℝ) * W (segment p t) (s-1) (cross p (segment p t)) (full k) ≤
      (d:ℝ) * crossCost k d * 4 * (t * distSq p) * F (s+1) (segment p t) := by
  have hq := segment_balanced (by omega) hp ht
  have hkd : 2*d < k := by omega
  have hf := F_pos hq hkd (show s+1 ≤ d from hs)
  have hb := distSq_nonneg p
  have ht' := ht.1
  have hc : 0 ≤ crossCost k d := by unfold crossCost; positivity
  cases s with
  | zero => rw [Nat.cast_zero, zero_mul]; positivity
  | succ s =>
    have h₂ {a : ℕ} (ha : a < d) : F a (segment p t) ≤ 2 * F (a+1) (segment p t) :=
      (F_previous hd hk hq ha).trans
        (mul_le_mul_of_nonneg_right (inv_reserve hd hk).2.1 (F_pos hq hkd (show a+1 ≤ d from ha)).le)
    have hF : F s (segment p t) ≤ 4 * F (s+1+1) (segment p t) := by
      linarith only [h₂ (show s < d by omega), h₂ hs]
    rw [Nat.add_sub_cancel] at hm ⊢
    calc
      _ ≤ (↑(s+1:ℕ):ℝ) * (crossCost k d * (t * distSq p) * (4 * F (s+1+1) (segment p t))) :=
        mul_le_mul_of_nonneg_left ((W_cross hd hk hp (by omega) ht hm).trans
          (mul_le_mul_of_nonneg_left hF (by positivity))) (Nat.cast_nonneg _)
      _ ≤ (d:ℝ) * (crossCost k d * (t * distSq p) * (4 * F (s+1+1) (segment p t))) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hs.le) (by positivity)
      _ = _ := by ring

theorem marked_mean_step (hd : 0 < d) (hk : 4*d ≤ k)
    (hp : Balanced p) (ht : t ∈ Set.Icc (0 : ℝ) 1) (hs : s < d)
    (h₁ : SmallMean p t d s) (h₂ : SmallMean p t d (s-1)) :
    W (segment p t) (s+1) (G p) (full k) ≤
      (↑(s+1:ℕ):ℝ) * (1 + excess k d) * (t * distSq p) * F (s+1) (segment p t) := by
  have hq := segment_balanced (by omega) hp ht
  have hf := F_pos hq (show 2*d < k by omega) (show s+1 ≤ d from hs)
  have hb := distSq_nonneg p
  have ht' := ht.1
  have hl := (W_diagonal hd hk hp hs.le ht h₁).trans
    (mul_le_mul_of_nonneg_left (F_previous hd hk hq hs) (by positivity))
  have hr := cross_previous hd hk hp ht hs h₂
  have h := mul_le_mul_of_nonneg_right (cost_bound hd hk)
    (show 0 ≤ (t * distSq p) * F (s+1) (segment p t) by positivity)
  rw [W_G_split hp (by omega), Nat.cast_succ, mul_assoc, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith only [h,hl,hr]

theorem marked_mean_bound (hd : 0 < d) (hk : 4*d ≤ k)
    (hp : Balanced p) (ht : t ∈ Set.Icc (0 : ℝ) 1) (hs : s ≤ d) (he : excess k d ≤ 1) :
    W (segment p t) s (G p) (full k) ≤
      s * (1 + excess k d) * (t * distSq p) * F s (segment p t) := by
  induction s using Nat.strong_induction_on with
  | h s ih =>
    cases s with
    | zero =>
      have h := mean_zero (by omega) hp t
      change W (segment p t) 0 (G p) (full k) / 1 = 0 at h
      rw [div_one] at h
      rw [h, Nat.cast_zero]
      simp
    | succ s =>
      have hq := segment_balanced (by omega) hp ht
      have hb := distSq_nonneg p
      have ht' := ht.1
      have h (a : ℕ) (ha : a < s+1) : SmallMean p t d a := by
        have had := ha.le.trans hs
        have hf := F_pos hq (show 2*d < k by omega) had
        have he' : (a:ℝ) * (1 + excess k d) ≤ 2 * (d:ℝ) := by
          rw [mul_comm 2]
          calc
            _ ≤ (a:ℝ) * 2 := mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg a)
            _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast had) (by norm_num)
        exact (ih a ha had).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right he' (by positivity)) hf.le)
      exact marked_mean_step hd hk hp ht hs (h s (by omega)) (h (s-1) (by omega))

#print axioms marked_mean_step
#print axioms marked_mean_bound

end
end Comb.CritKL
