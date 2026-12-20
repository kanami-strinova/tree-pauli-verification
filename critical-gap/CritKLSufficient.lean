import CritKLFirst

/-!
# Subexponential success probability for one shore

No independence assumption between the two colourings enters the second
moment. Exactly balanced first-moment witnesses require the indicated
divisibility, and the second-moment upper bound allows rounding.
-/
namespace Comb.CritKL
open Finset Filter Real
open scoped Classical Topology
set_option autoImplicit false
noncomputable section

variable {N k d : ℕ}

theorem Z_nonneg (k : ℕ) (σ : Perm N d) : 0 ≤ Z k σ :=
  Nat.cast_nonneg _

theorem Z_cauchy (N k d : ℕ) :
    (∑ σ : Perm N d, Z k σ)^2 ≤
      (#{σ : Perm N d | ∃ x : Coloring N k, Proper x σ} : ℝ) *
      ∑ σ : Perm N d, Z k σ ^ 2 := by
  let S := (univ : Finset (Perm N d)).filter fun σ => ∃ x : Coloring N k, Proper x σ
  have h : ∑ σ : Perm N d, Z k σ = ∑ σ ∈ S, Z k σ := by
    refine (sum_subset (subset_univ _) ?_).symm
    intro σ _ hσ
    have hh : (univ.filter fun x : Coloring N k => EvenCounts x ∧ Proper x σ) = ∅ :=
      filter_eq_empty_iff.mpr fun x _ hx => hσ (mem_filter.mpr ⟨mem_univ _,x,hx.2⟩)
    rw [Z,hh,card_empty,Nat.cast_zero]
  rw [h]
  have hs := sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) (Z k)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at hs
  exact hs.trans (mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)) (by positivity))

private theorem combine_moments {M S A B u v x y : ℝ}
    (hM : 0 < M) (hS : 0 ≤ S)
    (hf : M * exp x ≤ u * A) (hs : B ≤ M * v * exp (2*x+y))
    (hc : A^2 ≤ S * B) (hp : u^2 * v ≤ exp y) :
    M ≤ exp (2*y) * S := by
  apply le_of_mul_le_mul_right _ (show 0 < M * exp (2*x) by positivity)
  calc
    _ = (M * exp x)^2 := by rw [two_mul,exp_add]; ring
    _ ≤ (u * A)^2 := pow_le_pow_left₀ (by positivity) hf _
    _ ≤ u^2 * (S * (M * v * exp (2*x+y))) := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (hc.trans (mul_le_mul_of_nonneg_left hs hS)) (sq_nonneg _)
    _ = (u^2 * v) * (S * M * exp (2*x+y)) := by ring
    _ ≤ exp y * (S * M * exp (2*x+y)) :=
      mul_le_mul_of_nonneg_right hp (by positivity)
    _ = _ := by rw [exp_add,two_mul y,exp_add]; ring

private theorem poly_absorb {ε : ℝ} (hε : 0 < ε) (m d : ℕ) :
    ∀ᶠ N : ℕ in atTop, (4 * ((N : ℝ) * d + 1))^m ≤ exp ((N:ℝ)*ε) := by
  let c := 4 * ((d : ℝ) + 1)
  have hc : 0 < c := by unfold c; positivity
  have h₁ : Tendsto (fun N : ℕ => log N / (N:ℝ)) atTop (𝓝 0) := by
    simpa only [pow_one] using log_power_vanishes 1
  have h₂ := (tendsto_const_nhds (x := log c)).div_atTop
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have h := (h₂.add h₁).const_mul (m:ℝ)
  rw [add_zero,mul_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds hε), eventually_ge_atTop 1] with N hh hn
  have hn' : 1 ≤ (N:ℝ) := by exact_mod_cast hn
  have hp := zero_lt_one.trans_le hn'
  have hl : 4 * ((N : ℝ)*d + 1) ≤ c * N := by unfold c; linarith
  refine (pow_le_pow_left₀ (by positivity) hl m).trans ?_
  rw [← log_le_iff_le_exp (by positivity), log_pow, log_mul hc.ne' hp.ne', mul_comm (N:ℝ) ε]
  rw [← add_div, ← mul_div_assoc, div_lt_iff₀ hp] at hh
  exact hh.le

theorem penalties_small {ε : ℝ} (hε : 0 < ε) (k : ℕ) (hd : 0 < d) :
    ∀ᶠ N : ℕ in atTop, firstPenalty N k d ^ 2 * penalty N d k ≤ exp (N * ε) := by
  filter_upwards [poly_absorb hε ((k + k.descFactorial d)*2 + (k*k + k*k)) d] with N h
  rw [pow_add,pow_add _ (k*k),pow_mul,pow_add] at h
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hh : (N:ℝ) ≤ N * (d:ℝ) := le_mul_of_one_le_right (Nat.cast_nonneg _) hd'
  have h₁ : 4 * ((N:ℝ)+1) ≤ 4 * ((N:ℝ) * d + 1) := by linarith
  have h₂ : (N:ℝ)+1 ≤ 4 * ((N:ℝ) * d + 1) := by linarith [Nat.cast_nonneg (α := ℝ) N]
  refine le_trans ?_ h
  unfold firstPenalty penalty overhead wordCost
  exact mul_le_mul (pow_le_pow_left₀ (by positivity)
    (mul_le_mul (pow_le_pow_left₀ (by positivity) h₁ _) (pow_le_pow_left₀
      (by positivity) h₁ _) (by positivity) (by positivity)) _)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h₂ _) (by positivity))
    (by positivity) (by positivity)

theorem success_finite (hn : 0 < N) (hk : 0 < k) (hd : d ≤ k)
    (hN : k * k.descFactorial d ∣ N) {ε : ℝ}
    (hs : ∑ σ : Perm N d, Z k σ ^ 2 ≤
      (Fintype.card (Perm N d) : ℝ) * penalty N d k * exp (N * (2 * firstRate k d + ε/2)))
    (hp : firstPenalty N k d ^ 2 * penalty N d k ≤ exp (N * (ε/2))) :
    (Fintype.card (Perm N d) : ℝ) ≤ exp (N * ε) *
      (#{σ : Perm N d | ∃ x : Coloring N k, Proper x σ} : ℝ) := by
  rw [show (N:ℝ) * (2 * firstRate k d + ε/2) = 2 * (N * firstRate k d) + N * (ε/2)
    by ring] at hs
  rw [show (N:ℝ) * ε = 2 * (N * (ε/2)) by ring]
  exact combine_moments (by positivity) (by positivity)
    (first_moment_finite hn hk hd hN) hs (Z_cauchy N k d) hp

/-- A uniform permutation of the slots yields a proper colouring on one
shore with probability at least exp(-εN) along multiples of one fixed L.
The degree and both alphabet sizes are fixed before this limit in N. -/
theorem configuration_success {η : ℝ} (hη : 0 < η) :
    ∀ᶠ d : ℕ in atTop, ∃ L : ℕ, 0 < L ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      L ∣ N → (Fintype.card (Perm N d) : ℝ) ≤ Real.exp (N * ε) *
        (#{σ : Perm N d | ∃ x : Coloring N (colours η d), Proper x σ} : ℝ) := by
  filter_upwards [second_moment_with_penalty hη, colours_large hη, eventually_gt_atTop 0]
    with d h hk hd
  have hk' : 0 < colours η d := by omega
  have hd' : d ≤ colours η d := by omega
  refine ⟨_,Nat.mul_pos hk' (tuple_pos hd'),?_⟩
  intro ε hε
  filter_upwards [h (ε/2) (by positivity), penalties_small (half_pos hε) (colours η d) hd,
    eventually_gt_atTop 0] with N hs hp hn
  exact fun hN => success_finite hn hk' hd' hN hs hp

#print axioms configuration_success
end
end Comb.CritKL
