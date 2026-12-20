import CritKLMarked

/-!
# Matching bound and optimization without a variance hypothesis

The only restrictions for the finite matching estimate are d > 0, k ≥ 4d,
64(d/k + d³/k²) ≤ 1, and balanced nonnegative marginals. For the rounded
choice of k all the numerical restrictions hold eventually.
-/

namespace Comb.CritKL
open Finset Real Filter
open scoped Topology
set_option autoImplicit false
noncomputable section

variable {k s d : ℕ} {p : Table k} {t : ℝ}

def matchingLoss (k d : ℕ) : ℝ := (1 + excess k d) / reserve k d - 1

theorem marked_log_slope (hd : 0 < d) (hk : 4*d ≤ k) (hp : Balanced p)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (he : excess k d ≤ 1) :
    (d : ℝ) * W (segment p t) (d-1) (G p) (full k) / F d (segment p t) ≤
      2 * matchingCoeff d (matchingLoss k d) * distSq p * t := by
  have hq := segment_balanced (by omega) hp ht
  have hf := F_pos hq (show 2*d < k by omega) (le_refl d)
  have h := marked_mean_bound hd hk hp ht (show d-1 ≤ d by omega) he
  have h' := F_previous hd hk hq (show d-1 < d by omega)
  rw [Nat.sub_add_cancel hd] at h'
  have h₁ := ht.1
  have h₂ := excess_nonneg k d
  have h₃ := distSq_nonneg p
  have h₄ := h.trans (mul_le_mul_of_nonneg_left h' (by positivity))
  apply (div_le_iff₀ hf).mpr
  refine (mul_le_mul_of_nonneg_left h₄ (Nat.cast_nonneg _)).trans_eq ?_
  rw [Nat.cast_sub (show 1 ≤ d from hd), Nat.cast_one, matchingCoeff, matchingLoss]
  ring

/-- Uniform logarithmic upper bound on the probability of distinct rows and
columns in d independent draws, relative to the constant overlap table. -/
theorem marked_log_bound (hd : 0 < d) (hk : 4*d ≤ k) (hp : Balanced p)
    (he : excess k d ≤ 1) :
    log (F d p / F d (uniform k)) ≤ matchingCoeff d (matchingLoss k d) * distSq p := by
  let C := matchingCoeff d (matchingLoss k d) * distSq p
  let g (t : ℝ) := log (F d (segment p t)) - C * t^2
  have hdg (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      ∃ y, HasDerivAt g y t ∧ y ≤ 0 := by
    have hq := segment_balanced (by omega) hp ht
    have hf := F_pos hq (show 2*d < k by omega) (le_refl d)
    have hl := (F_deriv p t d).log hf.ne'
    refine ⟨_, hl.sub (((hasDerivAt_id' t).pow 2).const_mul C), ?_⟩
    dsimp [C]
    linarith only [marked_log_slope hd hk hp ht he]
  have hg : AntitoneOn g (Set.Icc 0 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · intro x hx
      obtain ⟨_, h', _⟩ := hdg x hx
      exact h'.continuousAt.continuousWithinAt
    · intro x hx
      obtain ⟨_, h', _⟩ := hdg x (interior_subset hx)
      exact h'.differentiableAt.differentiableWithinAt
    · intro x hx
      obtain ⟨_, h', hy⟩ := hdg x (interior_subset hx)
      rwa [h'.deriv]
  have h₀ : (0 : ℝ) ∈ Set.Icc 0 1 := Set.left_mem_Icc.mpr zero_le_one
  have h₁ : (1 : ℝ) ∈ Set.Icc 0 1 := Set.right_mem_Icc.mpr zero_le_one
  have hkd : 2*d < k := by omega
  have hpu := uniform_balanced (show 0 < k by omega)
  rw [log_div (F_pos hp hkd (le_refl d)).ne' (F_pos hpu hkd (le_refl d)).ne']
  have H := hg h₀ h₁ zero_le_one
  have hu : segment p 0 = uniform k := by funext a; simp [segment]
  have hv : segment p 1 = p := by funext a; simp [segment]
  dsimp [g, C] at H
  rw [hu,hv] at H
  linarith only [H]

theorem matchingLoss_tends_zero {η : ℝ} (hη : 0 < η) :
    Tendsto (fun d : ℕ => matchingLoss (colours η d) d) atTop (𝓝 0) := by
  have hr : Tendsto (fun d : ℕ => reserve (colours η d) d) atTop (𝓝 1) := by
    simpa only [reserve, mul_div_assoc, mul_zero, sub_zero] using
      ((d_div_colours_tends_zero hη).const_mul 2).const_sub 1
  simpa only [matchingLoss, excess, add_zero, div_one, sub_self] using
    (((varianceError_tends_zero hη 64).const_add 1).div hr one_ne_zero).sub_const 1

theorem matching_bound_eventually {η : ℝ} (hη : 0 < η) :
    ∀ᶠ d : ℕ in atTop, ∀ p : Table (colours η d), Balanced p →
      log (F d p / F d (uniform (colours η d))) ≤
        matchingCoeff d (matchingLoss (colours η d) d) * distSq p := by
  filter_upwards [colours_large hη, eventually_gt_atTop 0,
    (varianceError_tends_zero hη 64).eventually (gt_mem_nhds zero_lt_one)]
      with d hk hd he
  exact fun _ hp => marked_log_bound hd (by omega) hp (le_of_lt he)

/-- The second-moment optimization, with no analytic or probabilistic inputs
apart from the positive fixed colour overhead. -/
theorem matching_optimizer {η : ℝ} (hη : 0 < η) :
    ∀ᶠ d : ℕ in atTop,
      IsGreatest (exponent (F d) '' {p : Table (colours η d) | Balanced p}) 0 ∧
      ∀ p : Table (colours η d), Balanced p → p ≠ uniform (colours η d) → exponent (F d) p < 0 := by
  filter_upwards [eventual_optimizer hη (matchingLoss_tends_zero hη),
    matching_bound_eventually hη, colours_large hη] with d h hb hk
  exact h (F d) (F_pos (uniform_balanced (by omega)) (show 2*d < colours η d by omega)
    (le_refl d)) hb

#print axioms marked_log_bound
#print axioms matching_optimizer
end
end Comb.CritKL
