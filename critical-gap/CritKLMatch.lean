import CritKLScale

/-!
# Matching recursion and the overlap optimizer

The recursion is the first-derivative argument from the second calculation.
It avoids division by a cell probability and works for signed values of the means.
-/

namespace Comb.CritKL

open Real Set Filter
open scoped Topology

set_option autoImplicit false
noncomputable section

def reserve (k d : ℕ) : ℝ := 1 - 2 * (d : ℝ) / k
def area (k s : ℕ) : ℝ := (1 - (s : ℝ) / k)^2
def correction (k d : ℕ) (e : ℝ) := (1 + e) / reserve k d ^ 2 - 1

variable {k d : ℕ} {e t b : ℝ}

theorem reserve_pos (hk : 2 * d < k) : 0 < reserve k d := by
  have hp : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  unfold reserve
  rw [sub_pos, div_lt_iff₀ hp, one_mul]
  exact_mod_cast hk

theorem area_diff (hk : 4 * d ≤ k) {s : ℕ} (hs : s < d) :
    0 ≤ area k s - area k (s + 1) ∧ area k s - area k (s + 1) ≤ reserve k d := by
  have hp : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have h₁ : 0 ≤ (s : ℝ) / k := by positivity
  have h₂ : ((s + 1 : ℕ) : ℝ) / k ≤ 1 := by
    rw [div_le_iff₀ hp, one_mul]
    exact_mod_cast (show s + 1 ≤ k by omega)
  have h₃ : (s : ℝ) / k ≤ ((s + 1 : ℕ) : ℝ) / k := by
    gcongr
    exact Nat.le_succ _
  have h₄ : 2 / (k : ℝ) ≤ reserve k d := by
    rw [reserve, le_sub_iff_add_le, ← add_div, div_le_iff₀ hp, one_mul]
    exact_mod_cast (show 2 + 2 * d ≤ k by omega)
  constructor
  · unfold area
    exact sub_nonneg.mpr (pow_le_pow_left₀ (by linarith) (by linarith) 2)
  · refine le_trans ?_ h₄
    unfold area
    have he : 2 / (k : ℝ) = 2 * (((s + 1 : ℕ) : ℝ) / k - (s : ℝ) / k) := by
      rw [← sub_div, Nat.cast_add, Nat.cast_one]
      ring
    rw [he]
    nlinarith only [pow_le_pow_left₀ h₁ h₃ 2]

/-- The second-moment term on the right already incorporates the variance bound,
the discarded negative squares and the available-cell squared norm bound. -/
structure MomentBounds (k d : ℕ) (e b t : ℝ) (m ρ : ℕ → ℝ) : Prop where
  initial : m 0 = 0
  room : ∀ s, s < d → reserve k d ≤ ρ s
  ratio : ∀ s, s < d → ρ s = area k s + t * m s
  step : ∀ s, s + 1 < d →
    ρ s * m (s + 1) ≤ area k (s + 1) * m s + t * (m s ^ 2 + (1 + e) * b)

/-- Uniform upper bound on the means. In particular it needs no sign hypothesis
on m(s) when the recurrence coefficient is replaced by its upper bound. -/
theorem MomentBounds.mean_le {m ρ : ℕ → ℝ} (h : MomentBounds k d e b t m ρ)
    (hk : 4 * d ≤ k) (he : 0 ≤ e) (hb : 0 ≤ b) (ht : 0 ≤ t)
    (s : ℕ) (hs : s < d) :
    m s ≤ s * (t * ((1 + e) * b) / reserve k d) := by
  have hr := reserve_pos (show 2 * d < k by omega)
  induction s with
  | zero => simp [h.initial]
  | succ s ih =>
    have hs' : s < d := by omega
    have ho := h.room s hs'
    have hρ := hr.trans_le ho
    obtain ⟨ha, ha'⟩ := area_diff hk hs'
    let X := t * ((1 + e) * b) / reserve k d
    have hx : 0 ≤ X := by unfold X; positivity
    have h₁ := mul_le_mul_of_nonneg_left (ih hs') (sub_nonneg.mpr (ha'.trans ho))
    have h₂ := mul_nonneg ha (mul_nonneg (Nat.cast_nonneg s) hx)
    have h₃ : t * ((1 + e) * b) ≤ ρ s * X := by
      calc
        _ = reserve k d * X := (mul_div_cancel₀ _ hr.ne').symm
        _ ≤ _ := mul_le_mul_of_nonneg_right ho hx
    rw [Nat.cast_succ]
    apply le_of_mul_le_mul_left _ hρ
    have h₄ := congrArg (fun v => v * m s) (h.ratio s hs')
    change ρ s * m s = _ at h₄
    change ρ s * m (s + 1) ≤ ρ s * (((s : ℝ) + 1) * X)
    dsimp [X] at h₂ h₃ ⊢
    dsimp only at h₄
    linarith! only [h₁, h₂, h₃, h₄, h.step s hs]

theorem MomentBounds.log_slope_le {m ρ : ℕ → ℝ} (h : MomentBounds k d e b t m ρ)
    (hd : 0 < d) (hk : 4 * d ≤ k) (he : 0 ≤ e) (hb : 0 ≤ b) (ht : 0 ≤ t) :
    d * m (d - 1) / ρ (d - 1) ≤
      2 * matchingCoeff d (correction k d e) * b * t := by
  have hs : d - 1 < d := by omega
  have hr := reserve_pos (show 2 * d < k by omega)
  have ho := h.room (d - 1) hs
  calc
    _ ≤ d * ((↑(d - 1 : ℕ) : ℝ) * (t * ((1 + e) * b) / reserve k d)) / ρ (d - 1) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (h.mean_le hk he hb ht _ hs)
        (Nat.cast_nonneg _)) (hr.le.trans ho)
    _ ≤ d * ((↑(d - 1 : ℕ) : ℝ) * (t * ((1 + e) * b) / reserve k d)) / reserve k d :=
      div_le_div_of_nonneg_left (by positivity) hr ho
    _ = _ := by
      rw [Nat.cast_sub (show 1 ≤ d from hd), Nat.cast_one, matchingCoeff, correction]
      ring

/-- A fixed-t interface for the finite matching model. F(t) is the success
probability along the segment from the uniform table to a given table.
Both the variance input to the recursion and the derivative identity are
hypotheses of this interface. -/
def MatchingData (k d : ℕ) (e b : ℝ) (F : ℝ → ℝ) : Prop :=
  ∀ t ∈ Icc (0 : ℝ) 1, 0 < F t ∧
    ∃ m ρ, MomentBounds k d e b t m ρ ∧
      HasDerivAt F (F t * (d * m (d - 1) / ρ (d - 1))) t

/-- Mean value theorem applied after subtracting the quadratic primitive.
The coefficient 1/2 thus survives in the log bound. -/
theorem matching_log_bound {F : ℝ → ℝ} (h : MatchingData k d e b F)
    (hd : 0 < d) (hk : 4 * d ≤ k) (he : 0 ≤ e) (hb : 0 ≤ b) :
    log (F 1 / F 0) ≤ matchingCoeff d (correction k d e) * b := by
  let C := matchingCoeff d (correction k d e) * b
  let g (t : ℝ) := log (F t) - C * t^2
  have hdg (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      ∃ y, HasDerivAt g y t ∧ y ≤ 0 := by
    obtain ⟨hp, m, ρ, hm, hf⟩ := h t ht
    have hl := hf.log hp.ne'
    rw [mul_div_cancel_left₀ _ hp.ne'] at hl
    refine ⟨_, hl.sub (((hasDerivAt_id' t).pow 2).const_mul C), ?_⟩
    dsimp [C]
    linarith only [hm.log_slope_le hd hk he hb ht.1]
  have hg : AntitoneOn g (Icc 0 1) := by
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
  have h₀ : (0 : ℝ) ∈ Icc 0 1 := left_mem_Icc.mpr zero_le_one
  have h₁ : (1 : ℝ) ∈ Icc 0 1 := right_mem_Icc.mpr zero_le_one
  rw [log_div (h 1 h₁).1.ne' (h 0 h₀).1.ne']
  have H := hg h₀ h₁ zero_le_one
  dsimp [g, C] at H
  linarith only [H]

def segment (p : Table k) (t : ℝ) : Table k :=
  fun a => uniform k a + t * (p a - uniform k a)

theorem matching_table_bound {p : Table k} {F : Table k → ℝ}
    (h : MatchingData k d e (distSq p) (F ∘ segment p))
    (hd : 0 < d) (hk : 4 * d ≤ k) (he : 0 ≤ e) :
    log (F p / F (uniform k)) ≤ matchingCoeff d (correction k d e) * distSq p := by
  have h₀ : segment p 0 = uniform k := by funext a; simp [segment]
  have h₁ : segment p 1 = p := by funext a; simp [segment]
  simpa only [Function.comp_apply, h₀, h₁] using
    matching_log_bound h hd hk he (distSq_nonneg p)

theorem d_div_colours_tends_zero {η : ℝ} (hη : 0 < η) :
    Tendsto (fun d : ℕ => (d : ℝ) / colours η d) atTop (𝓝 0) := by
  have h := (log_power_vanishes 1).div (colours_scaled hη) (by positivity)
  rw [zero_div] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 1, colours_large hη] with d hd hk
  have hd' : 1 < (d : ℝ) := by exact_mod_cast hd
  have hn := zero_lt_one.trans hd'
  have hl := log_pos hd'
  have hk' : 0 < (colours η d : ℝ) := by exact_mod_cast (show 0 < colours η d by omega)
  field_simp
  ring

/-- A typical variance envelope from the one-site update estimate. -/
def varianceError (C : ℝ) (k d : ℕ) : ℝ :=
  C * ((d : ℝ) / k + (d : ℝ)^3 / (k : ℝ)^2)

theorem varianceError_tends_zero {η : ℝ} (hη : 0 < η) (C : ℝ) :
    Tendsto (fun d : ℕ => varianceError C (colours η d) d) atTop (𝓝 0) := by
  have hv : Tendsto (fun d : ℕ => (d : ℝ)^3 / (colours η d : ℝ)^2) atTop (𝓝 0) := by
    have h := (log_power_vanishes 2).div ((colours_scaled hη).pow 2) (by positivity)
    rw [zero_div] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 1, colours_large hη] with d hd hk
    have hd' : 1 < (d : ℝ) := by exact_mod_cast hd
    have hn := zero_lt_one.trans hd'
    have hl := log_pos hd'
    have hk' : 0 < (colours η d : ℝ) := by exact_mod_cast (show 0 < colours η d by omega)
    field_simp
    ring
  simpa only [varianceError, add_zero, mul_zero] using
    ((d_div_colours_tends_zero hη).add hv).const_mul C

theorem correction_tends_zero {η : ℝ} (hη : 0 < η) {ε : ℕ → ℝ}
    (hε : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun d : ℕ => correction (colours η d) d (ε d)) atTop (𝓝 0) := by
  have hr : Tendsto (fun d : ℕ => reserve (colours η d) d) atTop (𝓝 1) := by
    simpa only [reserve, mul_div_assoc, mul_zero, sub_zero] using
      ((d_div_colours_tends_zero hη).const_mul 2).const_sub 1
  simpa only [correction, add_zero, one_pow, div_one, sub_self] using
    ((hε.const_add 1).div (hr.pow 2) (by positivity)).sub_const 1

/-- For all large d, the finite recursion, derivative and variance inputs
imply that the second-moment exponent has maximum zero and a unique optimizer.
Both the rounded number of colours and the reserve factors are included. -/
theorem eventual_matching_optimizer {η C : ℝ} (hη : 0 < η) (hC : 0 ≤ C) :
    ∀ᶠ d : ℕ in atTop, ∀ F : Table (colours η d) → ℝ,
      (∀ p, Balanced p → MatchingData (colours η d) d (varianceError C (colours η d) d)
        (distSq p) (F ∘ segment p)) →
      IsGreatest (exponent F '' {p | Balanced p}) 0 ∧
      ∀ p, Balanced p → p ≠ uniform (colours η d) → exponent F p < 0 := by
  have hε := correction_tends_zero hη (varianceError_tends_zero hη C)
  filter_upwards [eventual_optimizer hη hε, colours_large hη, eventually_gt_atTop 0]
    with d h hk hd
  intro F hF
  refine h F ?_ (fun p hp => matching_table_bound (hF p hp) hd (by omega) ?_)
  · have hu := (hF _ (uniform_balanced (show 0 < colours η d by omega))
      0 (left_mem_Icc.mpr zero_le_one)).1
    have h₀ : segment (uniform (colours η d)) 0 = uniform (colours η d) := by
      funext a
      simp [segment]
    simpa only [Function.comp_apply, h₀] using hu
  · unfold varianceError
    positivity

#print axioms MomentBounds.mean_le
#print axioms matching_log_bound
#print axioms matching_table_bound
#print axioms eventual_matching_optimizer

end
end Comb.CritKL
