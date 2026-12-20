import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Forest first moment at the sharp density scale

For the smaller shore of a bipartite forest, write `y` for the fraction
retained. At most `2*y*N` opposite vertices can be hit twice or more.
Testing only vertices hit *exactly* twice is sufficient. A single fixed
exponential tilt works uniformly for all `y` between the threshold and
`16/d`. The explicit slack avoids a compactness argument.
-/

namespace Comb.Critical

open Filter Real
noncomputable section
set_option autoImplicit false

/-- Probability of exactly two hits in a block of d independent slots. -/
def twoHit (d : ℕ) (y : ℝ) : ℝ :=
  (d.choose 2 : ℝ) * y ^ 2 * (1-y) ^ (d-2)

/-- Upper bound on the exponent per opposite vertex, after choosing the
smaller shore and testing the number of blocks hit exactly twice. -/
def forestExponent (d : ℕ) (L y : ℝ) : ℝ :=
  y * (1 - log y) + 2 * L * y - (1 - exp (-L)) * twoHit d y

private theorem choose_lower {d : ℕ} {δ : ℝ}
    (hd : 1 ≤ d) (hδd : 1 ≤ δ * d) :
    (1-δ) * (d : ℝ)^2 / 2 ≤ d.choose 2 := by
  have h := Nat.descFactorial_eq_factorial_mul_choose d 2
  rw [Nat.factorial_two, Nat.descFactorial_succ d 1, Nat.descFactorial_one] at h
  have h' : ((d-1 : ℕ) : ℝ) * d = 2 * (d.choose 2 : ℝ) := by exact_mod_cast h
  rw [Nat.cast_sub hd, Nat.cast_one] at h'
  linarith only [h', mul_le_mul_of_nonneg_right hδd (Nat.cast_nonneg (α := ℝ) d)]

private theorem power_near {d : ℕ} {y δ : ℝ}
    (hy : 0 ≤ y) (hy' : y ≤ 1) (h : d*y ≤ δ) :
    1-δ ≤ (1-y) ^ (d-2) := by
  calc
    _ ≤ 1 + (d : ℝ) * (-y) := by linarith
    _ ≤ (1 + -y)^d := one_add_mul_le_pow (by linarith) _
    _ ≤ _ := pow_le_pow_of_le_one (by linarith) (by linarith) (Nat.sub_le _ _)

/-- Uniform lower bound on the no-hit factor for dy at most 16. -/
theorem forest_power_lower {d : ℕ} {y : ℝ}
    (hy : 0 ≤ y) (hy' : y ≤ 1/2) (h : d*y ≤ 16) :
    exp (-32) ≤ (1-y) ^ (d-2) := by
  have hb : exp (-(2*y)) ≤ 1-y := by
    rw [exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
    calc
      _ ≤ (1-y) * (2*y+1) := by nlinarith
      _ ≤ _ := mul_le_mul_of_nonneg_left (add_one_le_exp _) (by linarith)
  calc
    _ ≤ exp (d * (-(2*y))) := exp_le_exp.mpr (by linarith)
    _ = exp (-(2*y)) ^ d := exp_nat_mul _ _
    _ ≤ (1-y) ^ d := pow_le_pow_left₀ (exp_nonneg _) hb _
    _ ≤ _ := pow_le_pow_of_le_one (by linarith) (by linarith) (Nat.sub_le _ _)

/-- Entropy at the lower cutoff is bounded using y ≥ d⁻². -/
private theorem log_density {d : ℕ} {y : ℝ} (hd : 0 < (d : ℝ))
    (h : 1 / (d : ℝ)^2 ≤ y) : -log y ≤ 2 * log d := by
  have hl := log_le_log (by positivity) h
  rw [one_div, log_inv, log_pow, Nat.cast_ofNat] at hl
  linarith

private theorem log_linear (c C : ℝ) (hc : 0 < c) :
    ∀ᶠ d : ℕ in atTop, C + 2 * log d ≤ c * d := by
  have hcast : Tendsto (fun d : ℕ => (d : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hc' : 0 < c / 4 := by positivity
  filter_upwards [hcast.eventually_gt_atTop 0,
    (hcast.const_mul_atTop hc').eventually_ge_atTop (C - 2 * log (c/4))] with d hd hs
  have h := log_le_sub_one_of_pos (mul_pos hc' hd)
  rw [log_mul hc'.ne' hd.ne'] at h
  linarith only [h, hs, mul_pos hc' hd]

/-- Convert the lower bound on the collision intensity into a uniform
negative exponent with a full extra unit per retained vertex. -/
private theorem exponent_of_intensity {d : ℕ} {δ L y : ℝ}
    (hd : 1 ≤ d) (hδd : 1 ≤ δ * d) (hδ : δ < 1)
    (hL : exp (-L) = δ) (hy : 1/(d : ℝ)^2 ≤ y) (hy' : y ≤ 1)
    (h : 2 + 2*L + 2*log d ≤ (1-δ)^2 / 2 * ((d : ℝ)^2 * y * (1-y)^(d-2))) :
    forestExponent d L y ≤ -y := by
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have hy0 : 0 < y := lt_of_lt_of_le (by positivity) hy
  have hb := choose_lower hd hδd
  have hpow : 0 ≤ (1-y)^(d-2) := pow_nonneg (sub_nonneg.mpr hy') _
  have hc : y * (2 + 2*L + 2*log d) ≤ (1 - exp (-L)) * twoHit d y := by
    rw [hL, twoHit]
    calc
      _ ≤ _ := mul_le_mul_of_nonneg_left h hy0.le
      _ = (1-δ) * ((1-δ) * (d : ℝ)^2 / 2 * y^2 * (1-y)^(d-2)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb (sq_nonneg y)) hpow)
        (sub_nonneg.mpr hδ.le)
  unfold forestExponent
  linarith only [hc, mul_le_mul_of_nonneg_left (log_density hd' hy) hy0.le]

/-- For any fixed ε, one positive tilt suffices for *all* small-shore
fractions, with a uniform negative margin for each large enough d. -/
theorem forest_exponent_uniform (ε : ℝ) (hε : 0 < ε) :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ d : ℕ in atTop, ∀ y : ℝ,
      (4+ε) * log d / (d : ℝ)^2 ≤ y → d*y ≤ 16 →
      1/(d : ℝ)^2 ≤ y ∧ y ≤ 1/2 ∧ forestExponent d L y ≤ -y := by
  let δ := ε / (4 * (4+ε))
  have hδp : 0 < δ := by unfold δ; positivity
  have hδe : δ * (4 * (4+ε)) = ε := div_mul_cancel₀ _ (by positivity)
  have hδ : δ < 1 := by unfold δ; rw [div_lt_iff₀ (by positivity)]; linarith
  let L := -log δ
  have hL : exp (-L) = δ := by rw [show -L = log δ by simp [L], exp_log hδp]
  have hcoef : 2 + ε / 8 ≤ (1-δ)^2 / 2 * ((4+ε) * (1-δ)) := by
    have h := one_add_mul_le_pow (a := -δ) (by linarith) 3
    norm_num at h
    linarith only [hδe, mul_le_mul_of_nonneg_left h (show (0 : ℝ) ≤ 4+ε by linarith)]
  have hcast : Tendsto (fun d : ℕ => (d : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlog := tendsto_log_atTop.comp hcast
  have hmid : 0 < (1-δ)^2 / 2 * (δ * exp (-32)) := by
    have : 0 < 1 - δ := by linarith
    positivity
  refine ⟨L, neg_pos.mpr (log_neg hδp hδ), ?_⟩
  filter_upwards [hcast.eventually_ge_atTop 32,
    (hcast.const_mul_atTop hδp).eventually_ge_atTop 1,
    hlog.eventually_ge_atTop 1,
    (hlog.const_mul_atTop (show 0 < ε / 8 by positivity)).eventually_ge_atTop (2+2*L),
    log_linear _ (2+2*L) hmid] with d hd hδd hld hslack hml
  change 1 ≤ log (d : ℝ) at hld
  change 2+2*L ≤ ε / 8 * log (d : ℝ) at hslack
  have hd' : 0 < (d : ℝ) := by linarith
  have hd1 : 1 ≤ d := by exact_mod_cast (show (1 : ℝ) ≤ d by linarith)
  intro y hy hdy
  have hy1 : 1/(d : ℝ)^2 ≤ y := by
    refine le_trans (div_le_div_of_nonneg_right ?_ (sq_nonneg _)) hy
    nlinarith
  have hy0 : 0 < y := lt_of_lt_of_le (by positivity) hy1
  have hy2 : y ≤ 1/2 := by nlinarith
  refine ⟨hy1, hy2, exponent_of_intensity hd1 hδd hδ hL hy1 (by linarith) ?_⟩
  have hc := sq_nonneg (1-δ)
  rcases le_total ((d : ℝ) * y) δ with hnear | hfar
  · have hp := power_near hy0.le (by linarith) hnear
    have hb := (div_le_iff₀' (by positivity : 0 < (d : ℝ)^2)).mp hy
    calc
      _ ≤ (2 + ε / 8) * log d := by linarith only [hslack]
      _ ≤ _ := mul_le_mul_of_nonneg_right hcoef (by linarith only [hld])
      _ = (1-δ)^2 / 2 * (((4+ε)*log d) * (1-δ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (mul_le_mul hb hp (by linarith) (by positivity)) (by positivity)
  · have hp := forest_power_lower hy0.le hy2 hdy
    have hb : (d : ℝ) * δ ≤ (d : ℝ)^2 * y := by
      linarith only [mul_le_mul_of_nonneg_left hfar hd'.le]
    calc
      _ ≤ _ := hml
      _ = (1-δ)^2 / 2 * ((d * δ) * exp (-32)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (mul_le_mul hb hp (exp_nonneg _) (by positivity)) (by positivity)

/-- The cutoff 4 is for a fraction of *one* shore. The fraction of
the whole graph then has leading correction 2 log d / d². -/
theorem forest_exponent_negative (ε : ℝ) (hε : 0 < ε) :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ d : ℕ in atTop, ∀ y : ℝ,
      (4+ε) * log d / (d : ℝ)^2 ≤ y → d*y ≤ 16 →
      y*(1-log y) + 2*L*y - (1 - exp (-L))*twoHit d y < 0 := by
  obtain ⟨L, hL, h⟩ := forest_exponent_uniform ε hε
  refine ⟨L, hL, ?_⟩
  filter_upwards [h, eventually_gt_atTop (0 : ℕ)] with d hd hd'
  intro y hy hdy
  obtain ⟨hy', _, he⟩ := hd y hy hdy
  exact lt_of_le_of_lt he (neg_neg_of_pos (lt_of_lt_of_le (by positivity) hy'))

/-- Exponent per vertex for the other regime. Here the tests are on
individual slots and the two sets of vertices cost at most 4^N choices. -/
def denseExponent (t : ℝ) : ℝ := log 4 + 2 - (1 - exp (-1)) * t / 2

theorem forest_dense_uniform (t : ℝ) (ht : 16 ≤ t) :
    denseExponent t ≤ denseExponent 16 ∧ denseExponent 16 < 0 := by
  have h : exp (-1) ≤ 1 / 2 := by
    rw [exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
    linarith only [add_one_le_exp 1]
  have hlog : log 4 < 2 := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num, log_mul (by norm_num) (by norm_num)]
    linarith only [log_lt_sub_one_of_pos (x := 2) (by norm_num) (by norm_num)]
  unfold denseExponent
  constructor
  · linarith only [mul_le_mul_of_nonneg_left ht (show 0 ≤ 1 - exp (-1) by linarith)]
  · linarith

theorem forest_dense_lt_one (N : ℕ) (hN : 0 < N) (t : ℝ) (ht : 16 ≤ t) :
    (4 : ℝ)^N * exp (2*N - (1 - exp (-1))*t*N/2) < 1 := by
  obtain ⟨hb, hn⟩ := forest_dense_uniform t ht
  calc
    _ = exp (N * denseExponent t) := by
      rw [show (N : ℝ) * denseExponent t =
          N * log 4 + (2*N - (1 - exp (-1))*t*N/2) by unfold denseExponent; ring,
        exp_add, exp_nat_mul, exp_log (by norm_num : (0 : ℝ) < 4)]
    _ < 1 := exp_lt_one_iff.mpr (mul_neg_of_pos_of_neg (by positivity) (hb.trans_lt hn))

#print axioms forest_exponent_uniform
#print axioms forest_exponent_negative
#print axioms forest_dense_uniform
#print axioms forest_dense_lt_one

end
end Comb.Critical
