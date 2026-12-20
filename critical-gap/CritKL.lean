import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Relative entropy of a bounded overlap table

The scalar comparison is made on either side of the removable singularity at 1.
The two pieces agree there via the comparison quadratic. Zero cells are included
throughout, using the continuous extension of x log x.
-/

namespace Comb.CritKL

open Real Set

set_option autoImplicit false

noncomputable def phi (x : ℝ) := x * log x - x + 1

@[simp] theorem phi_one : phi 1 = 0 := by simp [phi]
@[simp] theorem phi_zero : phi 0 = 1 := by simp [phi]

private theorem phi_deriv {x : ℝ} (hx : 0 < x) :
    HasDerivAt phi (log x) x := by
  simpa only [add_sub_cancel_right] using (((hasDerivAt_mul_log hx.ne').sub (hasDerivAt_id' x)).add_const 1)

/-- The quadratic with second derivative 1 is below phi on [0,1] and above on [1,∞). -/
private theorem quadratic_comparison :
    AntitoneOn (fun x : ℝ => phi x - (x - 1)^2 / 2) (Ici 0) := by
  have hd (x : ℝ) (hx : 0 < x) :
      HasDerivAt (fun y => phi y - (y - 1)^2 / 2) (log x - (x - 1)) x := by
    convert (phi_deriv hx).sub ((((hasDerivAt_id' x).sub_const 1).pow 2).div_const 2) using 1
    ring
  apply antitoneOn_of_deriv_nonpos (convex_Ici _)
  · exact (((continuous_mul_log.sub continuous_id').add continuous_const).sub
      (((continuous_id'.sub continuous_const).pow 2).div_const 2)).continuousOn
  · rw [interior_Ici]
    exact fun x hx => (hd x hx).differentiableAt.differentiableWithinAt
  · rw [interior_Ici]
    intro x hx
    rw [(hd x hx).deriv]
    exact sub_nonpos.mpr (log_le_sub_one_of_pos hx)

private theorem log_comparison {x : ℝ} (hx : 1 ≤ x) :
    2 * (x - 1) ≤ (x + 1) * log x := by
  let f (y : ℝ) := (y + 1) * log y - 2 * (y - 1)
  have hd (y : ℝ) (hy : 1 ≤ y) : HasDerivAt f (log y + y⁻¹ - 1) y := by
    have hp := zero_lt_one.trans_le hy
    convert (((hasDerivAt_id' y).add_const 1).mul (hasDerivAt_log hp.ne')).sub
      (((hasDerivAt_id' y).sub_const 1).const_mul 2) using 1
    linear_combination -mul_inv_cancel₀ hp.ne'
  have hm : MonotoneOn f (Ici 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
    · exact fun y hy => (hd y hy).continuousAt.continuousWithinAt
    · exact fun y hy => (hd y (interior_subset hy)).differentiableAt.differentiableWithinAt
    · intro y hy
      have hy' : 1 ≤ y := interior_subset hy
      rw [(hd y hy').deriv]
      linarith only [one_sub_inv_le_log_of_pos (zero_lt_one.trans_le hy')]
  simpa [f] using hm (left_mem_Ici : (1 : ℝ) ∈ Ici 1) hx hx

/-- Monotonicity above one. No value of the quotient at one is used. -/
theorem phi_ratio_antitone :
    AntitoneOn (fun x : ℝ => phi x / (x - 1)^2) (Ioi 1) := by
  have hd (x : ℝ) (hx : 1 < x) := (phi_deriv (zero_lt_one.trans hx)).div
    (((hasDerivAt_id' x).sub_const 1).pow 2) (pow_ne_zero 2 (sub_ne_zero.mpr hx.ne'))
  apply antitoneOn_of_deriv_nonpos (convex_Ioi _)
  · exact fun x hx => (hd x hx).continuousAt.continuousWithinAt
  · exact fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt
  · intro x hx
    have h : 1 < x := interior_subset hx
    rw [(hd x h).deriv]
    apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
    unfold phi
    push_cast
    nlinarith only [mul_le_mul_of_nonneg_left (log_comparison h.le) (sub_nonneg.mpr h.le)]

/-- The exact coefficient at the upper endpoint works also at 0 and 1. -/
theorem phi_lower_sharp {x k : ℝ} (hk : 1 < k) (hx : 0 ≤ x) (h : x ≤ k) :
    phi k / (k - 1)^2 * (x - 1)^2 ≤ phi x := by
  rcases le_or_gt x 1 with hx' | hx'
  · have h₁ := quadratic_comparison (show x ∈ Ici 0 from hx) (show (1 : ℝ) ∈ Ici 0 from (zero_le_one : (0 : ℝ) ≤ 1)) hx'
    have h₂ := quadratic_comparison (show (1 : ℝ) ∈ Ici 0 from (zero_le_one : (0 : ℝ) ≤ 1)) (show k ∈ Ici 0 from hx.trans h) hk.le
    have h₃ : phi k / (k - 1)^2 ≤ 1 / 2 := by
      apply (div_le_iff₀ (sq_pos_of_pos (sub_pos.mpr hk))).mpr
      simp only [phi_one] at h₂
      linarith only [h₂]
    simp only [phi_one] at h₁
    exact (mul_le_mul_of_nonneg_right h₃ (sq_nonneg _)).trans (by linarith only [h₁])
  · exact (le_div_iff₀ (sq_pos_of_pos (sub_pos.mpr hx'))).mp
      (phi_ratio_antitone hx' hk h)


theorem phi_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ phi x := by
  rcases hx.eq_or_lt with rfl | hx
  · simp
  · unfold phi
    have h := mul_le_mul_of_nonneg_left (one_sub_inv_le_log_of_pos hx) hx.le
    linarith only [h, mul_inv_cancel₀ hx.ne']

theorem phi_lower {x k : ℝ} (hk : 1 ≤ k) (hx : 0 ≤ x) (h : x ≤ k) :
    (log k - 1) / k * (x - 1)^2 ≤ phi x := by
  rcases le_or_gt (log k) 1 with he | he
  · exact (mul_nonpos_of_nonpos_of_nonneg
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr he) (zero_le_one.trans hk))
      (sq_nonneg _)).trans (phi_nonneg hx)
  have hk' : 1 < k := lt_of_not_ge fun hh => by
    rw [le_antisymm hh hk, log_one] at he
    exact (not_lt.mpr zero_le_one) he
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) (phi_lower_sharp hk' hx h)
  rw [div_le_div_iff₀ (zero_lt_one.trans hk') (sq_pos_of_pos (sub_pos.mpr hk'))]
  calc
    _ ≤ (log k - 1) * k^2 := by
      gcongr <;> linarith
    _ ≤ _ := by unfold phi; linarith only [hk]

open Finset
noncomputable section

variable {α : Type*} [Fintype α]

/-- Natural-log relative entropy. Our bounds use a strictly positive reference. -/
def kl (p q : α → ℝ) : ℝ := ∑ i, p i * log (p i / q i)

/-- Transfer a scalar inequality to finite measures of equal total mass.
The proof retains every zero cell, so the linear corrections cancel exactly. -/
theorem kl_of_ratio_bound {p q : α → ℝ} {c : ℝ}
    (hq : ∀ i, 0 < q i) (hm : ∑ i, p i = ∑ i, q i)
    (hb : ∀ i, c * (p i / q i - 1)^2 ≤ phi (p i / q i)) :
    c * (∑ i, (p i - q i)^2 / q i) ≤ kl p q := by
  calc
    _ = ∑ i, q i * (c * (p i / q i - 1)^2) := by
      rw [mul_sum]
      refine sum_congr rfl fun i _ => ?_
      field_simp [(hq i).ne']
      ring
    _ ≤ ∑ i, q i * phi (p i / q i) :=
      sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hb i) (hq i).le
    _ = ∑ i, (p i * log (p i / q i) - p i + q i) := by
      refine sum_congr rfl fun i _ => ?_
      unfold phi
      rw [mul_add, mul_sub, ← mul_assoc, mul_div_cancel₀ _ (hq i).ne', mul_one]
    _ = _ := by rw [sum_add_distrib, sum_sub_distrib, hm, sub_add_cancel, kl]

theorem kl_lower_sharp {p q : α → ℝ} {k : ℝ} (hk : 1 < k)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 < q i) (hm : ∑ i, p i = ∑ i, q i)
    (h : ∀ i, p i ≤ k * q i) :
    phi k / (k - 1)^2 * (∑ i, (p i - q i)^2 / q i) ≤ kl p q :=
  kl_of_ratio_bound hq hm fun i =>
    phi_lower_sharp hk (div_nonneg (hp i) (hq i).le) ((div_le_iff₀ (hq i)).mpr (h i))

theorem kl_lower {p q : α → ℝ} {k : ℝ} (hk : 1 ≤ k)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 < q i) (hm : ∑ i, p i = ∑ i, q i)
    (h : ∀ i, p i ≤ k * q i) :
    (log k - 1) / k * (∑ i, (p i - q i)^2 / q i) ≤ kl p q :=
  kl_of_ratio_bound hq hm fun i =>
    phi_lower hk (div_nonneg (hp i) (hq i).le) ((div_le_iff₀ (hq i)).mpr (h i))


abbrev Table (k : ℕ) := Fin k × Fin k → ℝ

def uniform (k : ℕ) : Table k := fun _ => 1 / (k : ℝ)^2

/-- Balanced overlap of two colourings. -/
structure Balanced {k : ℕ} (p : Table k) : Prop where
  nonneg : ∀ a, 0 ≤ p a
  row : ∀ i, ∑ j, p (i, j) = 1 / (k : ℝ)
  col : ∀ j, ∑ i, p (i, j) = 1 / (k : ℝ)

variable {k : ℕ} {p : Table k}

theorem uniform_balanced (hk : 0 < k) : Balanced (uniform k) := by
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have ht : (∑ _i : Fin k, 1 / (k : ℝ)^2) = 1 / (k : ℝ) := by
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
    ring
  exact ⟨fun _ => by unfold uniform; positivity, fun _ => ht, fun _ => ht⟩

theorem Balanced.mass (hp : Balanced p) (hk : 0 < k) : ∑ a, p a = 1 := by
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  rw [Fintype.sum_prod_type]
  simp_rw [hp.row]
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one_div, div_self hk'.ne']

theorem Balanced.cap (hp : Balanced p) (hk : 0 < k) (a : Fin k × Fin k) :
    p a ≤ (k : ℝ) * uniform k a := by
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  calc
    _ ≤ ∑ j, p (a.1,j) := single_le_sum (f := fun j => p (a.1,j))
      (fun j _ => hp.nonneg _) (mem_univ a.2)
    _ = _ := by rw [hp.row, uniform]; field_simp; ring

/-- Squared Frobenius distance from the constant table. -/
def distSq (p : Table k) : ℝ := ∑ a, (p a - uniform k a)^2

theorem distSq_nonneg (p : Table k) : 0 ≤ distSq p :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem distSq_pos (h : p ≠ uniform k) : 0 < distSq p := by
  obtain ⟨a, ha⟩ := Function.ne_iff.mp h
  exact lt_of_lt_of_le (sq_pos_of_ne_zero (sub_ne_zero.mpr ha))
    (single_le_sum (f := fun i => (p i - uniform k i)^2)
      (fun _ _ => sq_nonneg _) (mem_univ a))

private theorem chi_uniform (p : Table k) :
    (∑ a, (p a - uniform k a)^2 / uniform k a) = (k : ℝ)^2 * distSq p := by
  unfold distSq
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [uniform, one_div, div_inv_eq_mul, mul_comm]

theorem overlap_kl_sharp (hk : 1 < k) (hp : Balanced p) :
    phi k / ((k : ℝ) - 1)^2 * (k : ℝ)^2 * distSq p ≤ kl p (uniform k) := by
  have h := zero_lt_one.trans hk
  rw [mul_assoc, ← chi_uniform]
  exact kl_lower_sharp (by exact_mod_cast hk : 1 < (k : ℝ))
    hp.nonneg (fun _ => by unfold uniform; positivity)
    ((hp.mass h).trans ((uniform_balanced h).mass h).symm) (hp.cap h)

/-- Entropy cost in the overlap optimization. Cells need not be strictly positive. -/
theorem overlap_kl (hk : 0 < k) (hp : Balanced p) :
    (k : ℝ) * (log k - 1) * distSq p ≤ kl p (uniform k) := by
  have hk' : 1 ≤ (k : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hk
  have he : (k : ℝ) * (log k - 1) = (log k - 1) / k * (k : ℝ)^2 := by
    field_simp
    ring
  rw [he, mul_assoc, ← chi_uniform]
  exact kl_lower hk' hp.nonneg (fun _ => by unfold uniform; positivity)
    ((hp.mass hk).trans ((uniform_balanced hk).mass hk).symm) (hp.cap hk)

theorem kl_self (p : α → ℝ) : kl p p = 0 := by
  unfold kl
  refine sum_eq_zero fun i _ => ?_
  by_cases hi : p i = 0
  · simp [hi]
  · rw [div_self hi, log_one, mul_zero]

/-- The objective after division by the squared first-moment exponential rate.
The intended F is the probability of d independent cells forming a matching. -/
def exponent (F : Table k → ℝ) (p : Table k) :=
  log (F p / F (uniform k)) - kl p (uniform k)

theorem exponent_uniform (F : Table k → ℝ) (h : 0 < F (uniform k)) :
    exponent F (uniform k) = 0 := by
  rw [exponent, kl_self, div_self h.ne', log_one, sub_zero]

/-- Quantitative loss away from the uniform optimizer, given a matching bound. -/
theorem exponent_le (hk : 0 < k) (hp : Balanced p) {F : Table k → ℝ} {C : ℝ}
    (hmatch : log (F p / F (uniform k)) ≤ C * distSq p) :
    exponent F p ≤ (C - k * (log k - 1)) * distSq p := by
  rw [exponent, sub_mul]
  exact sub_le_sub hmatch (overlap_kl hk hp)

theorem exponent_nonpos (hk : 0 < k) (hp : Balanced p) {F : Table k → ℝ} {C : ℝ}
    (hmatch : log (F p / F (uniform k)) ≤ C * distSq p)
    (hC : C ≤ k * (log k - 1)) : exponent F p ≤ 0 :=
  (exponent_le hk hp hmatch).trans
    (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hC) (distSq_nonneg p))

theorem exponent_neg (hk : 0 < k) (hp : Balanced p) (hne : p ≠ uniform k)
    {F : Table k → ℝ} {C : ℝ}
    (hmatch : log (F p / F (uniform k)) ≤ C * distSq p)
    (hC : C < k * (log k - 1)) : exponent F p < 0 :=
  (exponent_le hk hp hmatch).trans_lt
    (mul_neg_of_neg_of_pos (sub_neg.mpr hC) (distSq_pos hne))

theorem exponent_max (hk : 0 < k) {F : Table k → ℝ} {C : ℝ}
    (hu : 0 < F (uniform k))
    (hmatch : ∀ p, Balanced p → log (F p / F (uniform k)) ≤ C * distSq p)
    (hC : C ≤ k * (log k - 1)) :
    IsGreatest (exponent F '' {p | Balanced p}) 0 := by
  refine ⟨⟨uniform k, uniform_balanced hk, exponent_uniform F hu⟩, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  exact exponent_nonpos hk hp (hmatch p hp) hC

#print axioms overlap_kl_sharp
#print axioms overlap_kl
#print axioms exponent_max
#print axioms exponent_neg

end
end Comb.CritKL
