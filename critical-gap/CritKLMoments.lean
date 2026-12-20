import CritKLFinite

/-!
# Weighted matching recurrence on unused rectangles

All expectations below are finite weighted sums. Positivity of the denominators
and the first derivative formula follow from the finite matching construction.
-/

namespace Comb.CritKL

open Finset Real Filter
open scoped Topology

set_option autoImplicit false
noncomputable section

variable {k s d : ℕ} {p : Table k} {X : Rect k} {t e : ℝ}

private def R (p : Table k) (X : Rect k) (i : Fin k) :=
  ∑ j ∈ X.2, delta p (i,j)
private def C (p : Table k) (X : Rect k) (j : Fin k) :=
  ∑ i ∈ X.1, delta p (i,j)

private theorem cut_formula (p : Table k) {a : Fin k × Fin k} (ha : a ∈ X.1 ×ˢ X.2) :
    G p (cut X a) = G p X - R p X a.1 - C p X a.2 + delta p a := by
  obtain ⟨hi,hj⟩ := mem_product.mp ha
  simp only [G, cut, R, C, sum_product]
  have h₁ := sum_erase_add _ (fun i => ∑ j ∈ X.2, delta p (i,j)) hi
  have h₂ := sum_erase_add _ (fun i => delta p (i,a.2)) hi
  have h₃ (i : Fin k) : ∑ j ∈ X.2.erase a.2, delta p (i,j) =
      (∑ j ∈ X.2, delta p (i,j)) - delta p (i,a.2) :=
    eq_sub_of_add_eq (sum_erase_add _ _ hj)
  simp_rw [h₃, sum_sub_distrib]
  linarith only [h₁,h₂]

/-- Exact inclusion-exclusion for the two marked positions. -/
private theorem op_delta_formula (p : Table k) (X : Rect k) :
    op (delta p) (G p) X =
    G p X ^ 2 - (∑ i ∈ X.1, R p X i ^ 2) - (∑ j ∈ X.2, C p X j ^ 2)
      + ∑ a ∈ X.1 ×ˢ X.2, delta p a ^ 2 := by
  have hr : ∑ a ∈ X.1 ×ˢ X.2, delta p a * R p X a.1 = ∑ i ∈ X.1, R p X i ^ 2 := by
    rw [sum_product]
    simp only [← sum_mul, R, sq]
  have hc : ∑ a ∈ X.1 ×ˢ X.2, delta p a * C p X a.2 = ∑ j ∈ X.2, C p X j ^ 2 := by
    rw [sum_product, sum_comm]
    simp only [← sum_mul, C, sq]
  calc
    _ = ∑ a ∈ X.1 ×ˢ X.2, delta p a *
        (G p X - R p X a.1 - C p X a.2 + delta p a) :=
      sum_congr rfl fun a ha => by rw [cut_formula p ha]
    _ = _ := by
      simp only [mul_add, mul_sub, sum_add_distrib, sum_sub_distrib, hr, hc,
        ← sum_mul, sq, G]

private theorem op_uniform_formula (p : Table k) (hk : 0 < k)
    (hs : s < k) (hx : Sized s X) :
    op (uniform k) (G p) X = area k (s+1) * G p X := by
  have h : op (delta p) (fun _ => 1) = G p := funext (op_one (delta p))
  rw [← h, op_comm, op, op_one, mul_sum]
  refine sum_congr rfl fun a ha => ?_
  have hy : Sized (s+1) (cut X a) := by
    obtain ⟨hi,hj⟩ := mem_product.mp ha
    simp only [Sized, cut, card_erase_of_mem hi, card_erase_of_mem hj, hx.1, hx.2]
    omega
  rw [op_one, area_mass hk hs hy, mul_comm]

theorem op_G_upper (p : Table k) (hk : 0 < k) (hs : s < k)
    (hx : Sized s X) (ht : 0 ≤ t) :
    op (segment p t) (G p) X ≤ area k (s + 1) * G p X + t * (G p X ^ 2 + distSq p) := by
  have he : op (segment p t) (G p) X =
      op (uniform k) (G p) X + t * op (delta p) (G p) X := by
    simp only [segment, op, delta, add_mul, mul_assoc, sum_add_distrib, mul_sum]
  rw [he, op_uniform_formula p hk hs hx, op_delta_formula]
  apply add_le_add_left
  apply mul_le_mul_of_nonneg_left _ ht
  refine add_le_add ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ _)
    (fun a _ _ => sq_nonneg (delta p a)))
  exact (sub_le_self _ (sum_nonneg fun _ _ => sq_nonneg _)).trans
    (sub_le_self _ (sum_nonneg fun _ _ => sq_nonneg _))

def mean (p : Table k) (t : ℝ) (s : ℕ) :=
  W (segment p t) s (G p) (full k) / F s (segment p t)

def ratio (q : Table k) (s : ℕ) := F (s+1) q / F s q

def variance (p : Table k) (t : ℝ) (s : ℕ) :=
  W (segment p t) s (fun X => G p X ^ 2) (full k) / F s (segment p t) - mean p t s ^ 2

theorem mean_zero (hk : 0 < k) (hp : Balanced p) (t : ℝ) : mean p t 0 = 0 := by
  change G p (full k) / 1 = 0
  simp [G, full, delta, sum_sub_distrib, hp.mass hk, (uniform_balanced hk).mass hk]

theorem ratio_identity (hk : 0 < k) (hs : s ≤ k)
    (hq : Balanced (segment p t)) (hf : 0 < F s (segment p t)) :
    ratio (segment p t) s = area k s + t * mean p t s := by
  have h := W_eq (segment p t) hq s (fun _ hx => ratio_eq p t hk hs hx)
  rw [W_add, W_const, W_mul] at h
  unfold ratio mean
  unfold F at *
  rw [W_right, h, add_div, mul_div_cancel_right₀ _ hf.ne', mul_div_assoc]

theorem mean_step (hk : 2 * d < k) (hs : s+1 < d) (ht : 0 ≤ t)
    (hq : Balanced (segment p t)) (hv : variance p t s ≤ e * distSq p) :
    ratio (segment p t) s * mean p t (s + 1) ≤
      area k (s + 1) * mean p t s + t * (mean p t s ^ 2 + (1+e) * distSq p) := by
  have h := W_le hq s (fun _ hx => op_G_upper p (show 0 < k by omega)
    (show s < k by omega) hx ht)
  rw [W_add, W_mul, W_mul, W_add, W_const, ← W_right] at h
  have h₀ := F_pos hq hk (show s ≤ d by omega)
  have h₁ := F_pos hq hk hs.le
  have he : ratio (segment p t) s * mean p t (s + 1) =
      W (segment p t) (s + 1) (G p) (full k) / F s (segment p t) := by
    unfold ratio mean
    field_simp
    ring
  rw [he]
  refine le_trans (div_le_div_of_nonneg_right h h₀.le) ?_
  rw [add_div, mul_div_assoc, mul_div_assoc, add_div, mul_div_cancel_right₀ _ h₀.ne']
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ ht
  unfold variance at hv
  linarith only [hv]

def VarianceBound (d : ℕ) (p : Table k) (e : ℝ) :=
  ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ s : ℕ, s+1 < d → variance p t s ≤ e * distSq p

theorem finite_matching_data (hd : 0 < d) (hk : 2 * d < k) (hp : Balanced p)
    (hv : VarianceBound d p e) :
    MatchingData k d e (distSq p) (F d ∘ segment p) := by
  intro t ht
  have hk' : 0 < k := by omega
  have hq := segment_balanced hk' hp ht
  refine ⟨F_pos hq hk le_rfl, mean p t, ratio (segment p t), ?_, ?_⟩
  · refine ⟨mean_zero hk' hp t, ?_, ?_, fun s hs => mean_step hk hs ht.1 hq (hv t ht s hs)⟩
    · intro s hs
      exact (le_div_iff₀ (F_pos hq hk hs.le)).mpr (F_room hq hk hs)
    · intro s hs
      exact ratio_identity hk' (by omega) hq (F_pos hq hk hs.le)
  · have h₀ := F_pos hq hk (show d - 1 ≤ d by omega)
    have h₁ := F_pos hq hk (le_refl d)
    convert F_deriv p t d using 1
    simp only [Function.comp_apply, mean, ratio, Nat.sub_add_cancel hd]
    field_simp

theorem finite_log_bound (hd : 0 < d) (hk : 4 * d ≤ k) (hp : Balanced p)
    (he : 0 ≤ e) (hv : VarianceBound d p e) :
    log (F d p / F d (uniform k)) ≤ matchingCoeff d (correction k d e) * distSq p :=
  matching_table_bound (finite_matching_data hd (by omega) hp hv) hd hk he

theorem finite_optimizer {η A : ℝ} (hη : 0 < η) (hA : 0 ≤ A) :
    ∀ᶠ d : ℕ in atTop,
      (∀ p : Table (colours η d), Balanced p →
        VarianceBound d p (varianceError A (colours η d) d)) →
      IsGreatest (exponent (F d) '' {p : Table (colours η d) | Balanced p}) 0 ∧
      ∀ p : Table (colours η d), Balanced p → p ≠ uniform (colours η d) → exponent (F d) p < 0 := by
  filter_upwards [eventual_matching_optimizer hη hA, colours_large hη, eventually_gt_atTop 0]
    with d h hk hd
  intro hv
  exact h (F d) fun p hp => finite_matching_data hd (by omega) hp (hv p hp)

#print axioms mean_step
#print axioms finite_log_bound
#print axioms finite_optimizer
end
end Comb.CritKL
