import CritKLCross

namespace Comb.CritKL
open Finset Real
set_option autoImplicit false
noncomputable section

variable {k s d : ℕ} {p q : Table k} {X : Rect k} {t : ℝ}

theorem inv_reserve (hd : 0 < d) (hk : 4 * d ≤ k) :
    (1 : ℝ) ≤ 1 / reserve k d ∧ 1 / reserve k d ≤ 2 ∧
    1 / reserve k d ≤ 1 + 4 * ((d : ℝ) / k) := by
  have hr := reserve_pos (show 2 * d < k by omega)
  have hp : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hx : (d : ℝ) / k ≤ 1/4 := by
    rw [div_le_div_iff₀ hp (by norm_num), one_mul, mul_comm]
    exact_mod_cast hk
  have hx' : 0 ≤ (d : ℝ) / k := by positivity
  rw [le_div_iff₀ hr, div_le_iff₀ hr, div_le_iff₀ hr, reserve, mul_div_assoc]
  refine ⟨by linarith, by linarith, ?_⟩
  nlinarith only [mul_le_mul_of_nonneg_left hx hx']

theorem F_previous (hd : 0 < d) (hk : 4 * d ≤ k) (hq : Balanced q) (hs : s < d) :
    F s q ≤ (1 / reserve k d) * F (s + 1) q := by
  have h := F_room hq (show 2*d < k by omega) hs
  rw [one_div, le_inv_mul_iff₀ (reserve_pos (show 2*d < k by omega))]
  exact h

private theorem W_occupied (hd : 0 < d) (hk : 4*d ≤ k) (hq : Balanced q) (hs : s ≤ d)
    (h : Rect k → ℝ) (r : Table k)
    (hh : W q s h (full k) = s * W q (s-1) (op r (fun _ => 1)) (full k))
    (hu : ∀ X, op r (fun _ => 1) X ≤ 1 / (k : ℝ)) :
    W q s h (full k) ≤ (2 * (d : ℝ) / k) * F s q := by
  have hkd : 2 * d < k := by omega
  have hf := F_pos hq hkd hs
  rw [hh]
  cases s with
  | zero => rw [Nat.cast_zero, zero_mul]; positivity
  | succ s =>
    rw [Nat.add_sub_cancel]
    have hF := (F_previous hd hk hq hs).trans
      (mul_le_mul_of_nonneg_right (inv_reserve hd hk).2.1 hf.le)
    calc
      _ ≤ (d : ℝ) * W q s (fun _ => 1 / (k:ℝ)) (full k) := by
        have hh' := W_le hq s (fun X _ => hu X)
        refine le_trans (mul_le_mul_of_nonneg_left hh' (Nat.cast_nonneg _)) ?_
        rw [W_const]
        have := F_pos hq hkd (show s ≤ d by omega)
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hs) (by positivity)
      _ ≤ (d : ℝ) * ((1/(k:ℝ)) * (2 * F (s+1) q)) := by
        rw [W_const]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hF (by positivity)) (by positivity)
      _ = _ := by ring

theorem W_usedR_le (hd : 0 < d) (hk : 4*d ≤ k) (hq : Balanced q) (hs : s ≤ d)
    (i : Fin k) : W q s (usedR i) (full k) ≤ (2 * (d : ℝ) / k) * F s q := by
  apply W_occupied hd hk hq hs _ (rowQ q i)
  · simpa only [mul_one] using W_usedR q i s (fun _ => 1)
  · intro X
    rw [op_row]
    split
    · exact row_bound hq X i
    · positivity

theorem W_usedC_le (hd : 0 < d) (hk : 4*d ≤ k) (hq : Balanced q) (hs : s ≤ d)
    (j : Fin k) : W q s (usedC j) (full k) ≤ (2 * (d : ℝ) / k) * F s q := by
  apply W_occupied hd hk hq hs _ (colQ q j)
  · simpa only [mul_one] using W_usedC q j s (fun _ => 1)
  · intro X
    rw [op_col]
    split
    · exact col_bound hq X j
    · positivity

private theorem line_bound (f : Fin k → ℝ) (hf : ∑ i, f i = 0) (u : Finset (Fin k))
    (hu : u.card = k-s) (hs : s ≤ k) :
    (∑ i ∈ u, f i)^2 ≤ s * ∑ i, f i ^ 2 * (if i ∈ u then (0 : ℝ) else 1) := by
  have he : ∑ i ∈ u, f i = -(∑ i ∈ uᶜ, f i) := by
    have h := sum_add_sum_compl u f
    rw [hf] at h
    linarith
  have hw : ∑ i, f i ^ 2 * (if i ∈ u then (0 : ℝ) else 1) = ∑ i ∈ uᶜ, f i ^ 2 := by
    rw [← sum_filter_of_ne (s := univ) (p := fun i => i ∈ uᶜ)]
    · rw [filter_mem_eq_inter, univ_inter]
      exact sum_congr rfl fun i hi => by simp [mem_compl.mp hi]
    · intro i _ h
      exact mem_compl.mpr (fun hu' => h (by simp [hu']))
  rw [he, neg_sq, hw]
  have h := sum_mul_sq_le_sq_mul_sq uᶜ (fun _ => (1:ℝ)) f
  simpa [card_compl, hu, Nat.sub_sub_self hs] using h

theorem r2_bound (hp : Balanced p) (hk : 0 < k) (hs : s ≤ k) (hx : Sized s X) :
    r2 p X ≤ s * ∑ a : Fin k × Fin k, delta p a ^ 2 * usedC a.2 X := by
  rw [Fintype.sum_prod_type, mul_sum]
  refine (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)).trans ?_
  refine sum_le_sum fun i _ => line_bound (fun j => delta p (i,j)) ?_ X.2 hx.2 hs
  simp [delta, sum_sub_distrib, hp.row, (uniform_balanced hk).row]

theorem c2_bound (hp : Balanced p) (hk : 0 < k) (hs : s ≤ k) (hx : Sized s X) :
    c2 p X ≤ s * ∑ a : Fin k × Fin k, delta p a ^ 2 * usedR a.1 X := by
  rw [Fintype.sum_prod_type, sum_comm, mul_sum]
  refine (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)).trans ?_
  refine sum_le_sum fun j _ => line_bound (fun i => delta p (i,j)) ?_ X.1 hx.1 hs
  simp [delta, sum_sub_distrib, hp.col, (uniform_balanced hk).col]

private theorem W_line (hd : 0 < d) (hk : 4*d ≤ k) (hq : Balanced q) (hs : s ≤ d)
    (p : Table k) (f : Rect k → ℝ) (u : Fin k × Fin k → Rect k → ℝ)
    (h : ∀ X, Sized s X → f X ≤ s * ∑ a, delta p a ^ 2 * u a X)
    (hu : ∀ a, W q s (u a) (full k) ≤ 2 * (d : ℝ) / k * F s q) :
    W q s f (full k) ≤ (2 * (d : ℝ)^2 / k) * distSq p * F s q := by
  refine (W_le hq s h).trans ?_
  simp only [W_mul, W_sum]
  have hf := F_pos hq (show 2*d < k by omega) hs
  calc
    _ ≤ (s : ℝ) * ∑ a, delta p a ^ 2 * (2 * (d : ℝ) / k * F s q) :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun a _ =>
        mul_le_mul_of_nonneg_left (hu a) (sq_nonneg _)) (Nat.cast_nonneg s)
    _ ≤ (d : ℝ) * (distSq p * (2 * (d : ℝ) / k * F s q)) := by
      rw [← sum_mul]
      have := distSq_nonneg p
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hs)
        (show 0 ≤ distSq p * (2 * (d:ℝ) / k * F s q) by positivity)
    _ = _ := by ring

theorem W_r2 (hd : 0 < d) (hk : 4*d ≤ k) (hq : Balanced q) (hs : s ≤ d) (hp : Balanced p) :
    W q s (r2 p) (full k) ≤ (2 * (d : ℝ)^2 / k) * distSq p * F s q :=
  W_line hd hk hq hs p _ (fun a => usedC a.2)
    (fun _ hx => r2_bound hp (by omega) (by omega) hx)
    (fun _ => W_usedC_le hd hk hq hs _)

theorem W_c2 (hd : 0 < d) (hk : 4*d ≤ k) (hq : Balanced q) (hs : s ≤ d) (hp : Balanced p) :
    W q s (c2 p) (full k) ≤ (2 * (d : ℝ)^2 / k) * distSq p * F s q :=
  W_line hd hk hq hs p _ (fun a => usedR a.1)
    (fun _ hx => c2_bound hp (by omega) (by omega) hx)
    (fun _ => W_usedR_le hd hk hq hs _)

/-- A coarse inductive hypothesis suffices to estimate the two marked terms. -/
def SmallMean (p : Table k) (t : ℝ) (d s : ℕ) :=
  W (segment p t) s (G p) (full k) ≤
    2 * (d : ℝ) * (t * distSq p) * F s (segment p t)

def crossCost (k d : ℕ) : ℝ :=
  (1 / (k : ℝ)) * (14 * (d : ℝ)^2 / k + 4)

theorem W_cross (hd : 0 < d) (hk : 4*d ≤ k) (hp : Balanced p) (hs : s ≤ d)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (hm : SmallMean p t d s) :
    W (segment p t) s (cross p (segment p t)) (full k) ≤
      crossCost k d * (t * distSq p) * F s (segment p t) := by
  have hkp : 0 < k := by omega
  have hq := segment_balanced hkp hp ht
  have hf := F_pos hq (show 2*d < k by omega) hs
  have hb := distSq_nonneg p
  have ht' := ht.1
  have h := W_le hq s (fun _ hx => cross_upper hp hkp (show s < k by omega) hx ht)
  rw [W_add, W_mul, W_mul, W_add, W_add, W_mul, W_mul, W_const] at h
  have hl := W_r2 hd hk hq hs hp
  have hc := W_c2 hd hk hq hs hp
  have h₁ := (mul_le_mul_of_nonneg_left hm (sq_nonneg (baseCell k s))).trans
    (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (base_bounds hkp (by omega : s < k)).1 (base_bounds hkp (by omega : s < k)).2 2)
      (by positivity))
  have h₂ := mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hl
      (by norm_num : (0:ℝ) ≤ 3)) (mul_le_mul_of_nonneg_left hc (by norm_num : (0:ℝ) ≤ 3)))
      (show 0 ≤ t * (1 / (k : ℝ)) by positivity)
  have h₃ := mul_le_mul_of_nonneg_right (show (d:ℝ) ≤ (d:ℝ)^2 by
      have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
      nlinarith)
    (show 0 ≤ (1 / (k:ℝ))^2 * (t * distSq p) * F s (segment p t) by positivity)
  refine h.trans ?_
  unfold crossCost
  simp only [div_eq_mul_inv] at h₁ h₂ h₃ ⊢
  linarith only [h₁,h₂,h₃]

theorem W_diagonal (hd : 0 < d) (hk : 4*d ≤ k) (hp : Balanced p) (hs : s ≤ d)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (hm : SmallMean p t d s) :
    W (segment p t) s (diagonal p (segment p t)) (full k) ≤
      (1 + 2 * ((d : ℝ) / k)) * (t * distSq p) * F s (segment p t) := by
  have hq := segment_balanced (by omega) hp ht
  have hf := F_pos hq (show 2*d < k by omega) hs
  have hb := distSq_nonneg p
  have ht' := ht.1
  have h := W_le hq s (fun X _ => diagonal_upper p X ht.1)
  rw [W_add, W_mul, W_const] at h
  have hk' : 1 ≤ (k:ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
  have h₁ := (mul_le_mul_of_nonneg_left hm (show 0 ≤ 1 / (k:ℝ)^2 by positivity)).trans
    (mul_le_mul_of_nonneg_right
      (one_div_le_one_div_of_le (show 0 < (k:ℝ) by positivity)
        (show (k:ℝ) ≤ (k:ℝ)^2 by nlinarith)) (by positivity))
  refine h.trans ?_
  simp only [div_eq_mul_inv] at h₁ ⊢
  linarith only [h₁]

#print axioms W_cross
#print axioms W_diagonal
end
end Comb.CritKL
