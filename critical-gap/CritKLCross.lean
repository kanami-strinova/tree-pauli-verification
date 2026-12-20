import CritKLHits

namespace Comb.CritKL
open Finset Real
set_option autoImplicit false
noncomputable section

variable {k s d : ℕ} {p q : Table k} {X : Rect k} {t : ℝ}

def rsum (p : Table k) (X : Rect k) (i : Fin k) := ∑ j ∈ X.2, p (i,j)
def csum (p : Table k) (X : Rect k) (j : Fin k) := ∑ i ∈ X.1, p (i,j)
def r2 (p : Table k) (X : Rect k) := ∑ i ∈ X.1, rsum (delta p) X i ^ 2
def c2 (p : Table k) (X : Rect k) := ∑ j ∈ X.2, csum (delta p) X j ^ 2

theorem op_row (q : Table k) (X : Rect k) (i : Fin k) :
    op (rowQ q i) (fun _ => 1) X = if i ∈ X.1 then rsum q X i else 0 := by
  rw [op_one, sum_product, sum_comm]
  simp only [rowQ, rsum, sum_ite_irrel, sum_const_zero, sum_ite_eq']

theorem op_col (q : Table k) (X : Rect k) (j : Fin k) :
    op (colQ q j) (fun _ => 1) X = if j ∈ X.2 then csum q X j else 0 := by
  rw [op_one, sum_product]
  simp only [colQ, csum, sum_ite_irrel, sum_const_zero, sum_ite_eq']

theorem op_two (q : Table k) (X : Rect k) (a : Fin k × Fin k) :
    op (colQ q a.2) (op (rowQ q a.1) (fun _ => 1)) X =
      if a ∈ X.1 ×ˢ X.2 then
        (rsum q X a.1 - q a) * (csum q X a.2 - q a) else 0 := by
  rw [op, sum_product, sum_comm]
  simp only [colQ, ite_mul, zero_mul, sum_ite_irrel, sum_const_zero, sum_ite_eq', mem_product, op_row, cut,
    mem_erase]
  by_cases hi : a.1 ∈ X.1
  · by_cases hj : a.2 ∈ X.2
    · simp only [hi, hj, and_true, true_and, if_true]
      have hu : ∑ j ∈ X.2.erase a.2, q (a.1,j) = rsum q X a.1 - q a :=
        eq_sub_of_add_eq (sum_erase_add _ _ hj)
      have hv : ∑ i ∈ X.1.erase a.1, q (i,a.2) = csum q X a.2 - q a :=
        eq_sub_of_add_eq (sum_erase_add _ _ hi)
      simp only [rsum] at hu ⊢
      rw [← hu, ← hv, mul_sum]
      rw [← sum_subset (erase_subset a.1 X.1) (f := fun i => q (i, a.2) *
        (if a.1 ≠ i then ∑ j ∈ X.2.erase a.2, q (a.1,j) else 0))]
      · refine sum_congr rfl fun i h => ?_
        rw [if_pos (Ne.symm (mem_erase.mp h).1), mul_comm]
      · intro i h hn
        have he : a.1 = i := by by_contra h'; exact hn (mem_erase.mpr ⟨Ne.symm h', h⟩)
        simp [he]
    · simp [hj]
  · simp [hi]

theorem cross_formula (p q : Table k) (X : Rect k) :
    cross p q X = ∑ a ∈ X.1 ×ˢ X.2, delta p a *
      ((rsum q X a.1 - q a) * (csum q X a.2 - q a)) := by
  simp only [cross, op_two, mul_ite, mul_zero, ← sum_filter, filter_mem_eq_inter, univ_inter]

theorem row_bound (hp : Balanced p) (X : Rect k) (i : Fin k) :
    rsum p X i ≤ 1 / (k : ℝ) :=
  (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => hp.nonneg _)).trans_eq (hp.row i)

theorem col_bound (hp : Balanced p) (X : Rect k) (j : Fin k) :
    csum p X j ≤ 1 / (k : ℝ) :=
  (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => hp.nonneg _)).trans_eq (hp.col j)

theorem point_bound (hp : Balanced p) (a : Fin k × Fin k) :
    p a ≤ 1 / (k : ℝ) :=
  (single_le_sum (f := fun j => p (a.1,j)) (fun _ _ => hp.nonneg _) (mem_univ a.2)).trans_eq
    (hp.row a.1)

private theorem point_cross {u v x y a t : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (ha : 0 ≤ a) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (u - v) * ((a + t * (x - (u-v))) * (a + t * (y - (u-v)))) ≤
      a^2 * (u-v) + a*t*((u-v)*x + (u-v)*y) +
      t * ((u+v)*x^2 + (u+v)*y^2 + 2*(u+v)*(u-v)^2) := by
  let z := u-v
  have h₁ : (x-z)*(y-z) ≤ x^2 + y^2 + 2*z^2 := by
    nlinarith only [sq_nonneg (x-y), sq_nonneg (x+z), sq_nonneg (y+z)]
  have h₂ : -((x-z)*(y-z)) ≤ x^2 + y^2 + 2*z^2 := by
    nlinarith only [sq_nonneg (x+y-2*z), sq_nonneg (x+z), sq_nonneg (y+z)]
  have h₃ : z * ((x-z)*(y-z)) ≤ (u+v) * (x^2 + y^2 + 2*z^2) := by
    dsimp [z] at *
    linarith only [mul_le_mul_of_nonneg_left h₁ hu, mul_le_mul_of_nonneg_left h₂ hv]
  have h₄ := (mul_le_mul_of_nonneg_left h₃ (sq_nonneg t)).trans
    (mul_le_mul_of_nonneg_right (pow_le_of_le_one ht.1 ht.2 (by decide : (2:ℕ) ≠ 0))
      (show 0 ≤ (u+v)*(x^2+y^2+2*z^2) by positivity))
  dsimp [z] at h₄
  linarith only [h₄, mul_nonneg (mul_nonneg ha ht.1) (sq_nonneg (u-v))]

def baseCell (k s : ℕ) : ℝ := ((k : ℝ) - s - 1) * (1 / (k : ℝ)^2)

theorem base_bounds (hk : 0 < k) (hs : s < k) :
    0 ≤ baseCell k s ∧ baseCell k s ≤ 1 / (k : ℝ) := by
  have hp : 0 < (k : ℝ) := by exact_mod_cast hk
  have ha : (s : ℝ) + 1 ≤ k := by exact_mod_cast hs
  unfold baseCell
  constructor
  · exact mul_nonneg (by linarith) (by positivity)
  · rw [mul_one_div, div_le_div_iff₀ (sq_pos_of_pos hp) hp]
    nlinarith [Nat.cast_nonneg (α := ℝ) s]

theorem cross_point (hp : Balanced p) (hk : 0 < k) (hs : s < k)
    (hx : Sized s X) (ht : t ∈ Set.Icc (0 : ℝ) 1) (a : Fin k × Fin k) :
    delta p a * ((rsum (segment p t) X a.1 - segment p t a) *
      (csum (segment p t) X a.2 - segment p t a)) ≤
      (baseCell k s)^2 * delta p a +
      baseCell k s*t*(delta p a * rsum (delta p) X a.1 + delta p a * csum (delta p) X a.2) +
      t * ((p a + uniform k a) * rsum (delta p) X a.1 ^ 2 +
        (p a + uniform k a) * csum (delta p) X a.2 ^ 2 +
        2 * (p a + uniform k a) * delta p a ^ 2) := by
  have h₁ : rsum (segment p t) X a.1 - segment p t a =
      baseCell k s + t * (rsum (delta p) X a.1 - delta p a) := by
    simp only [rsum,segment,delta,uniform,sum_add_distrib,← mul_sum,sum_const,
      nsmul_eq_mul,hx.2,Nat.cast_sub hs.le,baseCell]
    ring
  have h₂ : csum (segment p t) X a.2 - segment p t a =
      baseCell k s + t * (csum (delta p) X a.2 - delta p a) := by
    simp only [csum,segment,delta,uniform,sum_add_distrib,← mul_sum,sum_const,
      nsmul_eq_mul,hx.1,Nat.cast_sub hs.le,baseCell]
    ring
  rw [h₁,h₂]
  exact point_cross (hp.nonneg a) ((uniform_balanced hk).nonneg a) (base_bounds hk hs).1 ht

theorem cross_upper (hp : Balanced p) (hk : 0 < k) (hs : s < k) (hx : Sized s X)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    cross p (segment p t) X ≤ (baseCell k s)^2 * G p X +
      t * (1 / (k : ℝ)) * (3 * r2 p X + 3 * c2 p X + 4 * distSq p) := by
  have hu := uniform_balanced hk
  have hr : ∑ a ∈ X.1 ×ˢ X.2, delta p a * rsum (delta p) X a.1 = r2 p X := by
    rw [sum_product]
    simp only [r2, ← sum_mul, rsum, sq]
  have hc : ∑ a ∈ X.1 ×ˢ X.2, delta p a * csum (delta p) X a.2 = c2 p X := by
    rw [sum_product, sum_comm]
    simp only [c2, ← sum_mul, csum, sq]
  have br : ∑ a ∈ X.1 ×ˢ X.2, (p a + uniform k a) * rsum (delta p) X a.1 ^ 2 ≤
      (1 / (k : ℝ) + 1/k) * r2 p X := by
    rw [sum_product, r2, mul_sum]
    refine sum_le_sum fun i _ => ?_
    dsimp only
    rw [← sum_mul, sum_add_distrib]
    exact mul_le_mul_of_nonneg_right (add_le_add (row_bound hp X i) (row_bound hu X i))
      (sq_nonneg _)
  have bc : ∑ a ∈ X.1 ×ˢ X.2, (p a + uniform k a) * csum (delta p) X a.2 ^ 2 ≤
      (1 / (k : ℝ) + 1/k) * c2 p X := by
    rw [sum_product, sum_comm, c2, mul_sum]
    refine sum_le_sum fun j _ => ?_
    dsimp only
    rw [← sum_mul, sum_add_distrib]
    exact mul_le_mul_of_nonneg_right (add_le_add (col_bound hp X j) (col_bound hu X j))
      (sq_nonneg _)
  have bt : ∑ a ∈ X.1 ×ˢ X.2, 2 * (p a + uniform k a) * delta p a ^ 2 ≤
      2 * (1 / (k : ℝ) + 1/k) * distSq p := by
    calc
      _ ≤ ∑ a ∈ X.1 ×ˢ X.2, 2 * (1 / (k : ℝ) + 1/k) * delta p a ^ 2 :=
        sum_le_sum fun a _ => mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (add_le_add (point_bound hp a) (point_bound hu a))
            (by norm_num)) (sq_nonneg _)
      _ ≤ _ := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (subset_univ _)
          (fun a _ _ => sq_nonneg (delta p a))) (by positivity)
  have hp' : 0 ≤ r2 p X + c2 p X :=
    add_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)
  have bd := mul_le_mul_of_nonneg_right (base_bounds hk hs).2 hp'
  rw [cross_formula]
  refine le_trans (sum_le_sum fun a _ => cross_point hp hk hs hx ht a) ?_
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum,
    sum_add_distrib, hr, hc, sum_add_distrib, sum_add_distrib]
  unfold G
  linarith only [mul_le_mul_of_nonneg_left bd ht.1,
    mul_le_mul_of_nonneg_left (add_le_add (add_le_add br bc) bt) ht.1]

theorem diagonal_upper (p : Table k) (X : Rect k) (ht : 0 ≤ t) :
    diagonal p (segment p t) X ≤ (1 / (k : ℝ)^2) * G p X + t * distSq p := by
  have h : diagonal p (segment p t) X = (1 / (k : ℝ)^2) * G p X +
      t * ∑ a ∈ X.1 ×ˢ X.2, delta p a ^ 2 := by
    simp only [G, diagonal, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by unfold segment delta uniform; ring
  rw [h]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun a _ _ => sq_nonneg (delta p a))) ht)

#print axioms cross_upper
end
end Comb.CritKL
