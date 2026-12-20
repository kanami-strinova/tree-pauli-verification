import CritKLMatch

/-!
# Finite weighted matchings

A state records unused rows and columns. The operator for one new position
commutes with the operator for every other weight table. This yields the
derivative identity without division by the weights of individual cells.
-/

namespace Comb.CritKL

open Finset Real Filter
open scoped Topology

set_option autoImplicit false
noncomputable section

abbrev Rect (k : ℕ) := Finset (Fin k) × Finset (Fin k)
variable {k : ℕ}

def full (k : ℕ) : Rect k := (univ, univ)
def cut (X : Rect k) (a : Fin k × Fin k) : Rect k := (X.1.erase a.1, X.2.erase a.2)
def op (q : Table k) (f : Rect k → ℝ) (X : Rect k) :=
  ∑ a ∈ X.1 ×ˢ X.2, q a * f (cut X a)

def delta (p : Table k) : Table k := fun a => p a - uniform k a
def G (p : Table k) (X : Rect k) := ∑ a ∈ X.1 ×ˢ X.2, delta p a

theorem op_one (q : Table k) (X : Rect k) :
    op q (fun _ => 1) X = ∑ a ∈ X.1 ×ˢ X.2, q a := by simp [op]

private theorem expand_op (q : Table k) (f : Rect k → ℝ) (X : Rect k) (a : Fin k × Fin k) :
    op q f (cut X a) = ∑ b ∈ X.1 ×ˢ X.2,
      if b.1 ≠ a.1 ∧ b.2 ≠ a.2 then q b * f (cut (cut X a) b) else 0 := by
  rw [← sum_filter, op]
  congr 1
  ext b
  simp [cut, and_assoc, and_left_comm, and_comm]

theorem op_comm (p q : Table k) (f : Rect k → ℝ) : op p (op q f) = op q (op p f) := by
  funext X
  rw [op]
  conv_rhs => rw [op]
  simp_rw [expand_op, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  by_cases h : b.1 ≠ a.1 ∧ b.2 ≠ a.2
  · rw [if_pos h, if_pos ⟨h.1.symm, h.2.symm⟩]
    have hc : cut (cut X b) a = cut (cut X a) b := by simp [cut, erase_right_comm]
    rw [hc, mul_left_comm]
  · have h' : ¬(a.1 ≠ b.1 ∧ a.2 ≠ b.2) := fun u => h ⟨u.1.symm, u.2.symm⟩
    rw [if_neg h, if_neg h', mul_zero, mul_zero]

def W (q : Table k) (s : ℕ) (f : Rect k → ℝ) := ((op q)^[s]) f
def F (d : ℕ) (q : Table k) : ℝ := W q d (fun _ => 1) (full k)

theorem W_right (q : Table k) (s : ℕ) (f : Rect k → ℝ) :
    W q (s + 1) f = W q s (op q f) := Function.iterate_succ_apply _ _ _

theorem W_left (q : Table k) (s : ℕ) (f : Rect k → ℝ) :
    W q (s + 1) f = op q (W q s f) := Function.iterate_succ_apply' _ _ _

theorem W_op (p q : Table k) (s : ℕ) (f : Rect k → ℝ) :
    op p (W q s f) = W q s (op p f) :=
  Function.Commute.iterate_right (op_comm p q) s f

private theorem W_deriv (p : Table k) (f : Rect k → ℝ) (t : ℝ) (s : ℕ) (X : Rect k) :
    HasDerivAt (fun u => W (segment p u) s f X)
      (s * W (segment p t) (s - 1) (op (delta p) f) X) t := by
  induction s generalizing X with
  | zero =>
    simp only [Nat.cast_zero, zero_mul]
    exact hasDerivAt_const _ _
  | succ s ih =>
    simp only [W_left _ s f, op, Nat.add_sub_cancel]
    have hh (a : Fin k × Fin k) :
        HasDerivAt (fun u => segment p u a) (delta p a) t := by
      simpa only [one_mul] using (((hasDerivAt_id' t).mul_const (delta p a)).const_add (uniform k a))
    convert HasDerivAt.sum (u := X.1 ×ˢ X.2)
      (fun a _ => (hh a).mul (ih (cut X a))) using 1
    rw [sum_add_distrib, Nat.cast_succ, add_mul, one_mul]
    have h1 := congrFun (W_op (delta p) (segment p t) s f) X
    rw [op] at h1
    rw [h1, add_comm]
    congr 1
    cases s with
    | zero => simp
    | succ s =>
      rw [W_left _ s (op (delta p) f), op, mul_sum]
      refine sum_congr rfl fun a _ => ?_
      simp only [Nat.add_sub_cancel]
      ring

theorem F_deriv (p : Table k) (t : ℝ) (d : ℕ) :
    HasDerivAt (fun u => F d (segment p u))
      (d * W (segment p t) (d - 1) (G p) (full k)) t := by
  have h : op (delta p) (fun _ => 1) = G p := funext (op_one (delta p))
  rw [← h]
  exact W_deriv p _ _ _ _

def Sized (s : ℕ) (X : Rect k) : Prop :=
  X.1.card = k - s ∧ X.2.card = k - s

theorem W_le {q : Table k} (hq : Balanced q) (s : ℕ) {f g : Rect k → ℝ}
    (h : ∀ X, Sized s X → f X ≤ g X) : W q s f (full k) ≤ W q s g (full k) := by
  induction s generalizing f g with
  | zero =>
    exact h _ (by simp [Sized, full])
  | succ s ih =>
    rw [W_right, W_right]
    apply ih
    intro X hX
    refine sum_le_sum fun a ha => mul_le_mul_of_nonneg_left (h _ ?_) (hq.nonneg _)
    rcases mem_product.mp ha with ⟨hi,hj⟩
    simp only [Sized, cut, card_erase_of_mem hi, card_erase_of_mem hj, hX.1, hX.2]
    omega

theorem W_eq (q : Table k) (hq : Balanced q) (s : ℕ) {f g : Rect k → ℝ}
    (h : ∀ X, Sized s X → f X = g X) : W q s f (full k) = W q s g (full k) :=
  le_antisymm (W_le hq s (fun X hx => (h X hx).le)) (W_le hq s (fun X hx => (h X hx).ge))

theorem W_add (q : Table k) (s : ℕ) (f g : Rect k → ℝ) (X : Rect k) :
    W q s (fun Y => f Y + g Y) X = W q s f X + W q s g X := by
  induction s generalizing X with
  | zero => rfl
  | succ s ih => simp only [W_left, op, ih, mul_add, sum_add_distrib]

theorem W_mul (q : Table k) (s : ℕ) (c : ℝ) (f : Rect k → ℝ) (X : Rect k) :
    W q s (fun Y => c * f Y) X = c * W q s f X := by
  induction s generalizing X with
  | zero => rfl
  | succ s ih =>
    simp only [W_left, op, ih, mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem W_const (q : Table k) (s : ℕ) (c : ℝ) :
    W q s (fun _ => c) (full k) = c * F s q := by
  simpa only [mul_one, F] using W_mul q s c (fun _ => 1) (full k)

variable {p q : Table k} {s d : ℕ} {X : Rect k} {t : ℝ}

theorem segment_balanced (hk : 0 < k) (hp : Balanced p) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    Balanced (segment p t) := by
  have hu := uniform_balanced hk
  constructor
  · intro a
    unfold segment
    linarith only [mul_nonneg (sub_nonneg.mpr ht.2) (hu.nonneg a), mul_nonneg ht.1 (hp.nonneg a)]
  · intro i
    simp only [segment, sum_add_distrib, ← mul_sum, sum_sub_distrib, hu.row, hp.row,
      sub_self, mul_zero, add_zero]
  · intro j
    simp only [segment, sum_add_distrib, ← mul_sum, sum_sub_distrib, hu.col, hp.col,
      sub_self, mul_zero, add_zero]

theorem area_mass (hk : 0 < k) (hs : s ≤ k) (hx : Sized s X) :
    (∑ a ∈ X.1 ×ˢ X.2, uniform k a) = area k s := by
  have hp : 0 < (k : ℝ) := by exact_mod_cast hk
  simp only [uniform, sum_const, card_product, hx.1, hx.2, nsmul_eq_mul,
    Nat.cast_mul, Nat.cast_sub hs, area]
  field_simp
  ring

theorem ratio_eq (p : Table k) (t : ℝ) (hk : 0 < k) (hs : s ≤ k) (hx : Sized s X) :
    op (segment p t) (fun _ => 1) X = area k s + t * G p X := by
  rw [op_one]
  simp only [segment, sum_add_distrib, ← mul_sum, area_mass hk hs hx, G, delta]

theorem room_lower (hq : Balanced q) (hk : 0 < k) (hs : s ≤ d) (hd : d ≤ k)
    (hx : Sized s X) : reserve k d ≤ op q (fun _ => 1) X := by
  have hp : 0 < (k : ℝ) := by exact_mod_cast hk
  have h₁ : (∑ a ∈ X.1 ×ˢ univ, q a) = ((k : ℝ) - s) / k := by
    rw [sum_product]
    simp only [hq.row, sum_const, hx.1, nsmul_eq_mul, Nat.cast_sub (hs.trans hd), mul_one_div]
  have h₂ : (∑ a ∈ X.1 ×ˢ X.2ᶜ, q a) ≤ (s : ℝ) / k := by
    calc
      _ ≤ ∑ a ∈ univ ×ˢ X.2ᶜ, q a := sum_le_sum_of_subset_of_nonneg
        (product_subset_product (subset_univ _) (Subset.refl _)) (fun a _ _ => hq.nonneg a)
      _ = _ := by
        rw [sum_product, sum_comm]
        simp only [hq.col, sum_const, nsmul_eq_mul, card_compl, Fintype.card_fin, hx.2,
          Nat.sub_sub_self (hs.trans hd), mul_one_div]
  have h₃ : (∑ a ∈ X.1 ×ˢ X.2, q a) + (∑ a ∈ X.1 ×ˢ X.2ᶜ, q a) =
      ∑ a ∈ X.1 ×ˢ univ, q a := by
    rw [sum_product, sum_product, sum_product, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ => sum_add_sum_compl _ _
  have h₄ : reserve k d ≤ ((k : ℝ) - s) / k - (s : ℝ) / k := by
    have hsd : (s : ℝ) ≤ d := by exact_mod_cast hs
    unfold reserve
    field_simp
    exact div_le_div_of_nonneg_right (by linarith) hp.le
  rw [op_one]
  linarith only [h₁,h₂,h₃,h₄]

theorem F_room (hq : Balanced q) (hk : 2 * d < k) (hs : s < d) :
    reserve k d * F s q ≤ F (s+1) q := by
  rw [← W_const, F, W_right]
  exact W_le hq s fun _ hx => room_lower hq (by omega) hs.le (by omega) hx

theorem F_pos (hq : Balanced q) (hk : 2 * d < k) (hs : s ≤ d) : 0 < F s q := by
  induction s with
  | zero => exact zero_lt_one
  | succ s ih => exact (mul_pos (reserve_pos hk) (ih (by omega))).trans_le (F_room hq hk hs)

#print axioms F_deriv
#print axioms F_pos
end
end Comb.CritKL
