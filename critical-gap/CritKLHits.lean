import CritKLMoments

/-!
# Marking occupied rows and columns

Multiplication by a used-row indicator differs before and after applying
the matching operator by precisely the operator restricted to that row.
Two marked positions may coincide, in which case their weight is counted once.
-/

namespace Comb.CritKL

open Finset Real
set_option autoImplicit false
noncomputable section

variable {k : ℕ}

def usedR (i : Fin k) (X : Rect k) : ℝ := if i ∈ X.1 then 0 else 1
def usedC (j : Fin k) (X : Rect k) : ℝ := if j ∈ X.2 then 0 else 1
def rowQ (q : Table k) (i : Fin k) : Table k := fun a => if a.1 = i then q a else 0
def colQ (q : Table k) (j : Fin k) : Table k := fun a => if a.2 = j then q a else 0

theorem op_hit_row (q : Table k) (i : Fin k) (f : Rect k → ℝ) (X : Rect k) :
    op q (fun Y => usedR i Y * f Y) X =
      usedR i X * op q f X + op (rowQ q i) f X := by
  simp only [op, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun a ha => ?_
  have h := (mem_product.mp ha).1
  by_cases he : a.1 = i
  · subst i
    simp [rowQ, usedR, cut, h]
  · have h' := Ne.symm he
    simp [rowQ, usedR, cut, he, h', mul_left_comm]

theorem op_hit_col (q : Table k) (j : Fin k) (f : Rect k → ℝ) (X : Rect k) :
    op q (fun Y => usedC j Y * f Y) X =
      usedC j X * op q f X + op (colQ q j) f X := by
  simp only [op, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun a ha => ?_
  have h := (mem_product.mp ha).2
  by_cases he : a.2 = j
  · subst j
    simp [colQ, usedC, cut, h]
  · have h' := Ne.symm he
    simp [colQ, usedC, cut, he, h', mul_left_comm]

private theorem W_hit (q r : Table k) (h : Rect k → ℝ)
    (hh : ∀ f : Rect k → ℝ, ∀ X,
      op q (fun Y => h Y * f Y) X = h X * op q f X + op r f X)
    (s : ℕ) (f : Rect k → ℝ) (X : Rect k) :
    W q s (fun Y => h Y * f Y) X =
      h X * W q s f X + s * W q (s-1) (op r f) X := by
  induction s generalizing f with
  | zero => simp [W]
  | succ s ih =>
    rw [W_right, W_right _ _ f, Nat.add_sub_cancel]
    rw [funext (hh f)]
    rw [W_add, ih, op_comm r q]
    cases s with
    | zero => simp [W]
    | succ s =>
      rw [Nat.add_sub_cancel, ← W_right q s (op r f)]
      push_cast
      ring

theorem W_usedR (q : Table k) (i : Fin k) (s : ℕ) (f : Rect k → ℝ) :
    W q s (fun Y => usedR i Y * f Y) (full k) =
      s * W q (s-1) (op (rowQ q i) f) (full k) := by
  simpa [usedR, full] using W_hit q _ (usedR i) (op_hit_row q i) s f (full k)

theorem W_usedC (q : Table k) (j : Fin k) (s : ℕ) (f : Rect k → ℝ) :
    W q s (fun Y => usedC j Y * f Y) (full k) =
      s * W q (s-1) (op (colQ q j) f) (full k) := by
  simpa [usedC, full] using W_hit q _ (usedC j) (op_hit_col q j) s f (full k)

theorem W_sum {α : Type*} (q : Table k) (s : ℕ) (u : Finset α)
    (f : α → Rect k → ℝ) (X : Rect k) :
    W q s (fun Y => ∑ a ∈ u, f a Y) X = ∑ a ∈ u, W q s (f a) X := by
  induction s generalizing X with
  | zero => rfl
  | succ s ih =>
    simp only [W_left, op, ih, mul_sum]
    rw [sum_comm]

theorem G_used {p : Table k} (hp : Balanced p) (hk : 0 < k) (X : Rect k) :
    G p X = ∑ a : Fin k × Fin k, delta p a * (usedR a.1 X * usedC a.2 X) := by
  have hu := uniform_balanced hk
  have hr (i : Fin k) : ∑ j, delta p (i,j) = 0 := by
    simp [delta, sum_sub_distrib, hp.row, hu.row]
  have hc (j : Fin k) : ∑ i, delta p (i,j) = 0 := by
    simp [delta, sum_sub_distrib, hp.col, hu.col]
  have H (i : Fin k) : ∑ j ∈ X.2ᶜ, delta p (i,j) = -(∑ j ∈ X.2, delta p (i,j)) := by
    have h := sum_add_sum_compl X.2 (fun j => delta p (i,j))
    rw [hr] at h
    linarith
  have H' (j : Fin k) : ∑ i ∈ X.1ᶜ, delta p (i,j) = -(∑ i ∈ X.1, delta p (i,j)) := by
    have h := sum_add_sum_compl X.1 (fun i => delta p (i,j))
    rw [hc] at h
    linarith
  calc
    _ = ∑ a ∈ X.1ᶜ ×ˢ X.2ᶜ, delta p a := by
      rw [G, sum_product, sum_product]
      simp_rw [H, sum_neg_distrib]
      rw [sum_comm, sum_comm (s := X.1ᶜ)]
      simp_rw [H', sum_neg_distrib, neg_neg]
    _ = _ := by
      rw [← sum_filter_of_ne (s := univ) (p := fun a : Fin k × Fin k =>
        a ∈ X.1ᶜ ×ˢ X.2ᶜ) (f := fun a => delta p a * (usedR a.1 X * usedC a.2 X))]
      · simp only [filter_mem_eq_inter, univ_inter]
        refine sum_congr rfl fun a ha => ?_
        simp only [mem_product, mem_compl] at ha
        simp [usedR,usedC,ha.1,ha.2]
      · intro a _ ha
        simp only [mem_product, mem_compl]
        constructor
        · intro h
          exact ha (by simp [usedR,h])
        · intro h
          exact ha (by simp [usedC,h])

def diagonal (p q : Table k) (X : Rect k) :=
  ∑ a ∈ X.1 ×ˢ X.2, delta p a * q a

def cross (p q : Table k) (X : Rect k) :=
  ∑ a : Fin k × Fin k, delta p a * op (colQ q a.2) (op (rowQ q a.1) (fun _ => 1)) X

theorem W_marked_pair (q : Table k) (s : ℕ) (a : Fin k × Fin k) :
    W q (s + 1) (fun X => usedR a.1 X * usedC a.2 X) (full k) =
      ((s : ℝ) + 1) * (W q s (op (colQ (rowQ q a.1) a.2) (fun _ => 1)) (full k) +
        s * W q (s-1) (op (colQ q a.2) (op (rowQ q a.1) (fun _ => 1))) (full k)) := by
  rw [W_usedR, Nat.add_sub_cancel, Nat.cast_succ]
  have h (X : Rect k) : op (rowQ q a.1) (usedC a.2) X =
      usedC a.2 X * op (rowQ q a.1) (fun _ => 1) X +
        op (colQ (rowQ q a.1) a.2) (fun _ => 1) X := by
    simpa only [mul_one] using op_hit_col (rowQ q a.1) a.2 (fun _ => 1) X
  rw [funext h, W_add, W_usedC, add_comm ((s : ℝ) * _)]

theorem W_G_split {p : Table k} (hp : Balanced p) (hk : 0 < k) (q : Table k) (s : ℕ) :
    W q (s+1) (G p) (full k) =
      ((s : ℝ) + 1) * (W q s (diagonal p q) (full k) +
        s * W q (s-1) (cross p q) (full k)) := by
  have hd (X : Rect k) : diagonal p q X =
      ∑ a : Fin k × Fin k, delta p a * op (colQ (rowQ q a.1) a.2) (fun _ => 1) X := by
    simp only [diagonal, op_one, mul_sum]
    rw [sum_comm (s := univ)]
    refine sum_congr rfl fun b _ => ?_
    rw [sum_eq_single b]
    · simp [colQ,rowQ]
    · intro a _ ha
      by_cases h : b.2 = a.2
      · have h' : b.1 ≠ a.1 := fun he => ha (Prod.ext he h).symm
        simp [colQ,rowQ,h,h']
      · simp [colQ,h]
    · simp
  conv_lhs => rw [funext (G_used hp hk)]
  rw [funext hd]
  unfold cross
  simp only [W_sum, W_mul, W_marked_pair, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun a _ => by ring

end
end Comb.CritKL
