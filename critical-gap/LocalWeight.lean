import Mathlib.Data.Real.Sqrt
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi

/-!
# Weighted labelings subject to a local sum constraint

Two ports absorb the prescribed sum with total weight at most one. Each
additional port costs at most the square root of the alphabet size.
For independent local constraints these bounds multiply.
-/

namespace Comb

open Finset

set_option autoImplicit false

variable {Q : Type*} [Fintype Q]

/-- Cauchy–Schwarz against the constant function bounds a free port. -/
theorem weight_sum_le_sqrt (w : Q → ℝ) (hw : (∑ b, w b ^ 2) ≤ 1) :
    (∑ b, w b) ≤ Real.sqrt (Fintype.card Q) := by
  apply Real.le_sqrt_of_sq_le
  have h := sum_mul_sq_le_sq_mul_sq univ (fun _ : Q => (1 : ℝ)) w
  simp only [one_mul, one_pow, sum_const, card_univ, nsmul_eq_mul, mul_one] at h
  exact h.trans (mul_le_of_le_one_right (Nat.cast_nonneg _) hw)

variable [AddCommGroup Q]

/-- The second label is determined by the first. Since subtraction from
`g` permutes the alphabet, both sequences have the same squared norm. -/
theorem weight_pair_le_one (w : Q → ℝ) (hw : (∑ b, w b ^ 2) ≤ 1) (g : Q) :
    (∑ b, w b * w (g - b)) ≤ 1 := by
  have h := sum_mul_sq_le_sq_mul_sq univ w (fun b => w (g - b))
  have hp : (∑ b, w (g - b) ^ 2) = ∑ b, w b ^ 2 :=
    (Equiv.subLeft g).sum_comp (fun b => w b ^ 2)
  rw [hp, ← pow_two] at h
  exact le_of_sq_le_sq (h.trans (pow_le_pow_left₀
    (sum_nonneg (fun _ _ => sq_nonneg _)) hw 2)) zero_le_one

variable [DecidableEq Q]

private noncomputable def localFin (w : Q → ℝ) (n : ℕ) (g : Q) : ℝ :=
  ∑ y : Fin n → Q with ∑ i, y i = g, ∏ i, w (y i)

private theorem localFin_one (w : Q → ℝ) (g : Q) : localFin w 1 g = w g := by
  unfold localFin
  rw [sum_filter, ← (Equiv.funUnique (Fin 1) Q).symm.sum_comp]
  simp only [Fin.sum_univ_one, Fin.prod_univ_one]
  exact Fintype.sum_ite_eq' g w

private theorem localFin_succ (w : Q → ℝ) (n : ℕ) (g : Q) :
    localFin w (n + 1) g = ∑ b, w b * localFin w n (g - b) := by
  unfold localFin
  rw [sum_filter, ← (Fin.consEquiv (fun _ : Fin (n + 1) => Q)).sum_comp,
    Fintype.sum_prod_type]
  refine sum_congr rfl (fun b _ => ?_)
  rw [sum_filter, mul_sum]
  refine sum_congr rfl (fun y _ => ?_)
  rw [Fin.sum_univ_succ, Fin.prod_univ_succ]
  simp only [Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ, mul_ite_zero,
    eq_sub_iff_add_eq']

private theorem localFin_bound (w : Q → ℝ) (h0 : ∀ b, 0 ≤ w b)
    (hw : (∑ b, w b ^ 2) ≤ 1) (n : ℕ) (hn : 2 ≤ n) (g : Q) :
    localFin w n g ≤ Real.sqrt (Fintype.card Q) ^ (n - 2) := by
  induction n, hn using Nat.le_induction generalizing g with
  | base =>
    rw [localFin_succ w 1, Nat.sub_self, pow_zero]
    simp only [localFin_one]
    exact weight_pair_le_one w hw g
  | succ n hn ih =>
    rw [localFin_succ, show n + 1 - 2 = n - 2 + 1 by omega, pow_succ']
    calc
      _ ≤ ∑ b, w b * Real.sqrt (Fintype.card Q) ^ (n - 2) :=
        sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (ih (g - b)) (h0 b)
      _ ≤ _ := by
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right (weight_sum_le_sqrt w hw)
          (pow_nonneg (Real.sqrt_nonneg _) _)

/-- A vertex of degree `t ≥ 2` contributes at most `(√q)^(t-2)` when the
sum of its incident labels is prescribed. -/
theorem local_weight (I : Type*) [Fintype I] [DecidableEq I]
    (w : Q → ℝ) (g : Q) (ht : 2 ≤ Fintype.card I)
    (h0 : ∀ b, 0 ≤ w b) (hw : (∑ b, w b ^ 2) ≤ 1) :
    (∑ y : I → Q with ∑ i, y i = g, ∏ i, w (y i)) ≤
      Real.sqrt (Fintype.card Q) ^ (Fintype.card I - 2) := by
  refine le_trans ?_ (localFin_bound w h0 hw (Fintype.card I) ht g)
  apply le_of_eq
  let e := Fintype.equivFin I
  unfold localFin
  rw [sum_filter, sum_filter, ← (e.symm.arrowCongr (Equiv.refl Q)).sum_comp]
  refine sum_congr rfl (fun y _ => ?_)
  simp only [Equiv.arrowCongr_apply, Equiv.symm_symm, Equiv.refl_apply, Function.comp_apply]
  rw [e.sum_comp y, e.prod_comp (fun i => w (y i))]

/-- Independent local constraints factor into a product of local sums. -/
theorem global_weight_eq_prod {V : Type*} [Fintype V] [DecidableEq V]
    (S : V → Type*) [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
    (w : V → Q → ℝ) (g : V → Q) :
    (∑ y : (∀ i, S i → Q) with ∀ i, ∑ j, y i j = g i, ∏ i, ∏ j, w i (y i j)) =
      ∏ i, ∑ z : S i → Q with ∑ j, z j = g i, ∏ j, w i (z j) := by
  simp only [sum_filter]
  rw [Fintype.prod_sum]
  refine sum_congr rfl (fun y _ => ?_)
  rw [Fintype.prod_ite_zero]

/-- Multiplying the individual bounds saves two free ports per vertex. -/
theorem global_weight {V : Type*} [Fintype V] [DecidableEq V]
    (S : V → Type*) [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
    (w : V → Q → ℝ) (g : V → Q) (ht : ∀ i, 2 ≤ Fintype.card (S i))
    (h0 : ∀ i b, 0 ≤ w i b) (hw : ∀ i, (∑ b, w i b ^ 2) ≤ 1) :
    (∑ y : (∀ i, S i → Q) with ∀ i, ∑ j, y i j = g i, ∏ i, ∏ j, w i (y i j)) ≤
      Real.sqrt (Fintype.card Q) ^ ((∑ i, Fintype.card (S i)) - 2 * Fintype.card V) := by
  rw [global_weight_eq_prod]
  calc
    _ ≤ ∏ i, Real.sqrt (Fintype.card Q) ^ (Fintype.card (S i) - 2) := by
      apply prod_le_prod
      · exact fun i _ => sum_nonneg fun _ _ => prod_nonneg fun _ _ => h0 i _
      · exact fun i _ => local_weight (S i) (w i) (g i) (ht i) (h0 i) (hw i)
    _ = _ := by
      rw [prod_pow_eq_pow_sum, sum_tsub_distrib univ (fun i _ => ht i),
        sum_const_nat (m := 2) (fun _ _ => rfl), card_univ, mul_comm]

end Comb
