import SideClass
import Factor

/-! Summing over both shores turns the two square-root weights into
the powers appearing in the factorial ratio. -/
namespace Comb
open Finset
noncomputable section
set_option autoImplicit false

variable {Q : Type} [Fintype Q]

theorem jointProd_swap (F : Q × Q → ℕ) :
    jointProd (F ∘ Prod.swap) = jointProd F :=
  (Equiv.prodComm Q Q).prod_comp (fun z => Real.sqrt (F z) ^ F z)

theorem jointProd_square (F : Q × Q → ℕ) :
    jointProd F * jointProd F = ∏ t, (F t : ℝ) ^ F t := by
  unfold jointProd
  rw [← pow_two, ← prod_pow]
  apply prod_congr rfl
  intro t _
  rw [← pow_mul, Nat.mul_comm, pow_mul, Real.sq_sqrt (Nat.cast_nonneg _)]

theorem two_side_arithmetic {a b T : ℕ}
    (ha : 2 * a ≤ T) (hb : 2 * b ≤ T)
    {u v J X Y q : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hj : 0 ≤ J)
    (hq : 0 ≤ q)
    (h1 : u * J ≤ Real.sqrt q ^ (T - 2*a) * X)
    (h2 : v * J ≤ Real.sqrt q ^ (T - 2*b) * Y) :
    q ^ (a+b) * (u*v) * (J*J) ≤ q ^ T * (X * Y) := by
  have e : Real.sqrt q ^ (T - 2*a) * Real.sqrt q ^ (T - 2*b) =
      q ^ (T - (a+b)) := by
    rw [← pow_add, show T-2*a+(T-2*b)=2*(T-(a+b)) by omega,
        pow_mul, Real.sq_sqrt hq]
  calc
    _ = q ^ (a+b) * (u * J * (v * J)) := by ring
    _ ≤ q ^ (a+b) * ((Real.sqrt q ^ (T - 2*a) * X) *
        (Real.sqrt q ^ (T - 2*b) * Y)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (mul_nonneg hv hj)
        ((mul_nonneg hu hj).trans h1)) (pow_nonneg hq _)
    _ = q ^ T * (X * Y) := by
      rw [mul_mul_mul_comm _ X _ Y, e, ← mul_assoc, ← pow_add,
          Nat.add_sub_of_le (show a+b ≤ T by omega)]

variable {V U : Type} [Fintype V] [Fintype U] [DecidableEq V] [DecidableEq U]
  [AddCommGroup Q] [DecidableEq Q]
  (S : V → Type) (D : U → Type)
  [∀ i, Fintype (S i)] [∀ i, Fintype (D i)]
  [∀ i, DecidableEq (S i)] [∀ i, DecidableEq (D i)]

omit [DecidableEq V] [∀ i, DecidableEq (S i)] in
theorem twice_card_le (ht : ∀ i, 2 ≤ Fintype.card (S i)) :
    2 * Fintype.card V ≤ Fintype.card (Sigma S) := by
  rw [Fintype.card_sigma, mul_comm, ← card_univ]
  exact (sum_const_nat (s := univ) (f := fun _ : V => 2) (m := 2)
    (fun _ _ => rfl)).symm.le.trans (sum_le_sum fun i _ => ht i)

theorem two_side (x g : V → Q) (y h : U → Q)
    (T : ℕ) (F : Q × Q → ℕ)
    (hl : Fintype.card (Sigma S) = T) (hr : Fintype.card (Sigma D) = T)
    (hs : ∀ i, 2 ≤ Fintype.card (S i)) (hd : ∀ i, 2 ≤ Fintype.card (D i)) :
    (Fintype.card Q : ℝ) ^ (Fintype.card V + Fintype.card U) *
      (((sideClass S x g F).card : ℝ) * (sideClass D y h (F ∘ Prod.swap)).card) *
      (∏ t, (F t : ℝ) ^ F t) ≤
      (Fintype.card Q : ℝ)^T * (massProd (start S x) * massProd (start D y)) := by
  have left := sideClass_weight S x g F hs
  have right := sideClass_weight D y h (F ∘ Prod.swap) hd
  rw [hl] at left
  rw [hr, jointProd_swap] at right
  rw [← jointProd_square F]
  have hp : 0 ≤ jointProd F := prod_nonneg fun i _ => pow_nonneg (Real.sqrt_nonneg _) _
  exact two_side_arithmetic ((twice_card_le S hs).trans_eq hl) ((twice_card_le D hd).trans_eq hr)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) hp (Nat.cast_nonneg _) left right

end
end Comb
