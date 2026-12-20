import Mathlib.Data.Real.Sqrt
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Collision
namespace Comb
open Finset
noncomputable section
set_option autoImplicit false

variable {I Q : Type} [Fintype I] [Fintype Q] [DecidableEq Q]

def freq {D E : Type} [Fintype D] [DecidableEq E] (a : D → E) (b : E) : ℕ :=
  #{i | a i = b}

theorem freq_self {D E : Type} [Fintype D] [DecidableEq E] (a : D → E) (i : D) :
    0 < freq a (a i) :=
  card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩

theorem sum_freq {D E : Type} [Fintype D] [Fintype E] [DecidableEq E] (a : D → E) :
    ∑ b, freq a b = Fintype.card D := by
  simpa only [freq, sum_const, smul_eq_mul, Nat.mul_one, card_univ]
    using sum_fiberwise univ a (fun _ => (1 : ℕ))

def joint (a b : I → Q) := freq (fun i => (a i, b i))

theorem joint_sum (a b : I → Q) (x : Q) :
    ∑ y, joint a b (x,y) = freq a x := by
  have he (y : Q) : joint a b (x,y) =
      ((univ.filter fun i => a i = x).filter fun i => b i = y).card := by
    unfold joint freq
    congr 1
    ext
    simp
  simp_rw [he]
  simpa only [freq, sum_const, smul_eq_mul, Nat.mul_one] using
    sum_fiberwise (univ.filter fun i => a i = x) b (fun _ => (1 : ℕ))

def rowMass (F : Q × Q → ℕ) (x : Q) := ∑ y, F (x,y)
def coeff (F : Q × Q → ℕ) (x y : Q) : ℝ :=
  Real.sqrt (F (x,y)) / Real.sqrt (rowMass F x)
omit [DecidableEq Q] in
theorem coeff_pos (F : Q × Q → ℕ) (x y : Q) : 0 ≤ coeff F x y := by
  unfold coeff
  positivity

omit [DecidableEq Q] in
theorem coeff_norm (F : Q × Q → ℕ) (x : Q) :
    (∑ y, coeff F x y ^ 2) ≤ 1 := by
  simp_rw [coeff, div_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  simp_rw [div_eq_mul_inv]
  rw [← sum_mul, ← Nat.cast_sum, ← div_eq_mul_inv]
  change (rowMass F x : ℝ) / rowMass F x ≤ 1
  by_cases he : (rowMass F x : ℝ) = 0
  · simp [he]
  · exact (div_self he).le

def massProd (a : I → Q) : ℝ := ∏ i, Real.sqrt (freq a (a i))

def jointProd (F : Q × Q → ℕ) : ℝ := ∏ t, Real.sqrt (F t) ^ (F t)

theorem coeff_identity (a b : I → Q) (F : Q × Q → ℕ) (h : joint a b = F) :
    (∏ i, coeff F (a i) (b i)) * massProd a = jointProd F := by
  unfold massProd
  rw [← prod_mul_distrib]
  have hr (x : Q) : rowMass F x = freq a x := by rw [← h]; exact joint_sum a b x
  have hc (i : I) : coeff F (a i) (b i) * Real.sqrt (freq a (a i)) =
      Real.sqrt (F (a i,b i)) := by
    unfold coeff
    rw [hr, div_mul_cancel₀]
    exact (Real.sqrt_pos.mpr (by exact_mod_cast freq_self a i)).ne'
  simp_rw [hc]
  rw [← prod_fiberwise univ (fun i => (a i,b i))]
  apply prod_congr rfl
  intro t _
  have eq : #{i | (a i, b i) = t} = F t := congrFun h t
  calc
    _ = ∏ _i ∈ univ.filter (fun i => (a i, b i) = t), Real.sqrt (F t) := by
      exact prod_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]
    _ = _ := by rw [prod_const, eq]

end
end Comb
