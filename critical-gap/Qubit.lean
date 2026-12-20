import QGraph
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Complex.BigOperators

/-!
# One-qubit measurement amplitudes and Pauli traces

Readout bit a means eigenvalue (-1)^a. We keep the unnormalised bras
of the X and Y bases and divide the squared amplitude by their squared
norms at the end. For Y the ket has second entry i (-1)^a, hence its
bra has second entry -i (-1)^a.
-/

namespace Comb.Quantum
open Finset
open scoped ComplexConjugate
noncomputable section
set_option autoImplicit false

def sign (a : Bit) : ℂ := if a = 0 then 1 else -1

theorem bit_cases (a : Bit) : a = 0 ∨ a = 1 :=
  (by decide : ∀ a : Bit, a = 0 ∨ a = 1) a

theorem sum_bits (f : Bit → ℂ) : ∑ a, f a = f 0 + f 1 := by
  have hu : (univ : Finset Bit) = {0, 1} := by
    ext a
    simp [bit_cases a]
  rw [hu, sum_insert (by simp), sum_singleton]

@[simp] theorem sign_zero : sign 0 = 1 := if_pos rfl

theorem sign_add (a b : Bit) : sign (a + b) = sign a * sign b := by
  rcases bit_cases a with rfl | rfl <;> rcases bit_cases b with rfl | rfl <;>
    simp [sign, add_self_binary]

@[simp] theorem conj_sign (a : Bit) : conj (sign a) = sign a := by
  unfold sign
  split <;> simp

theorem sign_sum {V : Type} (s : Finset V) (f : V → Bit) :
    sign (∑ i ∈ s, f i) = ∏ i ∈ s, sign (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [sum_insert hi, prod_insert hi, sign_add, ih]

def bra (p : Axis) (a b : Bit) : ℂ :=
  match p with
  | .X => sign (a * b)
  | .Y => sign (a * b) * (if b = 0 then 1 else -Complex.I)
  | .Z => if b = a then 1 else 0

def weight : Axis → ℝ
  | .X | .Y => 2
  | .Z => 1

theorem weight_pos (p : Axis) : 0 < weight p := by
  cases p <;> norm_num [weight]

/-- The unnormalised expectation of X^x Z^y in the measured basis vector. -/
def traceBit (p : Axis) (a x y : Bit) : ℂ :=
  ∑ b, sign (b * y) * (bra p a (b + x) * conj (bra p a b))

/-- The local trace vanishes for incompatible Pauli labels.
The phase -i is needed because XZ = -iY. -/
theorem traceBit_formula (p : Axis) (a x y : Bit) :
    traceBit p a x y = match p with
      | .X => if y = 0 then 2 * sign (a * x) else 0
      | .Y => if y = x then 2 * bra .Y a x else 0
      | .Z => if x = 0 then sign (a * y) else 0 := by
  unfold traceBit
  rw [sum_bits]
  cases p <;> rcases bit_cases a with rfl | rfl <;>
    rcases bit_cases x with rfl | rfl <;> rcases bit_cases y with rfl | rfl <;>
    simp [bra, sign, add_self_binary, Complex.I_mul_I] <;> ring

theorem traceBit_sum (p : Axis) (x y : Bit) :
    ∑ a, traceBit p a x y = if x = 0 ∧ y = 0 then 2 * (weight p : ℂ) else 0 := by
  rw [sum_bits, traceBit_formula, traceBit_formula]
  cases p <;> rcases bit_cases x with rfl | rfl <;> rcases bit_cases y with rfl | rfl <;>
    simp [bra, sign, weight] <;> ring

#print axioms traceBit_formula

end
end Comb.Quantum
