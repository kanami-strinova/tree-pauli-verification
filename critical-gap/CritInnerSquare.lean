import CritInnerLeaf
import Mathlib.Data.Fintype.Powerset

/-!
A six-row certificate for the four-cycle, checked by reduction in the
kernel. Two explicit compatible indices in each row suffice for the test.
-/
namespace Comb.Critical.Inner
open Finset Quantum Axis
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

def square : Fin 4 → Finset (Fin 4)
  | 0 => {1,3}
  | 1 => {0,2}
  | 2 => {1,3}
  | 3 => {0,2}

def squareP : Fin 6 → Fin 4 → Axis
  | 0, i => if i = 0 ∨ i = 2 then X else Y
  | 1, i => if i = 0 ∨ i = 2 then X else Z
  | 2, i => if i = 0 ∨ i = 2 then Y else X
  | 3, i => if i = 0 ∨ i = 1 then Y else Z
  | 4, i => if i = 0 ∨ i = 2 then Z else X
  | 5, i => if i = 0 ∨ i = 1 then Z else Y

private def checks : Fin 6 → Bool → Finset (Fin 4)
  | 0, b => if b then {0,2} else {0,1,3}
  | 1, b => if b then {0} else {2}
  | 2, b => if b then {0,1,2} else {1,3}
  | 3, _ => {0,1}
  | 4, b => if b then {1} else {3}
  | 5, _ => {2,3}

private theorem square_checks : ∀ r b, Compatible square (squareP r) (ind (checks r b)) := by
  have h : ∀ r b i, let x := ind (checks r b)
      if squareP r i = X then (∑ j ∈ square i, x j) = 0
      else if squareP r i = Y then (∑ j ∈ square i, x j) = x i
      else x i = 0 := by decide
  intro r b i
  specialize h r b i
  cases hp : squareP r i <;> simpa [hp] using h

private def surviving (M : Finset (Fin 4)) : Finset (Fin 6) :=
  univ.filter fun r => ∀ b, ∑ i ∈ M, ind (checks r b) i = 0

private theorem enumerate_square :
    ∀ M : Finset (Fin 4), M.Nonempty → (surviving M).card ≤ 2 := by
  decide

theorem square_count (M : Finset (Fin 4)) (hm : M.Nonempty) :
    (passingRows square squareP M).card ≤ 2 := by
  refine (card_le_card ?_).trans (enumerate_square M hm)
  intro r hr
  exact mem_filter.mpr ⟨mem_univ _, fun b => mem_passingRows.mp hr _ (square_checks r b)⟩

def squarePatch : Patch square univ (2/3) where
  R := Fin 6
  P := squareP
  w := fun _ => 1/6
  pos := fun _ => by norm_num
  total := by norm_num
  off := by simp
  bound := by
    intro M hm _
    rw [sum_const, nsmul_eq_mul]
    have hh := Nat.cast_le (α:=ℝ) |>.mpr (square_count M hm)
    norm_num only [Nat.cast_ofNat] at hh
    linarith

theorem square_balanced : Balanced squarePatch := by
  have hz : ∀ i : Fin 4, (univ.filter fun r => squareP r i = .Z).card = 2 := by decide
  intro i _
  change (∑ r with squareP r i = .Z, (1:ℝ)/6) = 1/3
  rw [sum_const, nsmul_eq_mul, hz]
  norm_num

#print axioms square_count
#print axioms square_balanced

end
end Comb.Critical.Inner
