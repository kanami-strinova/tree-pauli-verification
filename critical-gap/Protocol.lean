import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Data.ZMod.Defs

/-!
# Rigidity and independent coordinate tests in an optimal protocol

At a vertex with a nonempty loop-free neighbourhood, the three local error
supports force equal measurement probabilities. Every nonempty set of
vertices with the same Z rows passes exactly those rows. In particular, in
any other row their coordinate tests are linearly independent over the
binary field, expressed here as the absence of a vanishing nonempty sum.

The rows, marked sets and individual neighbourhoods are finite.
The ambient vertex type need not be finite.
-/

namespace Comb

open Finset
set_option autoImplicit false

inductive Axis where
  | X | Y | Z
  deriving DecidableEq

variable {V R : Type*}

/-- Binary stabilizer index compatible with a single Pauli setting. -/
def Compatible (N : V → Finset V) (p : V → Axis) (x : V → ZMod 2) : Prop :=
  ∀ i, match p i with
    | .X => ∑ j ∈ N i, x j = 0
    | .Y => ∑ j ∈ N i, x j = x i
    | .Z => x i = 0

/-- A marked error passes if every compatible index has even marked parity. -/
def Passes (N : V → Finset V) (p : V → Axis) (M : Finset V) : Prop :=
  ∀ x, Compatible N p x → ∑ j ∈ M, x j = 0

theorem add_self_binary (a : ZMod 2) : a + a = 0 := by
  exact (by decide : ∀ b : ZMod 2, b + b = 0) a

theorem Compatible.zero_of_z {N : V → Finset V} {p : V → Axis}
    {x : V → ZMod 2} (hx : Compatible N p x) {i : V} (hi : p i = .Z) :
    x i = 0 := by
  simpa only [hi] using hx i

private theorem exists_nonzero_of_not_passes {N : V → Finset V} {p : V → Axis} {M : Finset V}
    (hn : ¬ Passes N p M) : ∃ x, Compatible N p x ∧ ∑ j ∈ M, x j ≠ 0 := by
  by_contra h
  exact hn fun x hx => Classical.byContradiction fun hne => h ⟨x, hx, hne⟩

variable [Fintype R]

def axisRows (P : R → V → Axis) (i : V) (a : Axis) : Finset R :=
  univ.filter fun r => P r i = a

def zRows (P : R → V → Axis) (i : V) : Finset R := axisRows P i .Z

noncomputable def passingRows (N : V → Finset V) (P : R → V → Axis)
    (M : Finset V) : Finset R := by
  classical
  exact univ.filter fun r => Passes N (P r) M

variable {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]

/-- Positive row weights in a linearly ordered field sum to one.
Each nonempty error is accepted with probability at most one third. -/
structure Optimal (N : V → Finset V) (P : R → V → Axis) (w : R → 𝕜) : Prop where
  pos : ∀ r, 0 < w r
  total : ∑ r, w r = 1
  bound : ∀ M : Finset V, M.Nonempty → ∑ r ∈ passingRows N P M, w r ≤ 1 / 3

variable {N : V → Finset V} {P : R → V → Axis} {w : R → 𝕜}

@[simp] theorem mem_axisRows {i : V} {r : R} {a : Axis} :
    r ∈ axisRows P i a ↔ P r i = a := by simp [axisRows]

@[simp] theorem mem_zRows {i : V} {r : R} :
    r ∈ zRows P i ↔ P r i = .Z := mem_axisRows

@[simp] theorem mem_passingRows {M : Finset V} {r : R} :
    r ∈ passingRows N P M ↔ Passes N (P r) M := by simp [passingRows]

theorem Optimal.bound_of_subset (h : Optimal N P w) {M : Finset V} (hm : M.Nonempty)
    {S : Finset R} (hs : S ⊆ passingRows N P M) : ∑ r ∈ S, w r ≤ 1 / 3 :=
  le_trans (sum_le_sum_of_subset_of_nonneg hs fun r _ _ => (h.pos r).le) (h.bound M hm)

/-- Positive weights exclude any extra passing row once the bound is attained. -/
theorem Optimal.saturation (h : Optimal N P w) {M : Finset V} (hm : M.Nonempty)
    {S : Finset R} (hs : S ⊆ passingRows N P M) (hw : ∑ r ∈ S, w r = 1 / 3) :
    passingRows N P M = S := by
  classical
  refine Subset.antisymm ?_ hs
  intro r hr
  by_contra hnr
  have hle := h.bound_of_subset hm (insert_subset hr hs)
  rw [sum_insert hnr, hw] at hle
  have hlt : 0 + (1 / 3 : 𝕜) < w r + 1 / 3 := add_lt_add_of_lt_of_le (h.pos r) le_rfl
  rw [zero_add] at hlt
  exact (not_lt_of_ge hle) hlt

variable [DecidableEq V]

/-- The marked sets for the three single-site Pauli errors. -/
def localError (N : V → Finset V) (i : V) : Axis → Finset V
  | .X => N i
  | .Y => insert i (N i)
  | .Z => {i}

theorem localError_nonempty {i : V} (hne : (N i).Nonempty) (a : Axis) :
    (localError N i a).Nonempty := by
  cases a with
  | X => exact hne
  | Y => exact insert_nonempty _ _
  | Z => exact singleton_nonempty _

theorem axisRows_pass {i : V} (hloop : i ∉ N i) (a : Axis) :
    axisRows P i a ⊆ passingRows N P (localError N i a) := by
  intro r hr
  have ha := mem_axisRows.mp hr
  refine mem_passingRows.mpr ?_
  intro x hx
  have hi := hx i
  cases a with
  | X => simpa only [ha] using hi
  | Y =>
    have hy : ∑ j ∈ N i, x j = x i := by simpa only [ha] using hi
    rw [localError, sum_insert hloop, hy, add_self_binary]
  | Z => rw [localError, sum_singleton, hx.zero_of_z ha]

private theorem third_of_sum {a b c : 𝕜} (h : a + (b + c) = 1)
    (ha : a ≤ 1 / 3) (hb : b ≤ 1 / 3) (hc : c ≤ 1 / 3) : a = 1 / 3 := by
  refine le_antisymm ha ?_
  apply le_of_add_le_add_right (a := (1 / 3 : 𝕜) + 1 / 3)
  calc
    (1 / 3 : 𝕜) + (1 / 3 + 1 / 3) = 1 := by norm_num
    _ = a + (b + c) := h.symm
    _ ≤ a + (1 / 3 + 1 / 3) := add_le_add le_rfl (add_le_add hb hc)

/-- All three axis weights are forced, including for unequal row weights. -/
theorem axisRows_weight (h : Optimal N P w) (i : V) (hloop : i ∉ N i)
    (hne : (N i).Nonempty) (a : Axis) : ∑ r ∈ axisRows P i a, w r = 1 / 3 := by
  let m (b : Axis) := ∑ r ∈ axisRows P i b, w r
  have hu (b : Axis) : m b ≤ 1 / 3 :=
    h.bound_of_subset (localError_nonempty hne b) (axisRows_pass hloop b)
  have ht : m .X + (m .Y + m .Z) = 1 := by
    unfold m axisRows
    rw [sum_filter, sum_filter, sum_filter, ← sum_add_distrib, ← sum_add_distrib, ← h.total]
    refine sum_congr rfl ?_
    intro r _
    cases he : P r i <;> simp
  cases a with
  | X => exact third_of_sum ht (hu .X) (hu .Y) (hu .Z)
  | Y => exact third_of_sum ((add_left_comm _ _ _).trans ht) (hu .Y) (hu .X) (hu .Z)
  | Z =>
    have ht' : m .Z + (m .X + m .Y) = 1 := by rw [add_comm, add_assoc, ht]
    exact third_of_sum ht' (hu .Z) (hu .X) (hu .Y)

theorem zRows_weight (h : Optimal N P w) (i : V) (hloop : i ∉ N i)
    (hne : (N i).Nonempty) : ∑ r ∈ zRows P i, w r = 1 / 3 :=
  axisRows_weight h i hloop hne .Z

theorem local_passingRows (h : Optimal N P w) {i : V} (hloop : i ∉ N i)
    (hne : (N i).Nonempty) (a : Axis) : passingRows N P (localError N i a) = axisRows P i a :=
  h.saturation (localError_nonempty hne a) (axisRows_pass hloop a)
    (axisRows_weight h i hloop hne a)

/-- The row pattern for a whole nonempty subset of one Z group is exact. -/
theorem group_passingRows (h : Optimal N P w) {i : V} (hloop : i ∉ N i)
    (hne : (N i).Nonempty) {M : Finset V} (hm : M.Nonempty)
    (hg : ∀ j ∈ M, zRows P j = zRows P i) : passingRows N P M = zRows P i := by
  refine h.saturation hm ?_ (zRows_weight h i hloop hne)
  intro r hr
  refine mem_passingRows.mpr ?_
  intro x hx
  refine sum_eq_zero ?_
  intro j hj
  exact hx.zero_of_z (mem_zRows.mp (by rw [hg j hj]; exact hr))

theorem group_independent (h : Optimal N P w) {i : V} (hloop : i ∉ N i)
    (hne : (N i).Nonempty) {r : R} (ha : P r i ≠ Axis.Z) {M : Finset V}
    (hm : M.Nonempty) (hg : ∀ j ∈ M, zRows P j = zRows P i) :
    ∃ x, Compatible N (P r) x ∧ ∑ j ∈ M, x j ≠ 0 := by
  apply exists_nonzero_of_not_passes
  rw [← mem_passingRows, group_passingRows h hloop hne hm hg, mem_zRows]
  exact ha

theorem active_nonzero (h : Optimal N P w) {i : V} (hloop : i ∉ N i)
    (hne : (N i).Nonempty) {r : R} (ha : P r i ≠ Axis.Z) :
    ∃ x, Compatible N (P r) x ∧ x i ≠ 0 := by
  simpa only [sum_singleton] using
    group_independent h hloop hne ha (singleton_nonempty i) (by simp)

theorem group_distinguish (h : Optimal N P w) {i : V} (hloop : i ∉ N i)
    (hne : (N i).Nonempty) {r : R} (ha : P r i ≠ Axis.Z) {j : V}
    (hij : i ≠ j) (hg : zRows P j = zRows P i) :
    ∃ x, Compatible N (P r) x ∧ x i ≠ x j := by
  obtain ⟨x, hx, hxij⟩ := group_independent h hloop hne ha
    (insert_nonempty i {j}) (by simp [hg])
  refine ⟨x, hx, fun he => hxij ?_⟩
  rw [sum_insert (by simpa using hij), sum_singleton, he, add_self_binary]

/-- Each vertex has a witness. The witness may depend on the vertex. -/
theorem local_coverage (h : Optimal N P w) (r : R) (i : V) (hloop : i ∉ N i)
    (hne : (N i).Nonempty) :
    ∃ x, Compatible N (P r) x ∧ (x i, ∑ j ∈ N i, x j) ≠ (0, 0) := by
  by_cases ha : P r i = Axis.Z
  · have hn : ¬ Passes N (P r) (localError N i .X) := by
      rw [← mem_passingRows, local_passingRows h hloop hne, mem_axisRows, ha]
      exact Axis.noConfusion
    obtain ⟨x, hx, hnx⟩ := exists_nonzero_of_not_passes hn
    exact ⟨x, hx, fun he => hnx (congrArg Prod.snd he)⟩
  · obtain ⟨x, hx, hxi⟩ := active_nonzero h hloop hne ha
    exact ⟨x, hx, fun he => hxi (congrArg Prod.fst he)⟩

#print axioms axisRows_weight
#print axioms zRows_weight
#print axioms local_passingRows
#print axioms group_passingRows
#print axioms group_independent
#print axioms active_nonzero
#print axioms group_distinguish
#print axioms local_coverage

end Comb
