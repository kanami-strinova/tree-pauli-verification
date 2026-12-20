import Protocol
import Dual
import Mathlib.Data.Fintype.Pi
import Mathlib.Combinatorics.Pigeonhole

/-!
Deterministic reduction of an arbitrary gap to a bound on induced forests.
The row labels are the actual coordinates on all compatible binary indices.
For the counting argument only their ranks off the chosen vertex sets matter.
-/

namespace Comb.Critical
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false

variable {V R : Type} [DecidableEq V]

/-- An induced forest, characterized by the existence of a leaf or an
isolated vertex in each nonempty induced subgraph. -/
def Forest (N : V → Finset V) (F : Finset V) : Prop :=
  ∀ T : Finset V, T ⊆ F → T.Nonempty → ∃ i ∈ T, (T ∩ N i).card ≤ 1

abbrev Solutions (N : V → Finset V) (p : V → Axis) :=
  {x : V → ZMod 2 // Compatible N p x}

def rowCoord (N : V → Finset V) (p : V → Axis) (i : V) (x : Solutions N p) : ZMod 2 :=
  x.val i

variable [Fintype V] [Fintype R] {N : V → Finset V} {P : R → V → Axis}
    {F : R → Finset V} {B : ℕ}

/-- The rank cost is charged only on vertices outside the chosen set. -/
def OffRank (N : V → Finset V) (p : V → Axis) (F : Finset V) (B : ℕ) : Prop :=
  Module.finrank (ZMod 2) (labelSpan (rowCoord N p) Fᶜ) ≤ B

omit [DecidableEq V] [Fintype V] in
/-- Binary dependence, also for a product of row subspaces. -/
private theorem common_zero {M : Type} [AddCommGroup M] [Module (ZMod 2) M]
    [Module.Finite (ZMod 2) M] (A : V → M) (T : Finset V)
    (hlt : Module.finrank (ZMod 2) M < T.card) :
    ∃ S : Finset V, S ⊆ T ∧ S.Nonempty ∧ ∑ i ∈ S, A i = 0 := by
  by_contra! hind
  have hlin : LinearIndepOn (ZMod 2) A (T : Set V) := by
    apply linearIndepOn_iff'.mpr
    intro U f hU hsum i hi
    by_contra hfi
    let S := U.filter fun j => f j ≠ 0
    have hST : S ⊆ T := fun _ hj => hU (mem_filter.mp hj).1
    apply hind S hST ⟨i, mem_filter.mpr ⟨hi, hfi⟩⟩
    calc
      ∑ j ∈ S, A j = ∑ j ∈ U, f j • A j := by
        unfold S
        rw [sum_filter]
        refine sum_congr rfl ?_
        intro j _
        by_cases hj : f j = 0
        · simp [hj]
        · have hone : f j = 1 := (by decide : ∀ a : ZMod 2, a ≠ 0 → a = 1) _ hj
          rw [if_pos hj, hone, one_smul]
      _ = 0 := hsum
  have hli : LinearIndependent (ZMod 2) (fun i : T => A i) := hlin
  exact not_le_of_gt hlt (by rw [← Fintype.card_coe T]; exact hli.fintype_card_le_finrank)

/-- On a set larger than the total rank budget there is a nonempty mark
passing every row whose set is disjoint from it. -/
theorem missed_mark (h : ∀ r, OffRank N (P r) (F r) B)
    (T : Finset V) (hlt : Fintype.card R * B < T.card) :
    ∃ S : Finset V, S ⊆ T ∧ S.Nonempty ∧
      ∀ r, (∀ i ∈ S, i ∉ F r) → Passes N (P r) S := by
  letI (r : R) : Fintype (Solutions N (P r)) :=
    Fintype.ofInjective (fun x : Solutions N (P r) => x.val) Subtype.val_injective
  let W := fun r => labelSpan (rowCoord N (P r)) (F r)ᶜ
  let A : V → ∀ r, W r := fun i r =>
    if hi : i ∈ (F r)ᶜ then ⟨rowCoord N (P r) i, Submodule.subset_span ⟨i, hi, rfl⟩⟩
    else 0
  have hrank : Module.finrank (ZMod 2) (∀ r, W r) < T.card := by
    rw [Module.finrank_pi_fintype]
    refine lt_of_le_of_lt (sum_le_sum (fun r _ => show Module.finrank (ZMod 2) (W r) ≤ B
      from h r)) ?_
    simpa only [sum_const, card_univ, smul_eq_mul] using hlt
  obtain ⟨S, hST, hne, hS⟩ := common_zero A T hrank
  refine ⟨S, hST, hne, ?_⟩
  intro r ho x hx
  have hr := congrFun hS r
  rw [sum_apply] at hr
  have hz := congrArg (fun y : W r => y.val) hr
  simp only [Submodule.coe_sum, ZeroMemClass.coe_zero] at hz
  have he := congrFun hz (⟨x, hx⟩ : Solutions N (P r))
  rw [sum_apply] at he
  refine Eq.trans (sum_congr rfl ?_) he
  intro i hi
  simp only [A, dif_pos (mem_compl.mpr (ho i hi)), rowCoord]

/-- Membership pattern in the chosen sets. -/
def cover (F : R → Finset V) (i : V) : Finset R := univ.filter fun r => i ∈ F r

omit [Fintype V] in
@[simp] theorem mem_cover {r : R} {i : V} : r ∈ cover F i ↔ i ∈ F r := by
  simp [cover]

variable {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    {w : R → 𝕜} {ν : 𝕜}

/-- Every sufficiently large pattern class has coverage at least the gap. -/
theorem large_cover (h : ∀ r, OffRank N (P r) (F r) B)
    (hw : ∀ r, 0 ≤ w r) (ht : ∑ r, w r = 1)
    (hg : ∀ M : Finset V, M.Nonempty → ∑ r ∈ passingRows N P M, w r ≤ 1 - ν)
    (T : Finset V) (hlt : Fintype.card R * B < T.card)
    (b : Finset R) (hb : ∀ i ∈ T, cover F i = b) :
    ν ≤ ∑ r ∈ b, w r := by
  obtain ⟨S, hST, hne, hpass⟩ := missed_mark h T hlt
  have hs : bᶜ ⊆ passingRows N P S := by
    intro r hr
    apply mem_passingRows.mpr
    apply hpass r
    intro i hi hir
    exact mem_compl.mp hr (by rw [← hb i (hST hi)]; exact mem_cover.mpr hir)
  have hh := (sum_le_sum_of_subset_of_nonneg hs (fun r _ _ => hw r)).trans (hg S hne)
  have he := (sum_compl_add_sum b w).trans ht
  rwa [eq_sub_of_add_eq he, sub_le_sub_iff_left] at hh

/-- The number of vertices with coverage below the gap is bounded by the
number of row patterns times the rank budget. -/
theorem few_uncovered (h : ∀ r, OffRank N (P r) (F r) B)
    (hw : ∀ r, 0 ≤ w r) (ht : ∑ r, w r = 1)
    (hg : ∀ M : Finset V, M.Nonempty → ∑ r ∈ passingRows N P M, w r ≤ 1 - ν) :
    (univ.filter fun i => (∑ r ∈ cover F i, w r) < ν).card ≤
      2 ^ Fintype.card R * (Fintype.card R * B) := by
  let U := univ.filter fun i => (∑ r ∈ cover F i, w r) < ν
  rw [Nat.mul_comm]
  refine (card_le_mul_card_image (f := cover F) U (Fintype.card R * B) ?_).trans
    (Nat.mul_le_mul_left _ ((card_le_univ _).trans Fintype.card_finset.le))
  intro b hb
  by_contra! hlt
  have hb' := large_cover h hw ht hg _ hlt b fun _ hi => (mem_filter.mp hi).2
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hb
  exact (not_lt_of_ge hb') (mem_filter.mp hi).2

omit [Fintype V] in
theorem cover_nonneg (hw : ∀ r, 0 ≤ w r) (i : V) :
    0 ≤ ∑ r ∈ cover F i, w r := sum_nonneg fun r _ => hw r

omit [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] in
/-- Weighted double counting of the incidences. -/
theorem cover_sum (F : R → Finset V) (w : R → 𝕜) :
    (∑ i, ∑ r ∈ cover F i, w r) = ∑ r, w r * ((F r).card : 𝕜) := by
  simp only [cover, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro r _
  rw [sum_ite_mem univ (F r) (fun _ => w r), univ_inter, sum_const, nsmul_eq_mul, mul_comm]

/-- Gap versus maximum chosen-set size, with an explicit finite-size cost. -/
theorem compress (h : ∀ r, OffRank N (P r) (F r) B)
    (hw : ∀ r, 0 ≤ w r) (ht : ∑ r, w r = 1) (hν : 0 ≤ ν)
    (hg : ∀ M : Finset V, M.Nonempty → ∑ r ∈ passingRows N P M, w r ≤ 1 - ν)
    {m : 𝕜} (hm : ∀ r, ((F r).card : 𝕜) ≤ m) :
    ν * ((Fintype.card V : 𝕜) - ↑(2 ^ Fintype.card R * (Fintype.card R * B))) ≤ m := by
  let U := univ.filter fun i => (∑ r ∈ cover F i, w r) < ν
  have hbad : U.card ≤ 2 ^ Fintype.card R * (Fintype.card R * B) :=
    few_uncovered h hw ht hg
  have hgood : (Fintype.card V : 𝕜) - ↑(2 ^ Fintype.card R * (Fintype.card R * B)) ≤
      (Uᶜ.card : 𝕜) := by
    apply sub_le_iff_le_add'.mpr
    rw [← card_add_card_compl U, Nat.cast_add]
    exact add_le_add (Nat.cast_le.mpr hbad) le_rfl
  calc
    _ ≤ ν * (Uᶜ.card : 𝕜) := mul_le_mul_of_nonneg_left hgood hν
    _ = ∑ _i ∈ Uᶜ, ν := by rw [sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ i ∈ Uᶜ, ∑ r ∈ cover F i, w r := by
      exact sum_le_sum fun i hi => le_of_not_gt fun hlt =>
        mem_compl.mp hi (mem_filter.mpr ⟨mem_univ _, hlt⟩)
    _ ≤ ∑ i, ∑ r ∈ cover F i, w r :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => cover_nonneg hw i)
    _ = ∑ r, w r * ((F r).card : 𝕜) := cover_sum F w
    _ ≤ ∑ r, w r * m := sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (hm r) (hw r)
    _ = m := by rw [← sum_mul, ht, one_mul]

#print axioms missed_mark
#print axioms large_cover
#print axioms few_uncovered
#print axioms compress

end
end Comb.Critical
