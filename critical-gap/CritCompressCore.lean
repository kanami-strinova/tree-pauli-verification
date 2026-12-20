import CritCompressPeel

/-!
From an induced-core rank bound to the finite-size verification inequality.
Only the remaining graph property is a hypothesis. Neither the bound nor
the choice of the rank budget may depend on the measurements or weights.
-/

namespace Comb.Critical
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false

variable {V X : Type} [DecidableEq V] [Fintype V] [Fintype X]
    {N : V → Finset V} {A : V → X → ZMod 2} {C : Finset V}
    {B D K : ℕ}

/-- A uniform bound on subspaces with a common binary diagonal. Only
induced cores of size at least n^(3/4) and with bounded coordinate
multiplicity need to be checked. -/
def CoreRank (N : V → Finset V) (B : ℕ) : Prop :=
  ∀ (C : Finset V) (z : C → ZMod 2) (W : Submodule (ZMod 2) (C → ZMod 2)),
    Fintype.card V ^ 3 ≤ C.card ^ 4 →
    (∀ i ∈ C, 2 ≤ (C ∩ N i).card) →
    (∀ i : C, ∀ x ∈ W, (∑ j ∈ (C ∩ N i).subtype (· ∈ C), x j) = z i * x i) →
    (∀ i : C, coord W i ≠ 0) →
    (∀ φ, (univ.filter fun i : C => coord W i = φ).card ^ 2 ≤ Fintype.card V) →
    Module.finrank (ZMod 2) W ≤ B

/-- The cost of frequent labels plus the larger of the small-core and
large-core costs. All arithmetic is integral. -/
def rowBudget (n B : ℕ) : ℕ := n.sqrt + max (n ^ 3).sqrt.sqrt B

/-- A small core is handled directly. A large one is sent to the dual
space, preserving its rank and all coordinate relations. -/
theorem CoreRank.label_bound (h : CoreRank N B)
    (hmin : ∀ i ∈ C, 2 ≤ (C ∩ N i).card)
    (he : KernelEq N C A) (hn : ∀ i ∈ C, A i ≠ 0)
    (hm : ∀ a, (C.filter fun i => A i = a).card ≤ (Fintype.card V).sqrt) :
    Module.finrank (ZMod 2) (labelSpan A C) ≤ max (Fintype.card V ^ 3).sqrt.sqrt B := by
  rcases le_total (Fintype.card V ^ 3) (C.card ^ 4) with hbig | hsmall
  · refine le_max_of_le_right ?_
    obtain ⟨z, hz⟩ := dualSpace_diagonal A C N he
    rw [← dualSpace_finrank]
    exact h C z _ hbig hmin hz
      (fun i hi => hn i i.property ((dualSpace_coord_zero_iff A C i).mp hi))
      (dualSpace_mult A C _ fun a => Nat.le_sqrt'.mp (hm a))
  · refine le_max_of_le_left ((labelRank_le_card A C).trans ?_)
    rw [Nat.le_sqrt', Nat.le_sqrt', ← Nat.pow_mul]
    exact hsmall

/-- The complement of the peeled forest consists of core vertices and
zeros. In particular its label span has no additional generators. -/
theorem rank_off_forest (A : V → X → ZMod 2) (C : Finset V) :
    Module.finrank (ZMod 2) (labelSpan A (live A \ C)ᶜ) ≤
      Module.finrank (ZMod 2) (labelSpan A C) := by
  apply Submodule.finrank_mono
  apply Submodule.span_le.mpr
  rintro _ ⟨i, hi, rfl⟩
  by_cases hc : i ∈ C
  · exact Submodule.subset_span ⟨i, hc, rfl⟩
  have he : A i = 0 := by
    by_contra! hn
    exact mem_compl.mp hi (mem_sdiff.mpr ⟨mem_live.mpr hn, hc⟩)
  rw [he]
  exact Submodule.zero_mem _

omit [DecidableEq V] in
/-- All repeated-label eliminations together cost at most floor(sqrt n). -/
theorem frequent_cost (T : Finset V) :
    T.card / ((Fintype.card V).sqrt + 1) ≤ (Fintype.card V).sqrt := by
  rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul (Nat.succ_pos _)]
  exact (card_le_univ T).trans_lt (Nat.lt_succ_sqrt _)

/-- A single setting admits an induced forest and a low-rank complement. -/
theorem CoreRank.row (h : CoreRank N B) (hs : ∀ i j, j ∈ N i ↔ i ∈ N j)
    (p : V → Axis) :
    ∃ F : Finset V, Forest N F ∧ OffRank N p F (rowBudget (Fintype.card V) B) := by
  letI : Fintype (Solutions N p) :=
    Fintype.ofInjective (fun x : Solutions N p => x.val) Subtype.val_injective
  obtain ⟨A', he, hm, hr⟩ := project_frequent (rowCoord_kernel N p) (Fintype.card V).sqrt
  obtain ⟨C, hc, hmin, hker, hf⟩ := peel_forest hs (fun _ hi => mem_live.mp hi) he
  have hbound := h.label_bound hmin hker (fun _ hi => mem_live.mp (hc hi))
    (fun a => (card_le_card (filter_subset_filter _ hc)).trans (hm a))
  refine ⟨live A' \ C, hf, (hr _).trans ?_⟩
  rw [rowBudget, Nat.add_comm _ (max _ B)]
  exact Nat.add_le_add ((rank_off_forest A' C).trans hbound) (frequent_cost _)

variable {R : Type} [Fintype R] {P : R → V → Axis}
    {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    {w : R → 𝕜} {ν m : 𝕜}

/-- Deterministic finite-size upper bound, for arbitrary nonnegative row
weights, including protocols chosen after observing the entire graph. -/
theorem compress_core (h : CoreRank N B) (hs : ∀ i j, j ∈ N i ↔ i ∈ N j)
    (hw : ∀ r, 0 ≤ w r) (ht : ∑ r, w r = 1) (hν : 0 ≤ ν)
    (hg : ∀ M : Finset V, M.Nonempty → ∑ r ∈ passingRows N P M, w r ≤ 1 - ν)
    (hm : ∀ F : Finset V, Forest N F → (F.card : 𝕜) ≤ m) :
    ν * ((Fintype.card V : 𝕜) -
      ↑(2 ^ Fintype.card R * (Fintype.card R * rowBudget (Fintype.card V) B))) ≤ m := by
  choose F hf hr using fun r => h.row hs (P r)
  exact compress hr hw ht hν hg fun r => hm (F r) (hf r)

#print axioms CoreRank.label_bound
#print axioms CoreRank.row
#print axioms compress_core

end
end Comb.Critical
