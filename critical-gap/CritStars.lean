import CritPatch
namespace Comb.Critical
open Finset Filter Quantum
open scoped Classical Topology
noncomputable section
set_option autoImplicit false


variable {V : Type} [DecidableEq V] {G : V → Finset V} {A C U W M : Finset V}

def ind (A : Finset V) (i : V) : Bit := if i ∈ A then 1 else 0

def parityRow (G : V → Finset V) (A : Finset V) (i : V) :=
  if i ∉ A then Axis.Z else if ∑ j ∈ G i, ind A j = 0 then Axis.X else Axis.Y

/-- The test can read the parity of any union of active components. -/
theorem component (hsub : C ⊆ A)
    (hclosed : ∀ i ∈ A, ∀ j ∈ G i, j ∈ A → (i ∈ C ↔ j ∈ C)) :
    Compatible G (parityRow G A) (ind C) := by
  intro i
  by_cases hi : i ∈ A
  · rw [parityRow, if_neg (not_not.mpr hi)]
    by_cases hc : i ∈ C
    · have he : ∑ j ∈ G i, ind C j = ∑ j ∈ G i, ind A j := by
        refine sum_congr rfl fun j hj => ?_
        by_cases ha : j ∈ A
        · simp [ind, ha, (hclosed _ hi _ hj ha).mp hc]
        · simp [ind, ha, show j ∉ C from fun h => ha (hsub h)]
      split_ifs
      · rename_i hz; exact he.trans hz
      · rename_i hn
        exact he.trans (((bit_cases _).resolve_left hn).trans (by simp [ind, hc]))
    · have hz : ∑ j ∈ G i, ind C j = 0 := by
        refine sum_eq_zero fun j hj => if_neg (fun h => hc ((hclosed _ hi _ hj (hsub h)).mpr h))
      split_ifs
      · exact hz
      · exact hz.trans (if_neg hc).symm
  · rw [parityRow, if_pos hi]
    exact if_neg fun h => hi (hsub h)

theorem detected (hsub : C ⊆ A)
    (hclosed : ∀ i ∈ A, ∀ j ∈ G i, j ∈ A → (i ∈ C ↔ j ∈ C))
    {x : V} (hxm : x ∈ M) (hxc : x ∈ C) (hunique : ∀ y ∈ M, y ∈ C → y = x) :
    ¬ Passes G (parityRow G A) M := by
  intro hp
  have h := hp _ (component hsub hclosed)
  rw [sum_eq_single_of_mem (f := ind C) x hxm (fun y hy hn => if_neg fun hc => hn (hunique y hy hc))] at h
  simp [ind, hxc] at h

/-- The centre distribution need not be independent between faraway sites. -/
structure Shores (G : V → Finset V) (U W : Finset V) : Prop where
  sym : ∀ i j, j ∈ G i ↔ i ∈ G j
  dis : ∀ i ∈ U, i ∉ W
  source : ∀ i ∈ U, ∀ j ∈ U, j ∉ G i
  sink : ∀ i ∈ W, ∀ j ∈ W, j ∉ G i

structure Stars (G : V → Finset V) (U W C : Finset V)  : Prop extends Shores G U W where
  sub : C ⊆ U
  sep : ∀ i ∈ W, ∀ c ∈ C, c ∈ G i → ∀ c' ∈ C, c' ∈ G i → c' = c

def star (G : V → Finset V) (W : Finset V) (c : V) := insert c (G c ∩ W)

variable (h : Stars G U W C)
include h

theorem Stars.block {c : V} (hc : c ∈ C) :
    star G W c ⊆ C ∪ W ∧
    ∀ i ∈ C ∪ W, ∀ j ∈ G i, j ∈ C ∪ W → (i ∈ star G W c ↔ j ∈ star G W c) := by
  have step : ∀ i ∈ star G W c, ∀ j ∈ G i, j ∈ C ∪ W → j ∈ star G W c := by
    intro i hi j hj ha
    rcases mem_insert.mp hi with rfl | hh
    · exact mem_insert_of_mem (mem_inter.mpr ⟨hj, (mem_union.mp ha).resolve_left
        fun hj' => h.source _ (h.sub hc) _ (h.sub hj') hj⟩)
    · obtain ⟨hi', hw⟩ := mem_inter.mp hh
      have hj' := (mem_union.mp ha).resolve_right fun hj' => h.sink _ hw _ hj' hj
      exact mem_insert.mpr (Or.inl (h.sep _ hw _ hc ((h.sym _ _).mp hi') _ hj' hj))
  refine ⟨?_, fun i hi j hj ha =>
    ⟨fun h' => step _ h' _ hj ha, fun h' => step _ h' _ ((h.sym _ _).mp hj) hi⟩⟩
  intro i hi
  rcases mem_insert.mp hi with rfl | hh
  · exact mem_union_left _ hc
  · exact mem_union_right _ (mem_inter.mp hh).2

theorem Stars.touch {i : V} (hi : i ∈ W) (hm : i ∈ M)
    (hp : Passes G (parityRow G (C ∪ W)) M) : ∃ c ∈ C, c ∈ G i := by
  by_contra! hn
  have hnone (j) (hj : j ∈ C ∪ W) : j ∉ G i :=
    (mem_union.mp hj).elim (hn j) (h.sink _ hi j)
  have he : ∀ x ∈ C ∪ W, ∀ y ∈ G x, y ∈ C ∪ W → (x ∈ ({i}:Finset V) ↔ y ∈ ({i}:Finset V)) := by
    intro x hx y hy ha
    simp only [mem_singleton]
    constructor
    · rintro rfl; exact (hnone _ ha hy).elim
    · rintro rfl; exact (hnone _ hx ((h.sym _ _).mp hy)).elim
  exact detected (singleton_subset_iff.mpr (mem_union_right _ hi)) he hm
    (mem_singleton_self _) (fun _ _ => mem_singleton.mp) hp


theorem Stars.centre (hm : M ⊆ U) (hp : Passes G (parityRow G (C ∪ W)) M)
    (c : V) (hc : c ∈ M) : c ∉ C := by
  intro hc'
  obtain ⟨hs, he⟩ := h.block hc'
  refine detected hs he hc (mem_insert_self _ _) ?_ hp
  intro y hy hy'
  exact (mem_insert.mp hy').resolve_right fun h' => h.dis _ (hm hy) (mem_inter.mp h').2

def partners (G : V → Finset V) (U M : Finset V) (i : V) :=
  U.filter fun c => c ∈ G i ∧ ∃ j ∈ M, j ≠ i ∧ j ∈ G c

theorem Stars.partner (hm : M ⊆ W) (hp : Passes G (parityRow G (C ∪ W)) M)
    (i : V) (hi : i ∈ M) : ∃ c ∈ partners G U M i, c ∈ C := by
  obtain ⟨c, hc, he⟩ := h.touch (hm hi) hi hp
  refine ⟨c, mem_filter.mpr ⟨h.sub hc, he, ?_⟩, hc⟩
  obtain ⟨hs, hx⟩ := h.block hc
  by_contra! hn
  refine detected hs hx hi (mem_insert_of_mem
    (mem_inter.mpr ⟨(h.sym _ _).mp he, hm hi⟩)) ?_ hp
  intro y hy hy'
  rcases mem_insert.mp hy' with rfl | h'
  · exact (h.dis _ (h.sub hc) (hm hy)).elim
  · exact Classical.byContradiction fun hne => hn _ hy hne (mem_inter.mp h').1

end
end Comb.Critical

