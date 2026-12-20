import CritCompress
import Mathlib.Data.Nat.Sqrt

/-!
Deterministic row reduction. Projecting out one frequent label costs at
most one rank on *every* restriction. The surviving nonzero labels obey
the same equations, allowing leaf removal after all projections.
-/

namespace Comb.Critical
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false

variable {V X : Type} [DecidableEq V] {N : V → Finset V}
    {A : V → X → ZMod 2} {U : Finset V}

def KernelEq (N : V → Finset V) (U : Finset V) (A : V → X → ZMod 2) : Prop :=
  ∀ i ∈ U, (∑ j ∈ U ∩ N i, A j) = 0 ∨ (∑ j ∈ U ∩ N i, A j) = A i

private theorem peel_erase (hs : ∀ i j, j ∈ N i ↔ i ∈ N j)
    (hn : ∀ i ∈ U, A i ≠ 0) (he : KernelEq N U A)
    {i : V} (hi : i ∈ U) (hle : (U ∩ N i).card ≤ 1) :
    KernelEq N (U.erase i) A := by
  intro j hj
  have hjU := (mem_erase.mp hj).2
  have h := he j hjU
  rw [erase_inter]
  by_cases hij : i ∈ U ∩ N j
  · have hm : j ∈ U ∩ N i :=
      mem_inter.mpr ⟨hjU, (hs i j).mpr (mem_inter.mp hij).2⟩
    have hsng : U ∩ N i = {j} :=
      eq_singleton_iff_unique_mem.mpr ⟨hm, fun _ hk => card_le_one_iff.mp hle hk hm⟩
    have hi' := he i hi
    rw [hsng, sum_singleton] at hi'
    have ha := hi'.resolve_left (hn j hjU)
    have hz : A j + A j = 0 := funext fun x => add_self_binary (A j x)
    rw [← sum_erase_add _ A hij, ← ha] at h
    rcases h with h | h
    · exact Or.inr (add_right_cancel (h.trans hz.symm))
    · exact Or.inl (add_right_cancel (h.trans (zero_add (A j)).symm))
  · rw [erase_eq_of_not_mem hij]
    exact h

/-- Peeling returns a core satisfying a common binary diagonal equation.
Every subset of the discarded vertices has a first discarded vertex. -/
theorem peel_forest (hs : ∀ i j, j ∈ N i ↔ i ∈ N j)
    (hn : ∀ i ∈ U, A i ≠ 0) (he : KernelEq N U A) :
    ∃ C : Finset V, C ⊆ U ∧ (∀ i ∈ C, 2 ≤ (C ∩ N i).card) ∧
      KernelEq N C A ∧ Forest N (U \ C) := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    by_cases h : ∀ i ∈ U, 2 ≤ (U ∩ N i).card
    · refine ⟨U, Subset.rfl, h, he, ?_⟩
      intro T ht hne
      obtain ⟨i, hi⟩ := hne
      exact ((mem_sdiff.mp (ht hi)).2 (mem_sdiff.mp (ht hi)).1).elim
    simp only [not_forall, not_le] at h
    obtain ⟨i, hi, hsmall⟩ := h
    have hle : (U ∩ N i).card ≤ 1 := by omega
    obtain ⟨C, hc, hmin, hker, hf⟩ :=
      ih (U.erase i) (erase_ssubset hi) (fun j hj => hn j (mem_erase.mp hj).2)
        (peel_erase hs hn he hi hle)
    refine ⟨C, hc.trans (erase_subset _ _), hmin, hker, ?_⟩
    intro T hT hne
    by_cases hm : i ∈ T
    · exact ⟨i, hm, (card_le_card (inter_subset_inter (hT.trans sdiff_subset)
        Subset.rfl)).trans hle⟩
    refine hf T ?_ hne
    intro j hj
    obtain ⟨hjU, hjC⟩ := mem_sdiff.mp (hT hj)
    exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨fun h => hm (h ▸ hj), hjU⟩, hjC⟩

variable [Fintype V]

def live (A : V → X → ZMod 2) : Finset V := univ.filter fun i => A i ≠ 0

omit [DecidableEq V] in
@[simp] theorem mem_live {i : V} : i ∈ live A ↔ A i ≠ 0 := by simp [live]

private theorem trim_sum (A : V → X → ZMod 2) (T : Finset V) :
    ∑ j ∈ live A ∩ T, A j = ∑ j ∈ T, A j := by
  apply sum_subset inter_subset_right
  intro j hj hj'
  by_contra h
  exact hj' (mem_inter.mpr ⟨mem_live.mpr h, hj⟩)

/-- Before peeling, every surviving coordinate obeys its row equation. -/
theorem rowCoord_kernel (N : V → Finset V) (p : V → Axis) :
    KernelEq N (live (rowCoord N p)) (rowCoord N p) := by
  intro i hi
  rw [trim_sum]
  cases hp : p i with
  | X =>
    left
    funext x
    rw [sum_apply]
    simpa only [hp] using x.property i
  | Y =>
    right
    funext x
    rw [sum_apply]
    simpa only [hp] using x.property i
  | Z => exact (mem_live.mp hi (funext fun x => x.property.zero_of_z hp)).elim

/-- Simultaneous linear projection never introduces a new live vertex and
preserves the equations on those which remain live. -/
theorem KernelEq.project (he : KernelEq N (live A) A)
    (f : (X → ZMod 2) →ₗ[ZMod 2] (X → ZMod 2)) :
    KernelEq N (live (f ∘ A)) (f ∘ A) := by
  intro i hi
  have hi' : i ∈ live A :=
    mem_live.mpr fun e => mem_live.mp hi (by rw [Function.comp_apply, e, map_zero])
  have h := he i hi'
  rw [trim_sum] at h ⊢
  simp only [Function.comp_apply, ← map_sum]
  rcases h with h | h
  · exact Or.inl (by rw [h, map_zero])
  · exact Or.inr (by rw [h])

/-- Projection along a nonzero binary label. -/
def removeLabel (a : X → ZMod 2) (x : X) :
    (X → ZMod 2) →ₗ[ZMod 2] (X → ZMod 2) :=
  LinearMap.id - (LinearMap.proj x).smulRight a

theorem removeLabel_apply (a b : X → ZMod 2) (x : X) :
    removeLabel a x b = b - b x • a := rfl

variable [Fintype X]

omit [DecidableEq V] [Fintype V] in
/-- The same one-dimensional rank cost works for every vertex set, which
will let us choose the final forest after removing the frequent labels. -/
theorem rank_removeLabel (a : X → ZMod 2) (ha : a ≠ 0) (x : X)
    (T : Finset V) :
    Module.finrank (ZMod 2) (labelSpan A T) ≤
      Module.finrank (ZMod 2) (labelSpan (removeLabel a x ∘ A) T) + 1 := by
  let L := labelSpan (removeLabel a x ∘ A) T
  let H := Submodule.span (ZMod 2) ({a} : Set (X → ZMod 2))
  have hs : labelSpan A T ≤ L ⊔ H := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, hi, rfl⟩
    exact Submodule.mem_sup.mpr ⟨(removeLabel a x ∘ A) i,
      Submodule.subset_span ⟨i, hi, rfl⟩, A i x • a,
      Submodule.mem_span_singleton.mpr ⟨_, rfl⟩, sub_add_cancel (A i) _⟩
  refine (Submodule.finrank_mono hs).trans ?_
  have hr := Submodule.finrank_sup_add_finrank_inf_eq L H
  have hh : Module.finrank (ZMod 2) H = 1 := finrank_span_singleton ha
  change Module.finrank (ZMod 2) ↥(L ⊔ H) ≤ Module.finrank (ZMod 2) L + 1
  omega

omit [DecidableEq V] [Fintype V] [Fintype X] in
theorem labelRank_le_card (A : V → X → ZMod 2) (T : Finset V) :
    Module.finrank (ZMod 2) (labelSpan A T) ≤ T.card := by
  unfold labelSpan
  rw [Set.image_eq_range, ← Fintype.card_coe T]
  exact finrank_range_le_card _

private theorem removeLabel_size {a : X → ZMod 2} {x : X} (hx : a x = 1) :
    (live (removeLabel a x ∘ A)).card + ((live A).filter fun i => A i = a).card ≤
      (live A).card := by
  let H := (live A).filter fun i => A i = a
  have hs : live (removeLabel a x ∘ A) ⊆ live A \ H := by
    intro i hi
    have hn := mem_live.mp hi
    apply mem_sdiff.mpr
    constructor
    · exact mem_live.mpr fun e => hn (by rw [Function.comp_apply, e, map_zero])
    · intro hm
      exact hn (by rw [Function.comp_apply, (mem_filter.mp hm).2, removeLabel_apply, hx,
        one_smul, sub_self])
  exact (Nat.add_le_add_right (card_le_card hs) H.card).trans
    (card_sdiff_add_card_eq_card (filter_subset _ _)).le

/-- Repeatedly eliminate any nonzero label occurring more than `t` times.
The output rank comparison holds simultaneously for every restriction. -/
theorem project_frequent (he : KernelEq N (live A) A) (t : ℕ) :
    ∃ A' : V → X → ZMod 2, KernelEq N (live A') A' ∧
      (∀ a, ((live A').filter fun i => A' i = a).card ≤ t) ∧
      ∀ T : Finset V, Module.finrank (ZMod 2) (labelSpan A T) ≤
        Module.finrank (ZMod 2) (labelSpan A' T) + (live A).card / (t + 1) := by
  generalize hU : live A = U
  induction U using Finset.strongInductionOn generalizing A with
  | _ U ih =>
    subst U
    by_cases hm : ∀ a, ((live A).filter fun i => A i = a).card ≤ t
    · exact ⟨A, he, hm, fun T => Nat.le_add_right _ _⟩
    push_neg at hm
    obtain ⟨a, ha⟩ := hm
    obtain ⟨i, hi⟩ := card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) ha)
    have hn : a ≠ 0 := by
      rw [← (mem_filter.mp hi).2]
      exact mem_live.mp (mem_filter.mp hi).1
    have hex : ∃ x, a x ≠ 0 := by
      by_contra! h
      exact hn (funext h)
    obtain ⟨x, hx⟩ := hex
    have hx1 : a x = 1 := (by decide : ∀ b : ZMod 2, b ≠ 0 → b = 1) _ hx
    let A' := removeLabel a x ∘ A
    have hsize : (live A').card + (t + 1) ≤ (live A).card :=
      (Nat.add_le_add_left ha _).trans (removeLabel_size hx1)
    have hlt : live A' ⊂ live A := by
      refine ssubset_iff_of_subset ?_ |>.mpr ?_
      · intro j hj
        exact mem_live.mpr fun e => mem_live.mp hj
          (by unfold A'; rw [Function.comp_apply, e, map_zero])
      · exact ⟨i, (mem_filter.mp hi).1, fun h => mem_live.mp h
          (by unfold A'; rw [Function.comp_apply, (mem_filter.mp hi).2,
            removeLabel_apply, hx1, one_smul, sub_self])⟩
    obtain ⟨A'', he'', hm'', hr⟩ := ih _ hlt (he.project (removeLabel a x)) rfl
    have hb : (live A').card / (t + 1) + 1 ≤ (live A).card / (t + 1) := by
      rw [Nat.le_div_iff_mul_le (Nat.succ_pos _), Nat.add_mul, one_mul]
      exact (Nat.add_le_add_right (Nat.div_mul_le_self _ _) _).trans hsize
    refine ⟨A'', he'', hm'', ?_⟩
    intro T
    have h1 := rank_removeLabel (A := A) a hn x T
    have h2 := hr T
    unfold A' at hb h2
    omega

#print axioms peel_forest
#print axioms rowCoord_kernel
#print axioms project_frequent

end
end Comb.Critical
