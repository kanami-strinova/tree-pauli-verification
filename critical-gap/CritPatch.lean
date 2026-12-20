import CritModel

namespace Comb.Critical
open Finset Filter Quantum
open scoped Classical Topology
noncomputable section
set_option autoImplicit false


variable {V : Type} [DecidableEq V] {G : V → Finset V}
  {A B : Finset V} {q : ℝ}

/-- A protocol supported on a region. The ambient graph is unchanged. -/
structure Patch (G : V → Finset V) (A : Finset V) (q : ℝ) where
  R : Type
  [fin : Fintype R]
  P : R → V → Axis
  w : R → ℝ
  pos : ∀ r, 0 < w r
  total : ∑ r, w r = 1
  off : ∀ r i, i ∉ A → P r i = .Z
  bound : ∀ M : Finset V, M.Nonempty → M ⊆ A →
    ∑ r ∈ passingRows G P M, w r ≤ 1 - q

attribute [instance] Patch.fin

theorem Patch.restrict (a : Patch G A q) (M : Finset V) (hm : (M ∩ A).Nonempty) :
    ∑ r ∈ passingRows G a.P M, a.w r ≤ 1 - q := by
  refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ (fun r _ _ => (a.pos r).le))
    (a.bound _ hm inter_subset_right)
  intro r hr
  refine mem_passingRows.mpr fun x hx => ?_
  rw [← mem_passingRows.mp hr x hx]
  exact sum_subset inter_subset_left fun i hi hn =>
    hx.zero_of_z (a.off _ _ fun h => hn (mem_inter.mpr ⟨hi, h⟩))

structure Apart (G : V → Finset V) (A B : Finset V) : Prop where
  dis : ∀ i ∈ A, i ∉ B
  sep : ∀ i ∈ A, ∀ j ∈ B, j ∉ G i

omit [DecidableEq V] in
theorem Apart.symm (hs : ∀ i j, j ∈ G i ↔ i ∈ G j) (h : Apart G A B) : Apart G B A :=
  ⟨fun _ hi hj => h.dis _ hj hi, fun _ hi _ hj hn => h.sep _ hj _ hi ((hs _ _).mp hn)⟩

omit [DecidableEq V] in
private theorem compatible_join {p p' : V → Axis} (h : Apart G B A)
    (ha : ∀ i, i ∉ A → p i = .Z) (hb : ∀ i, i ∉ B → p' i = p i) (x : V → Bit)
    (hx : Compatible G p x) : Compatible G p' x := by
  intro i
  by_cases hi : i ∈ B
  · have hz := hx.zero_of_z (ha i fun h' => h.dis i hi h')
    have hn : ∑ j ∈ G i, x j = 0 := by
      apply sum_eq_zero
      intro j hj
      exact hx.zero_of_z (ha _ fun h' => h.sep _ hi _ h' hj)
    cases hp : p' i <;> simp [hz, hn]
  · rw [hb i hi]
    exact hx i

variable (a : Patch G A q) (b : Patch G B q)

def joined (r : a.R × b.R) (i : V) : Axis := if i ∈ A then a.P r.1 i else b.P r.2 i

theorem join_bound (hs : ∀ i j, j ∈ G i ↔ i ∈ G j) (h : Apart G A B)
    (M : Finset V) (hm : (M ∩ (A ∪ B)).Nonempty) :
    ∑ r ∈ passingRows G (joined a b) M, a.w r.1 * b.w r.2 ≤ 1 - q := by
  obtain ⟨i, hi⟩ := hm
  obtain ⟨hi, hi'⟩ := mem_inter.mp hi
  have hn (r : a.R × b.R) : 0 ≤ a.w r.1 * b.w r.2 := (mul_pos (a.pos _) (b.pos _)).le
  rcases mem_union.mp hi' with hA | hB
  · refine (sum_le_sum_of_subset_of_nonneg (t := passingRows G a.P M ×ˢ univ)
      ?_ (fun r _ _ => hn r)).trans ?_
    · intro r hr
      refine mem_product.mpr ⟨mem_passingRows.mpr fun x hx => mem_passingRows.mp hr x
        (compatible_join (h.symm hs) (a.off r.1) ?_ x hx), mem_univ _⟩
      intro j hj
      unfold joined
      split
      · rfl
      · rename_i hn'
        rw [a.off _ _ hn', b.off _ _ hj]
    · rw [sum_product]
      simp_rw [← mul_sum, b.total, mul_one]
      exact a.restrict M ⟨i, mem_inter.mpr ⟨hi, hA⟩⟩
  · refine (sum_le_sum_of_subset_of_nonneg (t := univ ×ˢ passingRows G b.P M)
      ?_ (fun r _ _ => hn r)).trans ?_
    · intro r hr
      refine mem_product.mpr ⟨mem_univ _, mem_passingRows.mpr fun x hx => mem_passingRows.mp hr x
        (compatible_join h (b.off r.2) ?_ x hx)⟩
      intro j hj
      exact if_neg hj
    · rw [sum_product]
      simp_rw [← mul_sum, ← sum_mul, a.total, one_mul]
      exact b.restrict M ⟨i, mem_inter.mpr ⟨hi, hB⟩⟩


def Patch.join (hs : ∀ i j, j ∈ G i ↔ i ∈ G j) (h : Apart G A B) :
    Patch G (A ∪ B) q where
  R := a.R × b.R
  P := joined a b
  w := fun r => a.w r.1 * b.w r.2
  pos := fun _ => mul_pos (a.pos _) (b.pos _)
  total := by
    rw [Fintype.sum_prod_type]
    simp_rw [← mul_sum, b.total, mul_one, a.total]
  off := by
    intro r i hi
    rw [joined, if_neg (fun hh => hi (mem_union_left _ hh))]
    exact b.off _ _ fun hh => hi (mem_union_right _ hh)
  bound := fun M hm hu =>
    join_bound a b hs h M (by rwa [inter_eq_left.mpr hu])


end
end Comb.Critical

