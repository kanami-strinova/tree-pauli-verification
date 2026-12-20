import CritStars
namespace Comb.Critical
open Finset Filter Quantum
open scoped Classical Topology
noncomputable section
set_option autoImplicit false


variable {V : Type} [DecidableEq V] {G : V → Finset V}
  {U W M : Finset V} {p : ℝ}

structure Draw (G : V → Finset V) (U W : Finset V) (p : ℝ) where
  R : Type
  [fin : Fintype R]
  w : R → ℝ
  C : R → Finset V
  pos : ∀ r, 0 < w r
  total : ∑ r, w r = 1
  stars : ∀ r, Stars G U W (C r)
  marginal : ∀ i ∈ U, ∑ r with i ∈ C r, w r = p
  spread : ∀ M : Finset V, M.Nonempty → M ⊆ W →
    (∃ i ∈ M, (partners G U M i).card ≤ 1) ∨
    ∑ r with (∀ i ∈ M, ∃ c ∈ C r, c ∈ G i), w r ≤ p

attribute [instance] Draw.fin
variable (a : Draw G U W p)

def Draw.row (r : a.R) : V → Axis := parityRow G (a.C r ∪ W)
def Draw.loss (M : Finset V) := ∑ r ∈ passingRows G a.row M, a.w r
def Draw.onRows (i : V) := univ.filter fun r => i ∈ a.C r

theorem Draw.mass {i : V} (hi : i ∈ U) : ∑ r ∈ a.onRows i, a.w r = p :=
  a.marginal i hi

theorem Draw.avoid {T : Finset a.R}
    (h : ∀ r ∈ T, ¬ Passes G (a.row r) M) :
    a.loss M + (∑ r ∈ T, a.w r) ≤ 1 := by
  have hd : Disjoint (passingRows G a.row M) T :=
    disjoint_left.mpr (fun r hr ht => h r ht (mem_passingRows.mp hr))
  rw [loss, ← sum_union hd, ← a.total]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => (a.pos _).le

theorem Draw.gain_one (hm : M.Nonempty) (hu : M ⊆ U) :
    a.loss M + p ≤ 1 := by
  obtain ⟨i, hi⟩ := hm
  have h : a.loss M + (∑ r ∈ a.onRows i, a.w r) ≤ 1 :=
    a.avoid fun r hr hp => (a.stars r).centre hu hp i hi (mem_filter.mp hr).2
  rwa [a.mass (hu hi)] at h

theorem Draw.gain_two (hu : M ⊆ U)
    {c i j : V} (hc : c ∈ W) (hi : i ∈ M) (hj : j ∈ M)
    (hi' : i ∈ G c) (hj' : j ∈ G c) (hne : j ≠ i) :
    a.loss M + (p+p) ≤ 1 := by
  have hd : Disjoint (a.onRows i) (a.onRows j) := by
    refine disjoint_left.mpr fun r h₁ h₂ => ?_
    exact hne ((a.stars r).sep _ hc _ (mem_filter.mp h₁).2 hi' _ (mem_filter.mp h₂).2 hj')
  have h : a.loss M + (∑ r ∈ a.onRows i ∪ a.onRows j, a.w r) ≤ 1 := by
    apply a.avoid
    intro r hr hp
    rcases mem_union.mp hr with h₁ | h₂
    · exact (a.stars r).centre hu hp i hi (mem_filter.mp h₁).2
    · exact (a.stars r).centre hu hp j hj (mem_filter.mp h₂).2
  rwa [sum_union hd, a.mass (hu hi), a.mass (hu hj)] at h

theorem Draw.covered (T : Finset V) (ht : T ⊆ U)
    (h : ∀ r, Passes G (a.row r) M → ∃ c ∈ T, c ∈ a.C r) :
    a.loss M ≤ T.card * p := by
  calc
    _ ≤ ∑ r ∈ passingRows G a.row M, ∑ i ∈ T, if i ∈ a.C r then a.w r else 0 := by
      apply sum_le_sum
      intro r hr
      obtain ⟨c, hc, hc'⟩ := h r (mem_passingRows.mp hr)
      rw [← sum_filter]
      exact single_le_sum (f := fun _ : V => a.w r) (fun _ _ => (a.pos _).le)
        (mem_filter.mpr ⟨hc, hc'⟩)
    _ = ∑ i ∈ T, ∑ r ∈ passingRows G a.row M with i ∈ a.C r, a.w r := by
      rw [sum_comm]; simp_rw [sum_filter]
    _ ≤ ∑ _i ∈ T, p := by
      refine sum_le_sum fun i hi => ?_
      refine le_trans ?_ (a.mass (ht hi)).le
      exact sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (subset_univ _))
        fun _ _ _ => (a.pos _).le
    _ = T.card * p := by rw [sum_const, nsmul_eq_mul]

theorem Draw.mixed {i : V} {d : ℕ} (hd : (G i).card ≤ d)
    (hi : i ∈ M) (hw : i ∈ W) (hp : 0 ≤ p) : a.loss M ≤ d*p := by
  refine (a.covered (U ∩ G i) inter_subset_left ?_).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
      ((card_le_card inter_subset_right).trans hd)) hp)
  intro r h
  obtain ⟨c, hc, he⟩ := (a.stars r).touch hw hi h
  exact ⟨c, mem_inter.mpr ⟨(a.stars r).sub hc, he⟩, hc⟩

theorem Draw.pure (hm : M.Nonempty) (hw : M ⊆ W) (hp : 0 ≤ p) :
    a.loss M ≤ p := by
  rcases a.spread M hm hw with ⟨i, hi, hcard⟩ | ht
  · refine (a.covered (partners G U M i) (filter_subset _ _) (fun r h =>
      (a.stars r).partner hw h i hi)).trans ?_
    exact mul_le_of_le_one_left hp (by exact_mod_cast hcard)
  · refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => (a.pos _).le)) ht
    intro r hr
    exact mem_filter.mpr ⟨mem_univ _, fun i hi =>
      (a.stars r).touch (hw hi) hi (mem_passingRows (P := a.row) (r := r) |>.mp hr)⟩

theorem pure_pair (a : Draw G U W p) (b : Draw G W U p)
    (hm : M.Nonempty) (hu : M ⊆ U) (hp : 0 ≤ p) :
    a.loss M + b.loss M ≤ 1-p := by
  by_cases he : (passingRows G b.row M).Nonempty
  · obtain ⟨r, hr⟩ := he
    obtain ⟨i, hi⟩ := hm
    obtain ⟨c, hc, _⟩ := (b.stars r).partner hu (mem_passingRows (P := b.row) (r := r) |>.mp hr) i hi
    obtain ⟨hc, hc', j, hj, hn, hj'⟩ := mem_filter.mp hc
    have h := a.gain_two hu hc hi hj (((b.stars r).sym _ _).mp hc') hj' hn
    linarith [b.pure ⟨i, hi⟩ hu hp]
  · have h : b.loss M = 0 := by rw [Draw.loss, not_nonempty_iff_eq_empty.mp he, sum_empty]
    linarith [a.gain_one hm hu]

variable (b : Draw G W U p) {d : ℕ}

theorem pair_loss (hd : ∀ i, (G i).card ≤ d) (hp : 0 ≤ p)
    (hp' : (2*d+1)*p ≤ 1) (hm : M.Nonempty) (hu : M ⊆ U ∪ W) :
    a.loss M + b.loss M ≤ 1-p := by
  by_cases h : M ⊆ U
  · exact pure_pair a b hm h hp
  by_cases h' : M ⊆ W
  · rw [add_comm]; exact pure_pair b a hm h' hp
  obtain ⟨i, hi, hi'⟩ := not_subset.mp h
  obtain ⟨j, hj, hj'⟩ := not_subset.mp h'
  have ha := a.mixed (hd i) hi ((mem_union.mp (hu hi)).resolve_left hi') hp
  have hb := b.mixed (hd j) hj ((mem_union.mp (hu hj)).resolve_right hj') hp
  linarith

def pairRow (r : a.R ⊕ b.R) : V → Axis := Sum.elim a.row b.row r
def pairW (r : a.R ⊕ b.R) : ℝ := Sum.elim a.w b.w r / 2

theorem pair_total : ∑ r, pairW a b r = 1 := by
  rw [Fintype.sum_sum_type]
  norm_num [pairW, ← sum_div, Draw.total]

theorem averaged_loss (M : Finset V) :
    ∑ r ∈ passingRows G (pairRow a b) M, pairW a b r = (a.loss M + b.loss M)/2 := by
  simp only [passingRows, Draw.loss, sum_filter]
  rw [Fintype.sum_sum_type]
  simp [pairRow, pairW, add_div, sum_div, ite_div]

def outerPatch (hd : ∀ i, (G i).card ≤ d) (hp : 0 ≤ p)
    (hp' : (2*d+1)*p ≤ 1) (q : ℝ) (hq : q ≤ (1+p)/2) : Patch G (U ∪ W) q where
  R := a.R ⊕ b.R
  w := pairW a b
  P := pairRow a b
  pos := by
    rintro (r | r)
    · exact div_pos (a.pos r) (by norm_num)
    · exact div_pos (b.pos r) (by norm_num)
  total := pair_total a b
  off := by
    rintro (r | r) i hi
    · exact if_pos (fun h => hi ((union_subset_union (a.stars r).sub (Subset.refl W)) h))
    · have hh : b.C r ∪ U ⊆ U ∪ W := by
        rw [union_comm U W]
        exact union_subset_union (b.stars r).sub (Subset.refl _)
      exact if_pos (fun h => hi (hh h))
  bound := by
    intro M hm hu
    rw [averaged_loss]
    linarith [pair_loss a b hd hp hp' hm hu]

#print axioms pure_pair
#print axioms pair_loss
#print axioms outerPatch

end
end Comb.Critical

