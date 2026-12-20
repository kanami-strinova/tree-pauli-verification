import CritInnerLeaf

/-!
Forests and all leaf extensions of a balanced seed. Each extension uses
two branches, hence the row count is at most 2^|A| for a forest.
-/
namespace Comb.Critical.Inner
open Finset Quantum
open scoped Classical
noncomputable section
set_option autoImplicit false

variable {V : Type} [DecidableEq V] {G : V → Finset V} {A B : Finset V} {v : V}

def Ready (G : V → Finset V) (A : Finset V) : Prop :=
  ∃ a : Patch G A (2/3), Balanced a ∧ Fintype.card a.R ≤ 2^A.card

omit [DecidableEq V] in
theorem ready_empty (G : V → Finset V) : Ready G ∅ := by
  let a : Patch G ∅ (2/3) := {
    R := Unit
    P := fun _ _ => .Z
    w := fun _ => 1
    pos := fun _ => zero_lt_one
    total := by simp
    off := by simp
    bound := by
      rintro M ⟨i,hi⟩ hs
      exact (not_mem_empty i (hs hi)).elim }
  exact ⟨a, by simp [Balanced], by simp [a]⟩

def single (G : V → Finset V) (v : V) : Patch G {v} (2/3) where
  R := Bool
  P := fun b i => if b then parityRow G {v} i else .Z
  w := fun b => if b then 2/3 else 1/3
  pos := by rintro (_|_) <;> norm_num
  total := by norm_num [Fintype.sum_bool]
  off := by rintro (_|_) i hi <;> simp [parityRow, hi]
  bound := by
    intro M hm hs
    obtain ⟨i, hi⟩ := hm
    have hv : i = v := mem_singleton.mp (hs hi)
    have hn : ¬Passes G (parityRow G {v}) M :=
      detected (Subset.refl _) (fun _ h _ _ h' => iff_of_true h h') hi (hs hi)
        fun _ _ hj => (mem_singleton.mp hj).trans hv.symm
    rw [passingRows, sum_filter, Fintype.sum_bool]
    simp only [if_true, Bool.false_eq_true, if_false, if_neg hn]
    split <;> norm_num

theorem single_balanced : Balanced (single G v) := by
  intro i hi
  change (∑ b : Bool with (if b then parityRow G {v} i else Axis.Z) = .Z,
    (if b then 2/3 else (1:ℝ)/3)) = 1/3
  rw [sum_filter, Fintype.sum_bool]
  simp [parityRow, hi]
  split <;> simp

theorem balanced_join (a : Patch G A (2/3)) (b : Patch G B (2/3))
    (ha : Balanced a) (hb : Balanced b)
    (hs : ∀ i j, j ∈ G i ↔ i ∈ G j) (hp : Apart G A B) :
    Balanced (a.join b hs hp) := by
  intro i hi
  change (∑ r : a.R × b.R with joined a b r i = .Z, a.w r.1 * b.w r.2) = 1/3
  rw [sum_filter, Fintype.sum_prod_type]
  by_cases h : i ∈ A
  · simp only [joined, if_pos h, ← ite_sum_zero, ← mul_sum, b.total, mul_one]
    rw [← sum_filter, ha i h]
  · have h' := (mem_union.mp hi).resolve_left h
    rw [sum_comm]
    simp only [joined, if_neg h, ← ite_sum_zero, ← sum_mul, a.total, one_mul]
    rw [← sum_filter, hb i h']

theorem Ready.add (ha : Ready G A) (hs : ∀ i j, j ∈ G i ↔ i ∈ G j)
    (hf : v ∉ A) (hl : v ∉ G v) (hd : (A ∩ G v).card ≤ 1) :
    Ready G (insert v A) := by
  obtain ⟨a, hbal, hsize⟩ := ha
  rcases (A ∩ G v).eq_empty_or_nonempty with he | ⟨u, hu⟩
  · have hp : Apart G {v} A := by
      refine ⟨fun i hi => (mem_singleton.mp hi).symm ▸ hf, ?_⟩
      intro i hi j hj hji
      rw [mem_singleton.mp hi] at hji
      have hm := mem_inter.mpr ⟨hj,hji⟩
      rw [he] at hm
      exact not_mem_empty _ hm
    have heq : insert v A = {v} ∪ A := by ext; simp
    rw [heq]
    refine ⟨_, balanced_join (single G v) a single_balanced hbal hs hp, ?_⟩
    change Fintype.card (Bool × a.R) ≤ _
    rw [Fintype.card_prod, Fintype.card_bool, ← heq, card_insert_of_not_mem hf,
      Nat.pow_succ']
    exact Nat.mul_le_mul_left _ hsize
  · have h : Leaf G A u v := ⟨hs,hl,hf,eq_singleton_iff_unique_mem.mpr
      ⟨hu,fun _ hj => card_le_one_iff.mp hd hj hu⟩⟩
    refine ⟨_,extend_balanced a h hbal,?_⟩
    change Fintype.card (a.R × Bool) ≤ _
    rw [Fintype.card_prod, Fintype.card_bool, card_insert_of_not_mem hf, Nat.pow_succ]
    exact Nat.mul_le_mul_right _ hsize

/-- Every induced intermediate set admits deletion outside the seed. -/
def Grows (G : V → Finset V) (B A : Finset V) : Prop :=
  B ⊆ A ∧ ∀ T : Finset V, B ⊆ T → T ⊆ A → T ≠ B →
    ∃ i ∈ T \ B, (T ∩ G i).card ≤ 1

theorem Ready.grow (hb : Ready G B) (hs : ∀ i j, j ∈ G i ↔ i ∈ G j)
    (hl : ∀ i, i ∉ G i) (hg : Grows G B A) : Ready G A := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases he : A = B
    · exact he.symm ▸ hb
    obtain ⟨i, hi, hd⟩ := hg.2 A hg.1 Subset.rfl he
    obtain ⟨hi,hn⟩ := mem_sdiff.mp hi
    have hs' : Grows G B (A.erase i) :=
      ⟨fun j hj => mem_erase.mpr ⟨fun e => hn (e ▸ hj),hg.1 hj⟩,
        fun T hT ht => hg.2 T hT (ht.trans (erase_subset _ _))⟩
    have ha := ih _ (erase_ssubset hi) hs'
    simpa only [insert_erase hi] using ha.add hs (not_mem_erase i A) (hl i)
      ((card_le_card (inter_subset_inter (erase_subset _ _) Subset.rfl)).trans hd)

theorem forest_ready (hs : ∀ i j, j ∈ G i ↔ i ∈ G j) (hl : ∀ i, i ∉ G i)
    (hf : Forest G A) : Ready G A := by
  refine (ready_empty G).grow hs hl ⟨empty_subset _, ?_⟩
  intro T _ ht hne
  rw [sdiff_empty]
  exact hf T ht (nonempty_iff_ne_empty.mpr hne)

#print axioms Ready.grow
#print axioms forest_ready

end
end Comb.Critical.Inner
