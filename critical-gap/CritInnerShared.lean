import CritInner

/-!
A common random source for arbitrarily many bounded-size patches.
After numbering the rows, the entire list of passing sets is a subset
of a finite powerset. Choose one feasible distribution per such list,
then draw the product over these finitely many lists. Components with
the same list read the same random coordinate.
-/
namespace Comb.Critical.Inner
open Finset Quantum
open scoped Classical
noncomputable section
set_option autoImplicit false

abbrev Lists (k : ℕ) := Σ j : Fin (k+1), Finset (Finset (Fin j.val))

def Feasible {k : ℕ} (L : Lists k) : Prop :=
  ∃ w : Fin L.1.val → ℝ, (∀ r, 0 < w r) ∧ (∑ r, w r) = 1 ∧
    ∀ S ∈ L.2, ∑ r ∈ S, w r ≤ 1 - 3/5

abbrev Profiles (k : ℕ) := {L : Lists k // Feasible L}
abbrev Seeds (k : ℕ) := ∀ L : Profiles k, Fin L.val.1.val

variable {k : ℕ}

def mass (L : Profiles k) := Classical.choose L.property

theorem mass_info (L : Profiles k) :
    (∀ r, 0 < mass L r) ∧ (∑ r, mass L r) = 1 ∧
    ∀ S ∈ L.val.2, ∑ r ∈ S, mass L r ≤ 1 - 3/5 :=
  Classical.choose_spec L.property

def joint (x : Seeds k) : ℝ := ∏ L, mass L (x L)

theorem joint_pos (x : Seeds k) : 0 < joint x :=
  prod_pos fun L _ => (mass_info L).1 _

theorem joint_total (k : ℕ) : ∑ x : Seeds k, joint x = 1 := by
  unfold joint
  rw [← Fintype.prod_sum (fun L : Profiles k => mass L)]
  exact prod_eq_one fun L _ => (mass_info L).2.1

private theorem joint_marginal (L : Profiles k) (P : Fin L.val.1.val → Prop) :
    (∑ x : Seeds k with P (x L), joint x) = ∑ r with P r, mass L r := by
  let f := fun (T : Profiles k) (r : Fin T.val.1.val) =>
    if h : T = L then (if P (h ▸ r) then mass T r else 0) else mass T r
  have he (x : Seeds k) : (if P (x L) then joint x else 0) = ∏ T, f T (x T) := by
    by_cases hp : P (x L)
    · rw [if_pos hp]
      refine prod_congr rfl fun T _ => ?_
      by_cases ht : T = L
      · subst T; simp [f,hp]
      · simp [f,ht]
    · rw [if_neg hp]
      exact (prod_eq_zero (mem_univ L) (show f L (x L) = 0 by simp [f,hp])).symm
  rw [sum_filter]
  simp_rw [he]
  rw [← Fintype.prod_sum f, prod_eq_single L]
  · simp [f,sum_filter]
  · intro T _ ht
    simpa [f,ht] using (mass_info T).2.1
  · simp

variable {V : Type} [DecidableEq V] {G : V → Finset V} {A B : Finset V}

structure Shared (G : V → Finset V) (A : Finset V) (k : ℕ) where
  P : Seeds k → V → Axis
  off : ∀ r i, i ∉ A → P r i = .Z
  bound : ∀ M : Finset V, M.Nonempty → M ⊆ A →
    ∑ r ∈ passingRows G P M, joint r ≤ 1 - 3/5

def Shared.patch (a : Shared G A k) : Patch G A (3/5) where
  R := Seeds k
  P := a.P
  w := joint
  pos := joint_pos
  total := joint_total _
  off := a.off
  bound := a.bound

omit [DecidableEq V] in
theorem share (a : Patch G A (3/5)) (ha : Fintype.card a.R ≤ k) :
    Nonempty (Shared G A k) := by
  let n : Fin (k+1) := ⟨Fintype.card a.R, Nat.lt_succ_of_le ha⟩
  let e : Fin n.val ≃ a.R := (Fintype.equivFin a.R).symm
  let w := fun r => a.w (e r)
  let T := univ.filter fun S : Finset (Fin n.val) => (∑ r ∈ S, w r) ≤ 1 - 3/5
  let L : Profiles k := ⟨⟨n,T⟩,w, fun _ => a.pos _, (e.sum_comp a.w).trans a.total,
    fun _ h => (mem_filter.mp h).2⟩
  refine ⟨⟨fun x => a.P (e (x L)), fun _ => a.off _, ?_⟩⟩
  intro M hm hs
  let P := fun r => Passes G (a.P (e r)) M
  change (∑ x : Seeds k with P (x L), joint x) ≤ _
  rw [joint_marginal L P]
  refine (mass_info L).2.2 _ (mem_filter.mpr ⟨mem_univ _,?_⟩)
  change (∑ r with P r, w r) ≤ _
  rw [sum_filter]
  refine Eq.trans_le ?_ (a.bound M hm hs)
  rw [passingRows, sum_filter]
  exact e.sum_comp (fun r => if Passes G (a.P r) M then a.w r else 0)


omit [DecidableEq V] in
private theorem compatible_separated {p q : V → Axis} (h : Apart G B A)
    (ha : ∀ i, i ∉ A → p i = .Z) (hb : ∀ i, i ∉ B → q i = p i)
    (x : V → Bit) (hx : Compatible G p x) : Compatible G q x := by
  intro i
  by_cases hi : i ∈ B
  · have hz := hx.zero_of_z (ha i (h.dis _ hi))
    have hn : ∑ j ∈ G i, x j = 0 := by
      apply sum_eq_zero
      intro j hj
      exact hx.zero_of_z (ha _ fun h' => h.sep _ hi _ h' hj)
    cases hq : q i <;> simp [hz, hn]
  · rw [hb i hi]
    exact hx i

/-- Every piece may read the very same seed, since an error intersecting
any one piece must pass all compatible checks supported on that piece. -/
def Shared.union (a : Shared G A k) (b : Shared G B k)
    (hs : ∀ i j, j ∈ G i ↔ i ∈ G j) (h : Apart G A B) : Shared G (A ∪ B) k where
  P := fun r i => if i ∈ A then a.P r i else b.P r i
  off := by
    intro r i hi
    rw [if_neg (fun hm => hi (mem_union_left _ hm))]
    exact b.off _ _ fun hm => hi (mem_union_right _ hm)
  bound := by
    rintro M ⟨i,hi⟩ hm
    rcases mem_union.mp (hm hi) with hA | hB
    · refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ (fun r _ _ => (joint_pos r).le))
        (a.patch.restrict M ⟨i,mem_inter.mpr ⟨hi,hA⟩⟩)
      intro r hr
      refine mem_passingRows.mpr fun x hx => mem_passingRows.mp hr x
        (compatible_separated (h.symm hs) (a.off r) ?_ x hx)
      intro j hj
      split
      · rfl
      · rename_i hn
        rw [b.off _ _ hj,a.off _ _ hn]
    · refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ (fun r _ _ => (joint_pos r).le))
        (b.patch.restrict M ⟨i,mem_inter.mpr ⟨hi,hB⟩⟩)
      intro r hr
      exact mem_passingRows.mpr fun x hx => mem_passingRows.mp hr x
        (compatible_separated h (b.off r) (fun _ hj => if_neg hj) x hx)

/-- The row count depends only on the size cap for each piece. -/
def innerCap (k : ℕ) := Fintype.card (Seeds (1 + k * 2^k))

theorem joint_pieces (hs : ∀ i j, j ∈ G i ↔ i ∈ G j)
    (P : Finset (Finset V))
    (hp : ∀ B ∈ P, Nonempty (Shared G B k))
    (hd : ∀ B ∈ P, ∀ C ∈ P, B ≠ C → Apart G B C) :
    Nonempty (Shared G (P.biUnion id) k) := by
  induction P using Finset.induction_on with
  | empty =>
    simp only [biUnion_empty]
    exact ⟨⟨fun _ _ => .Z, fun _ _ _ => rfl,
      fun _ ⟨i,hi⟩ hm => (not_mem_empty i (hm hi)).elim⟩⟩
  | @insert B P hB ih =>
    have hb (C) (hc : C ∈ P) := hd B (mem_insert_self _ _) C (mem_insert_of_mem hc)
      (fun e => hB (e.symm ▸ hc))
    have h : Apart G B (P.biUnion id) := by
      constructor
      · intro i hi hu
        obtain ⟨C,hc,hi'⟩ := mem_biUnion.mp hu
        exact (hb C hc).dis _ hi hi'
      · intro i hi j hj
        obtain ⟨C,hc,hj'⟩ := mem_biUnion.mp hj
        exact (hb C hc).sep _ hi _ hj'
    obtain ⟨a⟩ := hp B (mem_insert_self _ _)
    obtain ⟨b⟩ := ih (fun C hc => hp C (mem_insert_of_mem hc))
      (fun C hc D hd' => hd C (mem_insert_of_mem hc) D (mem_insert_of_mem hd'))
    rw [biUnion_insert]
    exact ⟨a.union b hs h⟩

theorem pieces_shared (hs : ∀ i j, j ∈ G i ↔ i ∈ G j) (hl : ∀ i, i ∉ G i)
    (P : Finset (Finset V)) (hA : A = P.biUnion id)
    (hp : ∀ B ∈ P, B.card ≤ k ∧ Piece G B)
    (hd : ∀ B ∈ P, ∀ C ∈ P, B ≠ C → Apart G B C) :
    ∃ a : Patch G A (3/5), Fintype.card a.R ≤ innerCap k := by
  subst A
  have hb (B) (hB : B ∈ P) : Nonempty (Shared G B (1+k*2^k)) := by
    obtain ⟨hsz,hpiece⟩ := hp B hB
    obtain ⟨a,hc⟩ := hpiece.small hs hl
    exact share a (hc.trans (Nat.add_le_add_left
      (Nat.mul_le_mul hsz (Nat.pow_le_pow_right Nat.zero_lt_two hsz)) _))
  obtain ⟨a⟩ := joint_pieces hs P hb hd
  exact ⟨a.patch,le_rfl⟩

#print axioms pieces_shared

#print axioms joint_total
#print axioms share
end
end Comb.Critical.Inner
