import CritBridge
import CritRepair

namespace Comb.Critical
open Finset Filter Quantum
open scoped Classical Topology
noncomputable section
set_option autoImplicit false


variable {V : Type} [DecidableEq V] {G : V → Finset V} {U W M T : Finset V}
  {r d m t : ℕ}

/-- Closed balls in the original graph. -/
def ball (G : V → Finset V) (x : V) : ℕ → Finset V
  | 0 => {x}
  | n+1 => ball G x n ∪ (ball G x n).biUnion G

theorem ball_succ (G : V → Finset V) (x : V) (n : ℕ) :
    ball G x n ⊆ ball G x (n+1) := by rw [ball]; exact subset_union_left

theorem ball_mono {n m : ℕ} (h : n ≤ m) (G : V → Finset V) (x : V) :
    ball G x n ⊆ ball G x m :=
  (show Monotone (ball G x) from monotone_nat_of_le_succ (ball_succ G x)) h

theorem ball_step {i j x : V} (h : i ∈ ball G x m) (hj : j ∈ G i) :
    j ∈ ball G x (m+1) := by
  rw [ball]
  exact mem_union_right _ (mem_biUnion.mpr ⟨i,h,hj⟩)

theorem ball_size (hd : ∀ i, (G i).card = d) (x : V) (m : ℕ) :
    (ball G x m).card ≤ (1+d)^m := by
  induction m with
  | zero => simp [ball]
  | succ m ih =>
    rw [ball, pow_succ]
    refine (card_union_le _ _).trans ((Nat.add_le_add le_rfl card_biUnion_le).trans ?_)
    simp only [hd, sum_const, smul_eq_mul, mul_add, mul_one]
    exact Nat.add_le_add ih (Nat.mul_le_mul_right _ ih)

private theorem grow (hsym : ∀ i j, j ∈ G i ↔ i ∈ G j) (hm : M ⊆ W)
    (hb : ∀ i ∈ M, 1 < (partners G U M i).card)
    {x : V} (hf : Forest G ((U ∪ W) ∩ ball G x (m+1)))
    (ht : T ⊆ M) (hne : T.Nonempty) (ht' : T ⊆ ball G x m) :
    ∃ j ∈ M, j ∉ T ∧ j ∈ ball G x (m+2) := by
  let C := T.biUnion (partners G U M)
  have hsub : T ∪ C ⊆ (U ∪ W) ∩ ball G x (m+1) := by
    intro i hi
    rcases mem_union.mp hi with ha | ha
    · exact mem_inter.mpr ⟨mem_union_right _ (hm (ht ha)), ball_succ G x m (ht' ha)⟩
    obtain ⟨y, hy, hi⟩ := mem_biUnion.mp ha
    obtain ⟨hu, he, _⟩ := mem_filter.mp hi
    exact mem_inter.mpr ⟨mem_union_left _ hu, ball_step (ht' hy) he⟩
  obtain ⟨i, hi, hdeg⟩ := hf _ hsub (hne.mono subset_union_left)
  rcases mem_union.mp hi with ha | ha
  · have hs : partners G U M i ⊆ (T ∪ C) ∩ G i := fun c hc => mem_inter.mpr
      ⟨mem_union_right _ (mem_biUnion.mpr ⟨i,ha,hc⟩), (mem_filter.mp hc).2.1⟩
    exact (not_le.mpr (hb i (ht ha)) ((card_le_card hs).trans hdeg)).elim
  obtain ⟨y, hy, hi⟩ := mem_biUnion.mp ha
  obtain ⟨_, he, j, hj, hn, hj'⟩ := mem_filter.mp hi
  refine ⟨j, hj, ?_, ball_step (ball_step (ht' hy) he) hj'⟩
  intro hjt
  apply hn
  exact card_le_one.mp hdeg _ (mem_inter.mpr ⟨mem_union_left _ hjt, hj'⟩)
    _ (mem_inter.mpr ⟨mem_union_left _ hy, (hsym _ _).mp he⟩)

theorem ball_many (hsym : ∀ i j, j ∈ G i ↔ i ∈ G j) (hm : M ⊆ W)
    (hb : ∀ i ∈ M, 1 < (partners G U M i).card) {x : V} (hx : x ∈ M)
    (hf : Forest G ((U ∪ W) ∩ ball G x (2*m+1))) :
    m < (M ∩ ball G x (2*m)).card := by
  induction m with
  | zero => exact card_pos.mpr ⟨x, mem_inter.mpr ⟨hx, by simp [ball]⟩⟩
  | succ m ih =>
    have hf' : Forest G ((U ∪ W) ∩ ball G x (2*m+1)) :=
      fun T ht => hf T (ht.trans (inter_subset_inter (Subset.refl _) (ball_mono (by omega) _ _)))
    have hcount := ih hf'
    obtain ⟨j,hj,hn,hj'⟩ := grow hsym hm hb hf' inter_subset_left
      (card_pos.mp (Nat.zero_le _ |>.trans_lt hcount)) inter_subset_right
    refine lt_of_le_of_lt hcount (card_lt_card ?_)
    refine ssubset_iff_of_subset (inter_subset_inter (Subset.refl _) (ball_mono (by omega) _ _)) |>.mpr ?_
    exact ⟨j, mem_inter.mpr ⟨hj, by rw [Nat.mul_succ]; exact hj'⟩, hn⟩

theorem packing (hs : ∀ i j, j ∈ G i ↔ i ∈ G j) (hd : ∀ i, (G i).card = d)
    (ht : r * (1+d*d) ≤ T.card) :
    ∃ D ⊆ T, r ≤ D.card ∧
      ∀ i ∈ D, ∀ j ∈ D, i ≠ j → ∀ c ∈ G i, c ∉ G j := by
  induction r generalizing T with
  | zero => exact ⟨∅, empty_subset _, Nat.zero_le _, fun _ h => by simp at h⟩
  | succ r ih =>
    rw [Nat.succ_mul] at ht
    obtain ⟨x, hx⟩ := card_pos.mp (show 0 < T.card by omega)
    let B := insert x ((G x).biUnion G)
    have hb : B.card ≤ 1+d*d := by
      apply (card_insert_le _ _).trans
      have he := card_biUnion_le (s := G x) (t := G)
      simp only [hd, sum_const, smul_eq_mul] at he
      omega
    have ht' : r*(1+d*d) ≤ (T \ B).card := by
      have hh := le_card_sdiff B T
      omega
    obtain ⟨D,hs',hr,he⟩ := ih ht'
    have hn (i) (hi : i ∈ D) := (mem_sdiff.mp (hs' hi)).2
    have hne (i) (hi : i ∈ D) (c) (hc : c ∈ G x) (hc' : c ∈ G i) : False :=
      hn i hi (mem_insert_of_mem (mem_biUnion.mpr ⟨c, hc, (hs _ _).mp hc'⟩))
    refine ⟨insert x D, insert_subset hx (hs'.trans sdiff_subset), ?_, ?_⟩
    · rw [card_insert_of_not_mem (fun h => hn x h (mem_insert_self _ _))]
      omega
    intro i hi j hj hij c hc hc'
    rcases mem_insert.mp hi with rfl | hiD <;> rcases mem_insert.mp hj with rfl | hjD
    · exact hij rfl
    · exact hne _ hjD _ hc hc'
    · exact hne _ hiD _ hc' hc
    · exact he _ hiD _ hjD hij _ hc hc'

theorem ball_chain {x y z : V} {n : ℕ} (h : y ∈ ball G x n) (he : z ∈ ball G y m) :
    z ∈ ball G x (n+m) := by
  induction m generalizing z with
  | zero => simp [ball] at he; rwa [he, Nat.add_zero]
  | succ m ih =>
    rw [ball] at he
    rcases mem_union.mp he with hz | hz
    · exact ball_succ _ _ _ (ih hz)
    obtain ⟨i,hi,hj⟩ := mem_biUnion.mp hz
    exact ball_step (ih hi) hj

theorem ball_sym {x y : V} (hs : ∀ i j, j ∈ G i ↔ i ∈ G j) (he : y ∈ ball G x m) :
    x ∈ ball G y m := by
  induction m generalizing y with
  | zero => simpa [ball,eq_comm] using he
  | succ m ih =>
    rw [ball] at he
    rcases mem_union.mp he with hy | hy
    · exact ball_succ _ _ _ (ih hy)
    obtain ⟨i,hi,hj⟩ := mem_biUnion.mp hy
    rw [add_comm m 1]
    exact ball_chain (ball_step (show y ∈ ball G y 0 by simp [ball]) ((hs _ _).mp hj)) (ih hi)

/-- Greedy colouring of all balls by a palette independent of graph size. -/
theorem local_colours (hs : ∀ i j, j ∈ G i ↔ i ∈ G j) (hd : ∀ i, (G i).card = d)
    (m : ℕ) (T : Finset V) :
    ∃ f : V → Fin ((1+d)^(m+m)+1), StrongOn (fun i => ball G i m) T f := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    by_cases he : T.Nonempty
    · obtain ⟨v,hv⟩ := he
      obtain ⟨f,hf⟩ := ih (T.erase v) (erase_ssubset hv)
      have hc := ball_size hd v (m+m)
      obtain ⟨a,ha⟩ : ∃ a : Fin ((1+d)^(m+m)+1), a ∉ (ball G v (m+m)).image f := by
        by_contra! h
        have hle := (card_le_card (show univ ⊆ (ball G v (m+m)).image f from
          fun i _ => h i)).trans card_image_le
        rw [card_univ, Fintype.card_fin] at hle
        omega
      have hn (i e : V) (hi : v ∈ ball G i m) (_he : e ∈ T) (he' : e ∈ ball G i m)
          (_hne : e ≠ v) : f e ≠ a := by
        intro heq
        exact ha (mem_image.mpr ⟨e,ball_chain (ball_sym hs hi) he',heq⟩)
      refine ⟨fun i => if i = v then a else f i, ?_⟩
      intro i c hc hc' e he he' h
      dsimp only at h
      by_cases hcv : c = v
      · subst c
        by_contra hne
        rw [if_pos rfl, if_neg hne] at h
        exact hn i e hc' he he' hne h.symm
      by_cases hev : e = v
      · subst e
        rw [if_neg hcv, if_pos rfl] at h
        exact (hn i c he' hc hc' hcv h).elim
      rw [if_neg hcv, if_neg hev] at h
      exact hf i _ (mem_erase.mpr ⟨hcv,hc⟩) hc' _ (mem_erase.mpr ⟨hev,he⟩) he' h
    · exact ⟨fun _ => 0, fun _ _ hc => (he ⟨_,hc⟩).elim⟩


def radius (d r : ℕ) := 2*(r*(1+d*d))+1
def auxCount (d r : ℕ) := (1+d)^(radius d r + radius d r)+1

theorem geo_palette [Fintype V] {k : ℕ} (hs : Shores G U W)
    (hd : ∀ i, (G i).card = d)
    (hf : ∀ x ∈ W, Forest G ((U ∪ W) ∩ ball G x (radius d r)))
    (f : V → Fin k) (hc : StrongOn G univ f) :
    Nonempty (Palette G U W k (auxCount d r) r) := by
  obtain ⟨g,hg⟩ := local_colours hs.sym hd (radius d r) univ
  refine ⟨⟨hs, f, g, fun i _ c _ hi e _ he =>
    hc i c (mem_univ _) hi e (mem_univ _) he, ?_⟩⟩
  intro M hM hm
  by_cases h : ∃ i ∈ M, (partners G U M i).card ≤ 1
  · exact Or.inl h
  push_neg at h
  obtain ⟨x,hx⟩ := hM
  have ha := ball_many (m := r*(1+d*d)) hs.sym hm h hx (hf x (hm hx))
  obtain ⟨D,hD,hr,hsep⟩ := packing (r := r) hs.sym hd ha.le
  refine Or.inr ⟨D,hD.trans inter_subset_left,hr,?_⟩
  intro i hi j hj hij c _ hc e _ he heq
  have hce := hg x c (mem_univ _) (ball_step (mem_inter.mp (hD hi)).2 hc)
    e (mem_univ _) (ball_step (mem_inter.mp (hD hj)).2 he) heq
  exact hsep _ hi _ hj hij _ hc (hce ▸ he)

#print axioms geo_palette

end
end Comb.Critical

