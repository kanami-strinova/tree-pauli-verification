import CritBaseline
import CritHalo
import CritInnerShared
import CritRepairLocal
namespace Comb.Critical
open Finset Filter Quantum
open scoped Classical Topology
noncomputable section
set_option autoImplicit false

open Inner

variable {N d k n m L : ℕ} {G : Graph N}

def smallCycles (G : Graph N) (k : ℕ) : Finset (Finset (Sites N)) :=
  univ.filter fun C => C.card ≤ k ∧ CycleSet G C

def cluster (G : Graph N) (k n : ℕ) := (smallCycles G k).biUnion fun C => halo G C n

theorem cluster_mono (h : n ≤ m) : cluster G k n ⊆ cluster G k m :=
  biUnion_mono fun _ _ => halo_mono h

theorem cluster_cut : Apart G (cluster G k n) (cluster G k (n+1))ᶜ := by
  refine ⟨fun i hi hn => mem_compl.mp hn (cluster_mono (Nat.le_succ _) hi),?_⟩
  intro i hi j hj he
  obtain ⟨C,hC,h⟩ := mem_biUnion.mp hi
  exact mem_compl.mp hj (mem_biUnion.mpr ⟨C,hC,halo_move h he⟩)

theorem cluster_clean (hG : Regular d G) (hn : L ≤ n)
    (hk : (1+d)^L ≤ k) (x : Sites N) (hx : x ∈ (cluster G k n)ᶜ) :
    Forest G ((cluster G k n)ᶜ ∩ ball G x L) := by
  by_contra h
  obtain ⟨C,hc,ha⟩ := find_cycle h
  have he := (card_le_card (hc.trans inter_subset_right)).trans ((ball_size hG.deg _ _).trans hk)
  obtain ⟨i,hi⟩ := ha.ne
  have hh := ball_sym hG.symm (mem_inter.mp (hc hi)).2
  exact mem_compl.mp hx (mem_biUnion.mpr ⟨C,mem_filter.mpr ⟨mem_univ _,he,ha⟩,
    mem_biUnion.mpr ⟨i,hi,ball_mono hn G _ hh⟩⟩)

def innerSize (d k m : ℕ) := k*(1+d)^m

def SmallCap (G : Graph N) (H : ℕ) : Prop :=
  ∀ T : Finset (Sites N), T.card ≤ H → degreeSum G T ≤ 2*T.card

theorem growing (hG : Regular d G) (hs : SmallCap G (innerSize d k m))
    (hn : n ≤ m) (C : Finset (Sites N)) (hc : C ∈ smallCycles G k) :
    Grows G C (halo G C n) := by
  obtain ⟨_,hsize,he⟩ := mem_filter.mp hc
  refine (he.grows hG.symm ?_).2
  intro A hA
  apply hs
  exact (card_le_card (hA.trans (halo_mono hn))).trans
    ((halo_size hG.deg).trans (Nat.mul_le_mul_right _ hsize))

def FourCase (G : Graph N) : Prop := ∀ C, CycleSet G C → C.card < 6 →
  ∃ e : Fin 4 ↪ Sites N, Induced square G e ∧ univ.image e = C

theorem cluster_patch (hG : Regular d G) (hs : SmallCap G (innerSize d k m))
    (h4 : FourCase G) (hn : 2*n+1+k ≤ m) :
    ∃ a : Patch G (cluster G k n) (3/5),
      Fintype.card a.R ≤ innerCap (innerSize d k m) := by
  let P := (smallCycles G k).image fun C => halo G C n
  have he : cluster G k n = P.biUnion id := by
    ext x
    simp [P,cluster]
  have hn' : n ≤ m := by omega
  refine pieces_shared hG.symm hG.loopless P he ?_ ?_
  · intro B hb
    obtain ⟨C,hc,rfl⟩ := mem_image.mp hb
    obtain ⟨_,hsize,ha⟩ := mem_filter.mp hc
    have hg := growing hG hs hn' C hc
    refine ⟨(card_le_card (halo_mono hn')).trans
      ((halo_size hG.deg).trans (Nat.mul_le_mul_right _ hsize)),?_⟩
    rcases le_or_gt 6 C.card with hh | hh
    · exact ha.longPiece hg hh
    obtain ⟨e,he',hea⟩ := h4 C ha hh
    exact Or.inr (Or.inl ⟨e,he', by rw [hea]; exact hg⟩)
  · intro B hb E he' hne
    obtain ⟨C,hc,rfl⟩ := mem_image.mp hb
    obtain ⟨D,hd,rfl⟩ := mem_image.mp he'
    obtain ⟨_,hsize,ha⟩ := mem_filter.mp hd
    exact ((mem_filter.mp hc).2.2).separate hG.symm ha
      (growing hG hs le_rfl _ hc) (by omega) fun h => hne (h ▸ rfl)

theorem at_most_one {G : Graph N} (hk : 0 < d)
    (x : Sites N) (L k : ℕ) :
    ∃ j : Fin (d^2), ∀ l : Fin (d^2), l ≠ j →
      x ∈ cluster G k (L+l.val) ∪ (cluster G k (L+l.val+1))ᶜ := by
  by_cases h : ∃ j : Fin (d^2),
      x ∉ cluster G k (L+j.val) ∪ (cluster G k (L+j.val+1))ᶜ
  · obtain ⟨j,hj⟩ := h
    simp only [mem_union,mem_compl,not_or,not_not] at hj
    refine ⟨j,?_⟩
    intro l hl
    rcases lt_or_gt_of_ne hl with hl' | hl'
    · exact mem_union_right _ (mem_compl.mpr fun h =>
        hj.1 (cluster_mono (by omega) h))
    · exact mem_union_left _ (cluster_mono (by omega) hj.2)
  · push_neg at h
    exact ⟨⟨0,by positivity⟩,fun l _ => h l⟩

def leftSet (T : Finset (Sites N)) := T.filter fun i => shore i = true
def rightSet (T : Finset (Sites N)) := T.filter fun i => shore i = false

theorem halves (T : Finset (Sites N)) : leftSet T ∪ rightSet T = T := by
  ext i
  cases i <;> simp [leftSet,rightSet,shore]

theorem shores_of (hG : Regular d G) (T : Finset (Sites N)) :
    Shores G (leftSet T) (rightSet T) := by
  refine ⟨hG.symm,?_,?_,?_⟩
  · rintro (i|i) <;> simp [leftSet,rightSet,shore]
  · rintro (i|i) hi (j|j) hj <;> simp [leftSet,shore] at hi hj
    exact hG.left i j
  · rintro (i|i) hi (j|j) hj <;> simp [rightSet,shore] at hi hj
    exact hG.right i j

def depthLimit (L d k : ℕ) := 2*(L+d^2)+1+k

theorem decompose (hG : Regular d G) (h4 : FourCase G) (hd : 0 < d)
    (hk : (1+d)^L ≤ k) (hm : m = depthLimit L d k) (hs : SmallCap G (innerSize d k m)) :
    Decomposable d L (innerCap (innerSize d k m)) N G := by
  have ha (j : Fin (d^2)) := cluster_patch (n := L+j.val) hG hs h4
    (by unfold depthLimit at hm; omega)
  choose p hp using ha
  let T := fun j : Fin (d^2) => (cluster G k (L+j.val+1))ᶜ
  let Z : Fin (d^2) → Region G L (innerCap (innerSize d k m)) := fun j =>
    { I := cluster G k (L+j.val)
      U := leftSet (T j)
      W := rightSet (T j)
      cut := by rw [halves]; exact cluster_cut
      patch := p j
      cap := hp j
      shores := shores_of hG _
      clean := by
        rw [halves]
        exact cluster_clean hG (by omega) hk }
  refine ⟨Z,?_⟩
  intro i
  obtain ⟨j,hj⟩ := at_most_one (G := G) hd i L k
  refine ⟨j,fun l hl => ?_⟩
  change i ∈ cluster G k (L+l.val) ∪ (leftSet (T l) ∪ rightSet (T l))
  rw [halves]
  exact hj l hl

#print axioms decompose

end
end Comb.Critical

