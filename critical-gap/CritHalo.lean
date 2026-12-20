import CritConclusion
import CritInner

namespace Comb.Critical
open Finset Filter Quantum
open scoped Classical Topology
noncomputable section
set_option autoImplicit false

open Inner

variable {V : Type} [DecidableEq V] {G : V → Finset V}
  {B C D T : Finset V} {n m l d : ℕ}

structure CycleSet (G : V → Finset V) (C : Finset V) : Prop where
  ne : C.Nonempty
  deg : ∀ i ∈ C, 2 ≤ (C ∩ G i).card
  minimal : ∀ D : Finset V, D ⊆ C → D.Nonempty → (∀ i ∈ D, 2 ≤ (D ∩ G i).card) → D = C

theorem find_cycle (h : ¬ Forest G T) : ∃ C ⊆ T, CycleSet G C := by
  unfold Forest at h
  push_neg at h
  obtain ⟨A,hA,ha,hdeg⟩ := h
  let p := fun C : Finset V => C.Nonempty ∧ ∀ i ∈ C, 2 ≤ (C ∩ G i).card
  let S := T.powerset.filter p
  obtain ⟨C,hC,hm⟩ := exists_min_image S Finset.card
    ⟨A,mem_filter.mpr ⟨mem_powerset.mpr hA,ha,hdeg⟩⟩
  obtain ⟨hs,hne,hc⟩ := mem_filter.mp hC
  have ht := mem_powerset.mp hs
  refine ⟨C,ht,hne,hc,?_⟩
  intro D hd hn he
  exact eq_of_subset_of_card_le hd (hm D (mem_filter.mpr
    ⟨mem_powerset.mpr (hd.trans ht), hn, he⟩))

def halo (G : V → Finset V) (C : Finset V) (n : ℕ) :=
  C.biUnion fun i => ball G i n

theorem halo_mono (h : n ≤ m) : halo G C n ⊆ halo G C m :=
  biUnion_mono fun _ _ => ball_mono h _ _

theorem halo_base : C ⊆ halo G C n :=
  fun x hx => mem_biUnion.mpr ⟨x, hx, ball_mono (Nat.zero_le n) G x (by simp [ball])⟩

theorem halo_move {i j : V} (h : i ∈ halo G C n) (he : j ∈ G i) :
    j ∈ halo G C (n+1) := by
  obtain ⟨x,hx,h⟩ := mem_biUnion.mp h
  exact mem_biUnion.mpr ⟨x,hx,ball_step h he⟩

theorem halo_prev {j : V} (h : j ∈ halo G C (n+1)) (hn : j ∉ halo G C n) :
    ∃ i ∈ halo G C n, j ∈ G i := by
  obtain ⟨x,hx,h⟩ := mem_biUnion.mp h
  rw [ball] at h
  obtain ⟨i,hi,he⟩ := mem_biUnion.mp ((mem_union.mp h).resolve_left
    fun h' => hn (mem_biUnion.mpr ⟨x,hx,h'⟩))
  exact ⟨i,mem_biUnion.mpr ⟨x,hx,hi⟩,he⟩

theorem halo_size (hd : ∀ i, (G i).card = d) :
    (halo G C n).card ≤ C.card * (1+d)^n := by
  refine card_biUnion_le.trans ?_
  simpa using sum_le_sum (s := C) (fun i _ => ball_size hd i n)

def degreeSum (G : V → Finset V) (C : Finset V) := ∑ i ∈ C, (C ∩ G i).card

theorem add_ring (hs : ∀ i j, j ∈ G i ↔ i ∈ G j)
    (h : B ⊆ D) (hB : 2*B.card ≤ degreeSum G B)
    (ha : ∀ j ∈ D \ B, ∃ i ∈ B, j ∈ G i) :
    2*D.card ≤ degreeSum G D ∧
    (degreeSum G D ≤ 2*D.card → ∀ j ∈ D \ B, (D ∩ G j).card ≤ 1) := by
  let E := D \ B
  have he (j) (hj : j ∈ E) : 1 ≤ (B ∩ G j).card := by
    obtain ⟨i,hi,hij⟩ := ha j hj
    exact card_pos.mpr ⟨i,mem_inter.mpr ⟨hi,(hs i j).mp hij⟩⟩
  have hd (j) (hj : j ∈ E) : 1 ≤ (D ∩ G j).card :=
    (he j hj).trans (card_le_card (inter_subset_inter h (Subset.refl _)))
  have hx : ∑ i ∈ B, (E ∩ G i).card = ∑ j ∈ E, (B ∩ G j).card := by
    simp only [← filter_mem_eq_inter, card_eq_sum_ones, sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    simp only [hs i j]
  have heq : degreeSum G D = (∑ j ∈ E, (D ∩ G j).card) +
      ((∑ j ∈ E, (B ∩ G j).card) + degreeSum G B) := by
    rw [← hx, degreeSum, ← sum_sdiff h, degreeSum, ← sum_add_distrib]
    congr 1
    refine sum_congr rfl fun j _ => ?_
    have hh : E ∩ G j = (D ∩ G j) \ (B ∩ G j) := by ext; simp [E]; tauto
    rw [hh,card_sdiff_add_card_eq_card (inter_subset_inter h (Subset.refl _))]
  have hn : E.card + B.card = D.card := card_sdiff_add_card_eq_card h
  have hf := sum_le_sum he
  have hg := sum_le_sum hd
  simp only [sum_const,smul_eq_mul,mul_one] at hf hg
  refine ⟨by omega,?_⟩
  intro hD j hj
  by_contra! hh
  have hl : (∑ _i ∈ E, 1) < ∑ i ∈ E, (D ∩ G i).card :=
    sum_lt_sum hd ⟨j,hj,hh⟩
  simp only [sum_const, smul_eq_mul, mul_one] at hl
  omega

theorem CycleSet.grows (h : CycleSet G C) (hs : ∀ i j, j ∈ G i ↔ i ∈ G j)
    (hsparse : ∀ A ⊆ halo G C n, degreeSum G A ≤ 2*A.card) :
    2*(halo G C n).card ≤ degreeSum G (halo G C n) ∧ Grows G C (halo G C n) := by
  induction n with
  | zero =>
    rw [show halo G C 0 = C by ext; simp [halo, ball]]
    refine ⟨?_,Subset.refl _,fun T h₁ h₂ ne => (ne (Subset.antisymm h₂ h₁)).elim⟩
    simpa [degreeSum, mul_comm] using sum_le_sum h.deg
  | succ n ih =>
    have hm : halo G C n ⊆ halo G C (n+1) := halo_mono (Nat.le_succ _)
    obtain ⟨he,_,hp⟩ := ih fun A ha => hsparse _ (ha.trans hm)
    obtain ⟨h₁,h₂⟩ := add_ring hs hm he fun j hj =>
      halo_prev (mem_sdiff.mp hj).1 (mem_sdiff.mp hj).2
    refine ⟨h₁,halo_base,?_⟩
    intro T hT ht hn
    by_cases ha : T ⊆ halo G C n
    · exact hp T hT ha hn
    obtain ⟨i, hi, hi'⟩ := not_subset.mp ha
    exact ⟨i,mem_sdiff.mpr ⟨hi, fun hc => hi' (halo_base hc)⟩,
      (card_le_card (inter_subset_inter ht (Subset.refl _))).trans
        (h₂ (hsparse _ (Subset.refl _)) _ (mem_sdiff.mpr ⟨ht hi, hi'⟩))⟩

theorem only_core (h : Grows G C B) (hC : CycleSet G C)
    (hD : CycleSet G D) (hd : D ⊆ B) : D = C := by
  refine hC.minimal _ ?_ hD.ne hD.deg
  by_contra hn
  obtain ⟨i,hi,he⟩ := h.2 _ subset_union_left (union_subset h.1 hd)
    (fun h => hn (union_eq_left.mp h))
  obtain ⟨hm,hc⟩ := mem_sdiff.mp hi
  have hi' : i ∈ D := (mem_union.mp hm).resolve_left hc
  exact absurd ((hD.deg i hi').trans
    ((card_le_card (inter_subset_inter subset_union_right (Subset.refl _))).trans he))
    (by decide)

theorem CycleSet.exhaust (h : CycleSet G D) (hx : (D ∩ halo G C n).Nonempty) :
    D ⊆ halo G C (n+D.card) := by
  suffices ∀ m, D ⊆ halo G C (n+m) ∨ m < (D ∩ halo G C (n+m)).card from
    (this D.card).resolve_right (not_lt.mpr (card_le_card inter_subset_left))
  intro m
  induction m with
  | zero => exact Or.inr (card_pos.mpr hx)
  | succ m ih =>
    have hm : halo G C (n+m) ⊆ halo G C (n+(m+1)) := halo_mono (by omega)
    rcases ih with he | he
    · exact Or.inl (he.trans hm)
    by_cases ha : D ⊆ halo G C (n+(m+1))
    · exact Or.inl ha
    right
    have hn : D ∩ halo G C (n+m) ≠ D := fun hh =>
      ha ((inter_eq_left.mp hh).trans hm)
    refine lt_of_le_of_lt he (card_lt_card (ssubset_iff_of_subset
      (inter_subset_inter (Subset.refl _) hm) |>.mpr ?_))
    have hh := mt (h.minimal _ inter_subset_left
      (card_pos.mp ((Nat.zero_le _).trans_lt he))) hn
    push_neg at hh
    obtain ⟨i,hi,hdeg⟩ := hh
    obtain ⟨j,hj,hj'⟩ := not_subset.mp (show ¬ D ∩ G i ⊆ D ∩ halo G C (n+m) ∩ G i
      from fun hsub => not_le.mpr hdeg ((h.deg _ (mem_inter.mp hi).1).trans (card_le_card hsub)))
    obtain ⟨hd,hg⟩ := mem_inter.mp hj
    exact ⟨j,mem_inter.mpr ⟨hd,halo_move (mem_inter.mp hi).2 hg⟩,fun h' =>
      hj' (mem_inter.mpr ⟨h',hg⟩)⟩

theorem CycleSet.separate (hs : ∀ i j, j ∈ G i ↔ i ∈ G j)
    (hC : CycleSet G C) (hD : CycleSet G D)
    (h : Grows G C (halo G C m)) (hn : 2*n+1+D.card ≤ m)
    (hne : C ≠ D) : Apart G (halo G C n) (halo G D n) := by
  have hh (j) (ha : j ∈ halo G C (n+1)) (hb : j ∈ halo G D n) : False := by
    obtain ⟨c,hc,he⟩ := mem_biUnion.mp ha
    obtain ⟨e,hd,he'⟩ := mem_biUnion.mp hb
    have hz : e ∈ halo G C (n+1+n) :=
      mem_biUnion.mpr ⟨c,hc,ball_chain he (ball_sym hs he')⟩
    exact hne (only_core h hC hD
      ((hD.exhaust ⟨e,mem_inter.mpr ⟨hd,hz⟩⟩).trans (halo_mono (by omega)))).symm
  exact ⟨fun i hi hi' => hh _ (halo_mono (Nat.le_succ n) hi) hi',
    fun i hi j hj he => hh j (halo_move hi he) hj⟩

theorem CycleSet.longPiece (h : CycleSet G C) (hg : Grows G C B)
    (hc : 6 ≤ C.card) : Piece G B := by
  refine Or.inr (Or.inr ⟨C,hg.1,hc,?_⟩)
  intro i hi
  by_contra hn
  obtain ⟨D,hd,he⟩ := find_cycle hn
  have hv := only_core hg h he (hd.trans (erase_subset _ _))
  exact not_mem_erase _ _ (hd (hv.symm ▸ hi))

end
end Comb.Critical

