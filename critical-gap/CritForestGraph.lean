import CritForestPair
import CritCompressSimple
import CritScale

/-!
# Forest tail in the labelled bipartite model

A forest bigger than the target supplies a test witness in one of two
orientations. Invert the matching to count the reverse orientation.
-/

namespace Comb.Critical
open Finset Filter Real
open scoped Classical Topology
noncomputable section
set_option autoImplicit false

variable {d N : ℕ}

private theorem hit_card (σ : Pair.Cfg (Fin N) d) (τ : ForestPair d N)
    (L R : Fin N → Sites N) (hL : Function.Injective L)
    (h : ∀ i j, Pair.nbr σ (R i) j = L (τ.symm (i,j)).1)
    (A : Finset (Fin N)) (i : Fin N) :
    (A.image L ∩ Pair.cfgGraph σ (R i)).card = (hits τ A i).card := by
  have he : A.image L ∩ Pair.cfgGraph σ (R i) = (hits τ A i).image (Pair.nbr σ (R i)) := by
    ext z
    constructor
    · intro hz
      obtain ⟨ha,hb⟩ := mem_inter.mp hz
      obtain ⟨j,_,rfl⟩ := mem_image.mp hb
      obtain ⟨a,ha,ha'⟩ := mem_image.mp ha
      rw [h] at ha'
      exact mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _, hL ha' ▸ ha⟩,rfl⟩
    · intro hz
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
      exact mem_inter.mpr ⟨mem_image.mpr ⟨_,(mem_filter.mp hj).2,(h i j).symm⟩,
        mem_image.mpr ⟨j,mem_univ _,rfl⟩⟩
  rw [he, card_image_of_injective _ (Pair.nbr_injective σ _)]

private theorem forced_cut (σ : Pair.Cfg (Fin N) d) (τ : ForestPair d N)
    (L R : Fin N → Sites N) (hL : Function.Injective L) (hR : Function.Injective R)
    (h : ∀ i j, Pair.nbr σ (R i) j = L (τ.symm (i,j)).1)
    {F : Finset (Sites N)} (hf : Forest (Pair.cfgGraph σ) F)
    (A B : Finset (Fin N)) (hA : A.image L ⊆ F) (hB : B.image R ⊆ F)
    (hAB : A.card ≤ B.card) (hn : N ≤ A.card + B.card) : passesCut τ A B := by
  have hs := (Pair.cfgRegular σ).symm
  have hc := hit_card σ τ L R hL h A
  have ha : A.card ≤ N := (card_le_univ _).trans_eq (Fintype.card_fin _)
  have hb : B.card ≤ N := (card_le_univ _).trans_eq (Fintype.card_fin _)
  refine ⟨by omega, ?_, ?_⟩
  · have ht := forest_two_hit hs hf hA hB
      (image_mono R (subset_univ B) : B.image R ⊆ univ.image R) (by
        rw [card_image_of_injective _ hR, card_univ, Fintype.card_fin,
          card_image_of_injective _ hL, card_image_of_injective _ hR]
        exact hn)
    rw [card_image_of_injective _ hL] at ht
    refine le_trans (card_le_card_of_injOn R ?_ hR.injOn) ht
    intro i hi
    exact mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ _), by rw [hc]; exact (mem_filter.mp hi).2⟩
  · have ht := forest_cut hs hf hA hB
    rw [sum_image hR.injOn, card_image_of_injective _ hL, card_image_of_injective _ hR] at ht
    simp_rw [hc] at ht
    exact ht.trans (by omega)

/-- All sizes in the forbidden range for the specified orientation. -/
def forbiddenCuts (d N : ℕ) (t : ℝ) : Finset (ForestPair d N) :=
  ((range (N+1)).filter fun k : ℕ => t ≤ (k : ℝ)/N).biUnion (cutEvent d N)

private theorem mem_forbidden {A B : Finset (Fin N)} {t : ℝ} {τ : ForestPair d N}
    (hN : 0 < N) (ht : t * N ≤ A.card) (hp : passesCut τ A B) :
    τ ∈ forbiddenCuts d N t :=
  mem_biUnion.mpr ⟨A.card, mem_filter.mpr ⟨mem_range.mpr
    (Nat.lt_succ_of_le ((card_le_univ _).trans_eq (Fintype.card_fin _))),
    (le_div_iff₀ (by positivity : 0 < (N : ℝ))).mpr ht⟩,
    mem_filter.mpr ⟨mem_univ _, A,B,rfl,hp⟩⟩

/-- An oversized forest forces a forbidden cut in at least one orientation. -/
theorem forest_forces_cut {t : ℝ} (ht : 0 ≤ t) (hN : 0 < N)
    (σ : Pair.Cfg (Fin N) d) (h : ¬ Sparse ((1+t)/2) N (Pair.cfgGraph σ)) :
    σ.val ∈ forbiddenCuts d N t ∨ σ.val.symm ∈ forbiddenCuts d N t := by
  unfold Sparse at h
  push_neg at h
  obtain ⟨F,hf,hsize⟩ := h
  let A := univ.filter fun i : Fin N => Sum.inl i ∈ F
  let B := univ.filter fun i : Fin N => Sum.inr i ∈ F
  have hA : A.image Sum.inl ⊆ F := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact (mem_filter.mp hj).2
  have hB : B.image Sum.inr ⊆ F := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact (mem_filter.mp hj).2
  have he : F.card = A.card + B.card := by
    have he := Fintype.sum_sum_type (fun i : Sites N => if i ∈ F then 1 else (0 : ℕ))
    rw [← sum_filter, filter_mem_eq_inter, univ_inter, ← card_eq_sum_ones] at he
    unfold A B
    rw [card_filter, card_filter]
    exact he
  have ha : A.card ≤ N := (card_le_univ _).trans_eq (Fintype.card_fin _)
  have hb : B.card ≤ N := (card_le_univ _).trans_eq (Fintype.card_fin _)
  rw [he, Nat.cast_add, show size N = N+N by simp [size, Sites], Nat.cast_add] at hsize
  have hn : N ≤ A.card + B.card := by
    apply Nat.cast_le (α := ℝ) |>.mp
    rw [Nat.cast_add]
    linarith [mul_nonneg ht (Nat.cast_nonneg (α := ℝ) N)]
  rcases le_total A.card B.card with hab | hab
  · left
    refine mem_forbidden hN ?_ (forced_cut σ σ.val Sum.inl Sum.inr Sum.inl_injective
      Sum.inr_injective (fun _ _ => rfl) hf A B hA hB hab hn)
    linarith only [hsize, Nat.cast_le (α := ℝ) |>.mpr hb]
  · right
    refine mem_forbidden hN ?_ (forced_cut σ σ.val.symm Sum.inr Sum.inl Sum.inr_injective
      Sum.inl_injective (fun _ _ => rfl) hf B A hB hA hab (by omega))
    linarith only [hsize, Nat.cast_le (α := ℝ) |>.mpr ha]

private theorem forbidden_count {t b : ℝ} (hb : 0 ≤ b)
    (h : ∀ k : ℕ, k ≤ N → t ≤ (k : ℝ)/N → ((cutEvent d N k).card : ℝ) ≤ b) :
    ((forbiddenCuts d N t).card : ℝ) ≤ ((N : ℝ)+1) * b := by
  let S := (range (N+1)).filter fun k : ℕ => t ≤ (k : ℝ)/N
  have hs : S.card ≤ N+1 := (card_filter_le _ _).trans_eq (card_range _)
  have hl : (S.card : ℝ) ≤ (N : ℝ)+1 := by exact_mod_cast hs
  unfold forbiddenCuts
  refine (Nat.cast_le (α := ℝ) |>.mpr card_biUnion_le).trans ?_
  rw [Nat.cast_sum]
  calc
    _ ≤ ∑ _k ∈ S, b := by
      refine sum_le_sum (fun k hk => ?_)
      obtain ⟨hr,hk'⟩ := mem_filter.mp hk
      exact h k (Nat.le_of_lt_succ (mem_range.mp hr)) hk'
    _ ≤ _ := by rw [sum_const, nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right hl hb

/-- Both orientations together, still normalized by all pairings. -/
theorem forest_pair_tail {t c : ℝ} (ht : 0 ≤ t) (hN : 0 < N)
    (h : ∀ k : ℕ, k ≤ N → t ≤ (k : ℝ)/N →
      ((cutEvent d N k).card : ℝ) ≤ Fintype.card (ForestPair d N) *
        ((((N*d : ℕ) : ℝ) + 1) * exp (N*c))) :
    ((univ.filter fun σ : Pair.Cfg (Fin N) d =>
      ¬ Sparse ((1+t)/2) N (Pair.cfgGraph σ)).card : ℝ) ≤
      Fintype.card (ForestPair d N) * (2*((N : ℝ)+1)*(N*d+1 : ℝ)*exp (N*c)) := by
  let S := forbiddenCuts d N t
  let E := univ.filter fun σ : Pair.Cfg (Fin N) d => ¬ Sparse ((1+t)/2) N (Pair.cfgGraph σ)
  have hs : E.image Subtype.val ⊆ S ∪ S.image Equiv.symm := by
    intro x hx
    obtain ⟨σ,hσ,rfl⟩ := mem_image.mp hx
    rcases forest_forces_cut ht hN σ (mem_filter.mp hσ).2 with ha | hb
    · exact mem_union_left _ ha
    · exact mem_union_right _ (mem_image.mpr ⟨_,hb,rfl⟩)
  have he : E.card ≤ S.card + S.card := by
    rw [← card_image_of_injective _ Subtype.val_injective]
    exact (card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))
  have he' := Nat.cast_le (α := ℝ) |>.mpr he
  rw [Nat.cast_add] at he'
  have hb := forbidden_count (by positivity) h
  rw [Nat.cast_mul] at hb
  change (E.card : ℝ) ≤ _
  unfold S at he'
  linarith only [he',hb]

#print axioms forest_forces_cut
#print axioms forest_pair_tail

end
end Comb.Critical
