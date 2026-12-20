import CritInnerEmbed

/-!
# A small inclusion-minimal core is a square

Both shores of a nonempty bipartite graph of minimum degree at least
two have size at least two. Below six vertices one shore has size two.
Each vertex of the other shore sees both of them. Minimality rules out
extra vertices after selecting a 2-by-2 complete bipartite subgraph.
-/

namespace Comb.Critical
open Finset
open scoped Classical
set_option autoImplicit false

private theorem cases_four (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  omega

private theorem embedded_square {V : Type} [DecidableEq V] {G : V → Finset V}
    {C : Finset V} {x y z w : V}
    (hs : ∀ i j, j ∈ G i ↔ i ∈ G j) (hl : ∀ i, i ∉ G i)
    (hx : x ∈ C) (hy : y ∈ C) (hz : z ∈ C) (hw : w ∈ C)
    (hxz : x ≠ z) (hyw : y ≠ w) (hd₁ : z ∉ G x) (hd₂ : w ∉ G y)
    (hxy : y ∈ G x) (hxw : w ∈ G x) (hzy : y ∈ G z) (hzw : w ∈ G z) :
    ∃ e : Fin 4 ↪ V, Inner.Induced Inner.square G e ∧ univ.image e ⊆ C := by
  let f := fun i : Fin 4 => if i = 0 then x else if i = 1 then y else if i = 2 then z else w
  have hxyn : x ≠ y := fun h => hl x (h.symm ▸ hxy)
  have hxwn : x ≠ w := fun h => hl x (h.symm ▸ hxw)
  have hzyn : z ≠ y := fun h => hl z (h.symm ▸ hzy)
  have hzwn : z ≠ w := fun h => hl z (h.symm ▸ hzw)
  have hinj : Function.Injective f := by
    intro i j
    rcases cases_four i with rfl|rfl|rfl|rfl <;>
      rcases cases_four j with rfl|rfl|rfl|rfl <;>
        simp (config := { decide := true }) [f,hxz,hxz.symm,hyw,hyw.symm,hxyn,hxyn.symm,hxwn,hxwn.symm,
          hzyn,hzyn.symm,hzwn,hzwn.symm]
  let e : Fin 4 ↪ V := ⟨f,hinj⟩
  have hf (i j : Fin 4) : e j ∈ G (e i) ↔ j ∈ Inner.square i := by
    change f j ∈ G (f i) ↔ _
    rcases cases_four i with rfl|rfl|rfl|rfl <;>
      rcases cases_four j with rfl|rfl|rfl|rfl <;>
        simp (config := { decide := true }) [f,Inner.square,hl,hd₁,hd₂,(hs x z).not.mp hd₁,(hs y w).not.mp hd₂,
          hxy,hxw,hzy,hzw,(hs x y).mp hxy,(hs x w).mp hxw,(hs z y).mp hzy,(hs z w).mp hzw]
  refine ⟨e,?_,?_⟩
  · intro i
    ext v
    constructor
    · intro h
      obtain ⟨h₁,h₂⟩ := mem_inter.mp h
      obtain ⟨j,_,rfl⟩ := mem_image.mp h₁
      exact mem_image.mpr ⟨j,(hf i j).mp h₂,rfl⟩
    · intro h
      obtain ⟨j,hj,rfl⟩ := mem_image.mp h
      exact mem_inter.mpr ⟨mem_image_of_mem _ (mem_univ _),(hf i j).mpr hj⟩
  · intro v hv
    obtain ⟨i,_,rfl⟩ := mem_image.mp hv
    change f i ∈ C
    rcases cases_four i with rfl|rfl|rfl|rfl <;> simp (config := { decide := true }) [f,hx,hy,hz,hw]

private theorem square_of_two_shore {V : Type} [DecidableEq V] {G : V → Finset V}
    {C A B : Finset V} (hs : ∀ i j, j ∈ G i ↔ i ∈ G j) (hl : ∀ i, i ∉ G i)
    (hA : A ⊆ C) (hB : B ⊆ C) (ha : A.card = 2) (hb : 2 ≤ B.card)
    (hia : ∀ x ∈ A, ∀ z ∈ A, z ∉ G x) (hib : ∀ y ∈ B, ∀ w ∈ B, w ∉ G y)
    (hb' : ∀ y ∈ B, C ∩ G y ⊆ A) (hdeg : ∀ i ∈ C, 2 ≤ (C ∩ G i).card) :
    ∃ e : Fin 4 ↪ V, Inner.Induced Inner.square G e ∧ univ.image e ⊆ C := by
  have cross (x) (hx : x ∈ A) (y) (hy : y ∈ B) : y ∈ G x := by
    have he : C ∩ G y = A := eq_of_subset_of_card_le (hb' y hy) (ha.le.trans (hdeg _ (hB hy)))
    exact (hs x y).mpr (mem_inter.mp (he.symm ▸ hx : x ∈ C ∩ G y)).2
  obtain ⟨x,hx,z,hz,hxz⟩ := one_lt_card.mp (show 1 < A.card by omega)
  obtain ⟨y,hy,w,hw,hyw⟩ := one_lt_card.mp hb
  exact embedded_square hs hl (hA hx) (hB hy) (hA hz) (hB hw) hxz hyw
    (hia _ hx _ hz) (hib _ hy _ hw)
    (cross _ hx _ hy) (cross _ hx _ hw) (cross _ hz _ hy) (cross _ hz _ hw)

/-- In a labelled bipartite graph every nonempty inclusion-minimal
induced subgraph of minimum degree two on fewer than six vertices is
an induced four-cycle. -/
theorem four_core {N d : ℕ} {G : Graph N} (hG : Regular d G) (C : Finset (Sites N))
    (hc : C.Nonempty) (hdeg : ∀ i ∈ C, 2 ≤ (C ∩ G i).card)
    (hmin : ∀ D : Finset (Sites N), D ⊆ C → D.Nonempty →
      (∀ i ∈ D, 2 ≤ (D ∩ G i).card) → D = C)
    (hsize : C.card < 6) :
    ∃ e : Fin 4 ↪ Sites N, Inner.Induced Inner.square G e ∧ univ.image e = C := by
  let p := fun v : Sites N => v.isLeft = true
  let A := C.filter p
  let B := C.filter fun v => ¬p v
  have hA : A ⊆ C := filter_subset _ _
  have hB : B ⊆ C := filter_subset _ _
  have hcard : A.card + B.card = C.card := filter_card_add_filter_neg_card_eq_card p
  have hia : ∀ x ∈ A, ∀ z ∈ A, z ∉ G x := by
    rintro (x|x) hx (z|z) hz <;> simp [A, p] at hx hz
    exact hG.left _ _
  have hib : ∀ x ∈ B, ∀ z ∈ B, z ∉ G x := by
    rintro (x|x) hx (z|z) hz <;> simp [B, p] at hx hz
    exact hG.right _ _
  have ha' : ∀ x ∈ A, C ∩ G x ⊆ B := by
    intro x hx z hz
    obtain ⟨hc,hz⟩ := mem_inter.mp hz
    exact mem_filter.mpr ⟨hc, fun hp => hia _ hx _ (mem_filter.mpr ⟨hc,hp⟩) hz⟩
  have hb' : ∀ x ∈ B, C ∩ G x ⊆ A := by
    intro x hx z hz
    obtain ⟨hc,hz⟩ := mem_inter.mp hz
    exact mem_filter.mpr ⟨hc, Classical.byContradiction fun hp =>
      hib _ hx _ (mem_filter.mpr ⟨hc,hp⟩) hz⟩
  have ha (h : B.Nonempty) : 2 ≤ A.card := by
    obtain ⟨x,hx⟩ := h
    exact (hdeg x (hB hx)).trans (card_le_card (hb' _ hx))
  have hb (h : A.Nonempty) : 2 ≤ B.card := by
    obtain ⟨x,hx⟩ := h
    exact (hdeg x (hA hx)).trans (card_le_card (ha' _ hx))
  have hne : 0 < C.card := card_pos.mpr hc
  have ha0 : 2 ≤ A.card := by
    by_cases h : 0 < B.card
    · exact ha (card_pos.mp h)
    · have hh := hb (card_pos.mp (by omega))
      omega
  have hb0 := hb (card_pos.mp (by omega))
  have hs : ∃ e : Fin 4 ↪ Sites N, Inner.Induced Inner.square G e ∧ univ.image e ⊆ C := by
    rcases le_total A.card B.card with h | h
    · exact square_of_two_shore hG.symm hG.loopless hA hB (by omega) hb0 hia hib hb' hdeg
    · exact square_of_two_shore hG.symm hG.loopless hB hA (by omega) ha0 hib hia ha' hdeg
  obtain ⟨e,he,hsub⟩ := hs
  refine ⟨e,he,hmin _ hsub ⟨e 0,mem_image_of_mem _ (mem_univ _)⟩ ?_⟩
  intro i hi
  obtain ⟨j,_,rfl⟩ := mem_image.mp hi
  rw [he, card_image_of_injective _ e.injective]
  exact (by decide : ∀ j : Fin 4, 2 ≤ (Inner.square j).card) j

#print axioms four_core

end Comb.Critical
