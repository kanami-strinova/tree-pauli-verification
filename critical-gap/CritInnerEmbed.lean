import CritInnerGrow
import CritInnerSquare

/-!
Transport balanced patches along induced embeddings. In particular the
four-cycle certificate applies in any ambient graph with a four-cycle
seed and an arbitrary sequence of leaf additions.
-/
namespace Comb.Critical.Inner
open Finset Quantum
open scoped Classical
noncomputable section
set_option autoImplicit false

variable {U V : Type} [Fintype U] [DecidableEq V] {G : V → Finset V}
    {N : U → Finset U} {A : Finset V}

def place {X : Type} (e : U ↪ V) (f : U → X) (x : X) (j : V) : X :=
  if h : ∃ i, e i = j then f (Classical.choose h) else x

@[simp] theorem place_at {X : Type} (e : U ↪ V) (f : U → X) (x : X) (i : U) :
    place e f x (e i) = f i := by
  have h : ∃ k, e k = e i := ⟨i,rfl⟩
  rw [place, dif_pos h, e.injective (Classical.choose_spec h)]

theorem place_off {X : Type} (e : U ↪ V) (f : U → X) (x : X) (j : V)
    (h : ¬ ∃ i, e i = j) : place e f x j = x := dif_neg h

def Induced (N : U → Finset U) (G : V → Finset V) (e : U ↪ V) :=
  ∀ i, univ.image e ∩ G (e i) = (N i).image e

theorem place_compatible (e : U ↪ V) (he : Induced N G e) {p : U → Axis}
    {x : U → Bit} (hx : Compatible N p x) :
    Compatible G (place e p .Z) (place e x 0) := by
  intro j
  by_cases h : ∃ i, e i = j
  · obtain ⟨i, rfl⟩ := h
    have hs : ∑ k ∈ G (e i), place e x 0 k = ∑ k ∈ N i, x k := by
      have ht : ∑ k ∈ univ.image e ∩ G (e i), place e x 0 k =
          ∑ k ∈ G (e i), place e x 0 k := by
        refine sum_subset inter_subset_right fun k hk hn => place_off e x 0 k ?_
        rintro ⟨l,rfl⟩
        exact hn (mem_inter.mpr ⟨mem_image_of_mem _ (mem_univ _), hk⟩)
      rw [← ht, he, sum_image e.injective.injOn]
      simp
    rw [place_at, place_at, hs]
    exact hx i
  · rw [place_off e p _ j h]
    exact place_off e x _ j h

def embedPatch (e : U ↪ V) (he : Induced N G e) (a : Patch N univ (2/3)) :
    Patch G (univ.image e) (2/3) where
  R := a.R
  P := fun r => place e (a.P r) .Z
  w := a.w
  pos := a.pos
  total := a.total
  off := by
    intro r j hj
    refine place_off _ _ _ _ ?_
    rintro ⟨i,rfl⟩
    exact hj (mem_image_of_mem _ (mem_univ _))
  bound := by
    intro M hm hs
    let T := univ.filter fun i => e i ∈ M
    have ht : T.image e = M := by
      ext j
      constructor
      · intro h
        obtain ⟨i, hi,rfl⟩ := mem_image.mp h
        exact (mem_filter.mp hi).2
      · intro h
        obtain ⟨i,hi,rfl⟩ := mem_image.mp (hs h)
        exact mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,h⟩,rfl⟩
    have hne : T.Nonempty := image_nonempty.mp (ht.symm ▸ hm)
    refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ (fun r _ _ => (a.pos r).le))
      (a.bound T hne (subset_univ _))
    intro r hr
    refine mem_passingRows.mpr fun x hx => ?_
    have hh := mem_passingRows.mp hr _ (place_compatible e he hx)
    rw [← ht, sum_image e.injective.injOn] at hh
    simpa using hh

theorem Ready.embed (e : U ↪ V) (he : Induced N G e) (ha : Ready N univ) :
    Ready G (univ.image e) := by
  obtain ⟨a,hb,hc⟩ := ha
  refine ⟨embedPatch e he a, ?_, ?_⟩
  · intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    change (∑ r with place e (a.P r) .Z (e i) = .Z, a.w r) = 1/3
    simp only [place_at]
    exact hb i hi
  · rw [card_image_of_injective _ e.injective]
    exact hc

theorem square_ready (e : Fin 4 ↪ V) (he : Induced square G e) :
    Ready G (univ.image e) := by
  refine Ready.embed e he ⟨squarePatch,square_balanced,?_⟩
  change Fintype.card (Fin 6) ≤ 2^(univ : Finset (Fin 4)).card
  norm_num

theorem square_grown (hs : ∀ i j, j ∈ G i ↔ i ∈ G j) (hl : ∀ i, i ∉ G i)
    (e : Fin 4 ↪ V) (he : Induced square G e) (hg : Grows G (univ.image e) A) :
    Ready G A :=
  (square_ready e he).grow hs hl hg

#print axioms square_grown
end
end Comb.Critical.Inner
