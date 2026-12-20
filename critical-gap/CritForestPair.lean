import CritForestCount
import CritForestCut
import Closure

/-!
# From slot masks to the uniform bipartite configuration model

Count one specified orientation of the smaller shore. The bounds allow
the event to be restricted to simple pairings, but are normalized by the
number of *all* pairings.
-/

namespace Comb.Critical

open Finset Filter Real
open scoped Classical Topology
noncomputable section
set_option autoImplicit false

abbrev ForestPair (d N : ℕ) := Equiv.Perm (Fin N × Fin d)

variable {d N k : ℕ}

/-- For each opposite vertex, list the slots paired to the given shore. -/
def hits (σ : ForestPair d N) (A : Finset (Fin N)) : SlotMask d N :=
  fun i => univ.filter fun j => (σ.symm (i,j)).1 ∈ A

theorem hits_slots (σ : ForestPair d N) (A : Finset (Fin N)) :
    slotsEquiv d N (hits σ A) = (A ×ˢ univ).image σ := by
  ext p
  simp only [slotsEquiv, Equiv.coe_fn_mk, hits, mem_filter, mem_univ, true_and, mem_image,
    mem_product, and_true, Prod.mk.eta]
  constructor
  · exact fun h => ⟨σ.symm p, h, σ.apply_symm_apply p⟩
  · rintro ⟨x,h,rfl⟩
    simpa using h

theorem hits_total (σ : ForestPair d N) (A : Finset (Fin N)) :
    totalSlots (hits σ A) = A.card * d := by
  rw [← card_slotsEquiv, hits_slots, card_image_of_injective _ σ.injective, card_product,
    card_univ, Fintype.card_fin]

/-- Every mask of the right size is equally frequent under a uniform
matching. A convenient cross-multiplied count for any subevent. -/
theorem hits_bound (A : Finset (Fin N)) (E : Finset (ForestPair d N)) :
    E.card * (N*d).choose (A.card*d) ≤
      (E.image fun σ => hits σ A).card * Fintype.card (ForestPair d N) := by
  let C := E.image fun σ => hits σ A
  have hf (x : SlotMask d N) (hx : x ∈ C) :
      (E.filter fun σ => hits σ A = x).card * (N*d).choose (A.card*d) ≤
        Fintype.card (ForestPair d N) := by
    obtain ⟨τ, _, rfl⟩ := mem_image.mp hx
    let I : Finset (Fin N × Fin d) := A ×ˢ univ
    let J := slotsEquiv d N (hits τ A)
    have hi : I.card = A.card*d := by rw [card_product, card_univ, Fintype.card_fin]
    have hj : J.card = A.card*d := (card_slotsEquiv _).trans (hits_total _ _)
    have h := closure_fraction I J rfl (hi.trans hj.symm)
    rw [hi, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at h
    refine le_trans (Nat.mul_le_mul_right _ (card_le_card ?_)) h.le
    intro σ hσ
    have he := (mem_filter.mp hσ).2
    refine mem_filter.mpr ⟨mem_univ _, fun i => ?_⟩
    unfold J
    rw [← he, hits_slots]
    exact ⟨fun hh => mem_image_of_mem _ hh, fun hh => by
      obtain ⟨j,hj,hji⟩ := mem_image.mp hh
      exact σ.injective hji ▸ hj⟩
  have hh := card_eq_sum_card_fiberwise (s := E) (t := C)
    (f := fun σ => hits σ A) (fun σ hσ => mem_image_of_mem _ hσ)
  rw [hh, sum_mul]
  exact (sum_le_sum hf).trans_eq (sum_const_nat fun _ _ => rfl)

private theorem scaled_hits_bound (A : Finset (Fin N)) (E : Finset (ForestPair d N))
    (b a : ℝ) (ha : 0 ≤ a)
    (h : a * ((E.image fun σ => hits σ A).card : ℝ) ≤
      ((N*d).choose (A.card*d) : ℝ) * b) :
    a * (E.card : ℝ) ≤ Fintype.card (ForestPair d N) * b := by
  have hp := Nat.choose_pos (Nat.mul_le_mul_right d
    ((card_le_univ A).trans_eq (Fintype.card_fin N)))
  have hb := Nat.cast_le (α := ℝ) |>.mpr (hits_bound A E)
  rw [Nat.cast_mul, Nat.cast_mul] at hb
  apply le_of_mul_le_mul_left _ (Nat.cast_pos (α := ℝ) |>.mpr hp)
  linarith only [mul_le_mul_of_nonneg_left hb ha,
    mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) (Fintype.card (ForestPair d N)))]

/-- Union bound with an explicit common test cost. -/
private theorem union_cost {Ω I : Type} (E : Finset Ω) (S : Finset I)
    (f : I → Finset Ω) (a b : ℝ) (ha : 0 < a) (hs : (S.card : ℝ) ≤ a)
    (hb : 0 ≤ b) (he : ∀ e ∈ E, ∃ i ∈ S, e ∈ f i)
    (hf : ∀ i ∈ S, a * ((f i).card : ℝ) ≤ b) :
    (E.card : ℝ) ≤ b := by
  have hsub : E ⊆ S.biUnion f := fun e h => mem_biUnion.mpr (he e h)
  have hc := Nat.cast_le (α := ℝ) |>.mpr ((card_le_card hsub).trans card_biUnion_le)
  rw [Nat.cast_sum] at hc
  apply le_of_mul_le_mul_left _ ha
  refine (mul_le_mul_of_nonneg_left hc ha.le).trans ?_
  rw [mul_sum]
  refine (sum_le_sum hf).trans ?_
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hs hb

/-- The two necessary tests for retaining A and B in an induced forest.
The first test, crucially, depends only on A. -/
def passesCut (σ : ForestPair d N) (A B : Finset (Fin N)) : Prop :=
  N ≤ 2*B.card ∧
    (univ.filter fun i => (hits σ A i).card = 2).card ≤ 2*A.card ∧
    (∑ i ∈ B, (hits σ A i).card) ≤ 2*N

/-- A bad pairing for the specified orientation and retained size. -/
def cutEvent (d N k : ℕ) : Finset (ForestPair d N) :=
  univ.filter fun σ => ∃ A B : Finset (Fin N), A.card = k ∧ passesCut σ A B

/-- One bound per possible size of the smaller shore. -/
theorem forest_pair_first_moment (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ d : ℕ in atTop, ∃ c : ℝ, c < 0 ∧
      ∀ (N k : ℕ), 0 < N → k ≤ N →
        (4+ε)*log d / (d : ℝ)^2 ≤ (k : ℝ)/N →
        ((cutEvent d N k).card : ℝ) ≤ Fintype.card (ForestPair d N) *
          ((((N*d : ℕ) : ℝ) + 1) * exp (N*c)) := by
  filter_upwards [forest_mask_first_moment ε hε] with d hd
  obtain ⟨c, hc, hcc⟩ := hd
  refine ⟨c, hc, ?_⟩
  intro N k hN hk hcut
  let y := (k : ℝ)/N
  have hN' : 0 < (N : ℝ) := by positivity
  have hy : 0 ≤ y := by unfold y; positivity
  have hy' : y ≤ 1 := (div_le_one hN').mpr (by exact_mod_cast hk)
  have he : (k : ℝ) = N*y := (mul_div_cancel₀ _ hN'.ne').symm
  have hm := hcc N k y hk hy hy' he hcut
  let b := (((N*d : ℕ) : ℝ) + 1) * exp (N*c)
  have hs (A : Finset (Fin N)) (hA : A.card = k) (E : Finset (ForestPair d N)) :
      ∀ x ∈ E.image (fun σ => hits σ A), totalSlots x = k*d := by
    intro x hx
    obtain ⟨σ,_,rfl⟩ := mem_image.mp hx
    rw [hits_total, hA]
  have hb : ((N*d).choose (k*d) : ℝ) * b =
      (((N*d : ℕ) : ℝ) + 1) * ((N*d).choose (k*d) : ℝ) * exp (N*c) := by unfold b; ring
  rcases le_total (d*y) 16 with hdy | hdy
  · let f (A : Finset (Fin N)) := univ.filter fun σ : ForestPair d N =>
      (univ.filter fun i => (hits σ A i).card = 2).card ≤ 2*k
    refine union_cost _ (powersetCard k univ) f (N.choose k) _ (Nat.cast_pos.mpr
      (Nat.choose_pos hk)) (by rw [card_powersetCard, card_univ, Fintype.card_fin])
      (by positivity) ?_ ?_
    · intro σ hσ
      obtain ⟨A,B,hA,hAB⟩ := (mem_filter.mp hσ).2
      exact ⟨A, mem_powersetCard.mpr ⟨subset_univ _,hA⟩,
        mem_filter.mpr ⟨mem_univ _, hA ▸ hAB.2.1⟩⟩
    · intro A hA
      have hh := (mem_powersetCard.mp hA).2
      refine scaled_hits_bound A (f A) b _ (by positivity) ?_
      rw [hh, hb]
      apply (hm _ (hs A hh (f A))).1 hdy
      intro x hx
      obtain ⟨σ,hσ,rfl⟩ := mem_image.mp hx
      exact (mem_filter.mp hσ).2
  · let S := powersetCard k (univ : Finset (Fin N)) ×ˢ (univ : Finset (Finset (Fin N)))
    let f (p : Finset (Fin N) × Finset (Fin N)) :=
      univ.filter fun σ : ForestPair d N => passesCut σ p.1 p.2
    have hS : (S.card : ℝ) ≤ (4 : ℝ)^N := by
      have ht : S.card ≤ 4^N := by
        have hu := card_le_univ S
        rw [Fintype.card_prod, Fintype.card_finset, Fintype.card_fin, ← Nat.mul_pow] at hu
        exact hu
      exact_mod_cast ht
    refine union_cost _ S f ((4 : ℝ)^N) _ (by positivity) hS (by positivity) ?_ ?_
    · intro σ hσ
      obtain ⟨A,B,hA,hAB⟩ := (mem_filter.mp hσ).2
      exact ⟨(A,B), mem_product.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,hA⟩, mem_univ _⟩,
        mem_filter.mpr ⟨mem_univ _, hAB⟩⟩
    · rintro ⟨A,B⟩ hp
      have hh : A.card = k := (mem_powersetCard.mp (mem_product.mp hp).1).2
      by_cases hn : (f (A,B)).Nonempty
      · obtain ⟨τ,hτ⟩ := hn
        have hB : N ≤ 2*B.card := (mem_filter.mp hτ).2.1
        refine scaled_hits_bound A (f (A,B)) b _ (by positivity) ?_
        rw [hh, hb]
        apply (hm _ (hs A hh (f (A,B)))).2 hdy B hB
        intro x hx
        obtain ⟨σ,hσ,rfl⟩ := mem_image.mp hx
        exact (mem_filter.mp hσ).2.2.2
      · rw [not_nonempty_iff_eq_empty.mp hn, card_empty, Nat.cast_zero, mul_zero]
        positivity

#print axioms hits_bound
#print axioms forest_pair_first_moment

end
end Comb.Critical
