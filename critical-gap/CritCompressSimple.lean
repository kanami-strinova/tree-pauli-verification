import CritCompressPair
import Collision
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith

/-!
# A polynomial lower bound for simple bipartite configurations

Count ordered pairs of distinct ports at one vertex that lead to the same
opposite vertex. At least half of the permutations have at most (2 * (d*d)) such
pairs. A swap eliminating a pair can be chosen without creating new ones.
-/

namespace Comb.Critical.Pair
open Finset
set_option autoImplicit false

variable {A : Type} {d : ℕ} [Fintype A] [DecidableEq A]

private abbrev parallel (σ : Equiv.Perm (Pin A d)) (i j : Pin A d) : Prop :=
  i ≠ j ∧ (σ i).1 = (σ j).1

private def clashes (σ : Equiv.Perm (Pin A d)) : Finset (Pin A d × Fin d) :=
  univ.filter fun x => parallel σ x.1 (x.1.1, x.2)

private def atMost (A : Type) (d : ℕ) [Fintype A] [DecidableEq A] (k : ℕ) :
    Finset (Equiv.Perm (Pin A d)) := univ.filter fun σ => (clashes σ).card ≤ k

private theorem mem_clashes (σ : Equiv.Perm (Pin A d)) (x : Pin A d × Fin d) :
    x ∈ clashes σ ↔ parallel σ x.1 (x.1.1, x.2) :=
  mem_filter.trans (and_iff_right (mem_univ _))

/-- After swapping the second port with a variable port, a collision
requires that the variable port lead to one of d specific right ports. -/
private theorem swap_sum (σ : Equiv.Perm (Pin A d)) (i j : Pin A d) :
    (∑ p, if parallel (σ * Equiv.swap j p) i j then 1 else 0) ≤ d := by
  rw [← card_filter]
  let f := fun k : Fin d => σ.symm ((σ i).1, k)
  have hs : (univ.filter fun p => parallel (σ * Equiv.swap j p) i j) ⊆ univ.image f := by
    intro p hp
    obtain ⟨hij, he⟩ := (mem_filter.mp hp).2
    have heq : (σ p).1 = (σ i).1 := by
      by_cases hip : i = p
      · rw [hip]
      rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
        Equiv.swap_apply_of_ne_of_ne hij hip, Equiv.swap_apply_left] at he
      exact he.symm
    refine mem_image.mpr ⟨(σ p).2, mem_univ _, ?_⟩
    unfold f
    rw [← heq, Prod.mk.eta, σ.symm_apply_apply]
  exact (card_le_card hs).trans (card_image_le.trans (by rw [card_univ, Fintype.card_fin]))

/-- Swapping the second port with a fixed port permutes the sample space. -/
private theorem pair_sum (i j : Pin A d) :
    Fintype.card (Pin A d) *
        (∑ σ : Equiv.Perm (Pin A d), if parallel σ i j then 1 else 0) ≤
      Fintype.card (Equiv.Perm (Pin A d)) * d := by
  calc
    _ = ∑ p, ∑ σ : Equiv.Perm (Pin A d),
        if parallel (σ * Equiv.swap j p) i j then 1 else 0 := by
      symm
      apply sum_const_nat
      intro p _
      exact Equiv.sum_comp (Equiv.mulRight (Equiv.swap j p))
        (fun σ => if parallel σ i j then (1 : ℕ) else 0)
    _ ≤ ∑ _σ : Equiv.Perm (Pin A d), d := by
      rw [sum_comm]
      exact sum_le_sum fun σ _ => swap_sum σ i j
    _ = _ := sum_const_nat fun _ _ => rfl

private theorem few_clashes (hpos : 0 < Fintype.card (Pin A d)) :
    Fintype.card (Equiv.Perm (Pin A d)) ≤ 2 * (atMost A d (2 * (d*d))).card := by
  rw [← Nat.zero_add (2 * (d*d))]
  refine half_le_twice_excess (fun σ : Equiv.Perm (Pin A d) => (clashes σ).card)
    0 (d*d) (fun _ => Nat.zero_le _) ?_
  refine Nat.le_of_mul_le_mul_left (c := Fintype.card (Pin A d)) ?_ hpos
  simp only [clashes, card_filter]
  rw [sum_comm, mul_sum]
  calc
    _ ≤ ∑ _x : Pin A d × Fin d, Fintype.card (Equiv.Perm (Pin A d)) * d :=
      sum_le_sum fun x _ => pair_sum x.1 (x.1.1, x.2)
    _ = _ := by
      rw [sum_const_nat (m := Fintype.card (Equiv.Perm (Pin A d)) * d) (fun _ _ => rfl),
        card_univ, Fintype.card_prod, Fintype.card_fin]
      ring

/-- At most (d*d) choices send a repeated label to the first vertex, and
at most (d*d) choices send a repeated label to the second vertex. -/
private theorem find_partner (σ : Equiv.Perm (Pin A d)) (i : Pin A d)
    (hsize : (2 * (d*d)) < Fintype.card (Pin A d)) :
    ∃ p : Pin A d, (∀ x : Pin A d, x.1 = i.1 → (σ x).1 ≠ (σ p).1) ∧
      (∀ x : Pin A d, x.1 = p.1 → (σ x).1 ≠ (σ i).1) := by
  let f := fun kl : Fin d × Fin d => σ.symm ((σ (i.1, kl.1)).1, kl.2)
  let g := fun kl : Fin d × Fin d => ((σ.symm ((σ i).1, kl.1)).1, kl.2)
  let S := univ.image f ∪ univ.image g
  have hs : S.card ≤ (2 * (d*d)) := by
    apply (card_union_le _ _).trans
    exact (Nat.add_le_add card_image_le card_image_le).trans (by
      rw [card_univ, Fintype.card_prod, Fintype.card_fin, two_mul])
  obtain ⟨p, hp⟩ : ∃ p, p ∉ S := by
    by_contra! hh
    have hsub : univ ⊆ S := fun x _ => hh x
    exact (not_le_of_gt hsize) ((card_le_card hsub).trans hs)
  refine ⟨p, ?_, ?_⟩
  · intro x hx he
    apply hp
    refine mem_union_left _ (mem_image.mpr ⟨(x.2, (σ p).2), mem_univ _, ?_⟩)
    change σ.symm ((σ (i.1, x.2)).1, (σ p).2) = p
    rw [← hx, Prod.mk.eta, he, Prod.mk.eta, σ.symm_apply_apply]
  · intro x hx he
    apply hp
    refine mem_union_right _ (mem_image.mpr ⟨((σ x).2, p.2), mem_univ _, ?_⟩)
    change ((σ.symm ((σ i).1, (σ x).2)).1, p.2) = p
    rw [← he, Prod.mk.eta, σ.symm_apply_apply, hx, Prod.mk.eta]

omit [Fintype A] in
private theorem swap_clean (σ : Equiv.Perm (Pin A d)) (i p : Pin A d)
    (h : ∀ x : Pin A d, x.1 = i.1 → (σ x).1 ≠ (σ p).1)
    (y : Pin A d) (hy : y.1 = i.1) : ¬ parallel (σ * Equiv.swap i p) i y := by
  rintro ⟨hne, he⟩
  have hyp : y ≠ p := fun hyp => h y hy (by rw [hyp])
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.swap_apply_left,
    Equiv.swap_apply_of_ne_of_ne hne.symm hyp] at he
  exact h y hy he.symm

/-- A swap removes one prescribed collision and creates none. The witness
`j` is the other copy of the parallel edge, untouched by the swap. -/
private theorem repair_with_witness (σ : Equiv.Perm (Pin A d)) (hsize : (2 * (d*d)) < Fintype.card (Pin A d))
    (hne : (clashes σ).Nonempty) :
    ∃ i p : Pin A d, (clashes (σ * Equiv.swap i p)).card < (clashes σ).card ∧
      ∃ j : Pin A d, j.1 = i.1 ∧ j ≠ i ∧ j ≠ p ∧ (σ j).1 = (σ i).1 := by
  obtain ⟨⟨i, k⟩, hk⟩ := hne
  obtain ⟨p, hi, hp⟩ := find_partner σ i hsize
  let τ := σ * Equiv.swap i p
  have hfix (x y : Pin A d) (hxy : y.1 = x.1) (hpar : parallel τ x y) : τ x = σ x := by
    have hxi : x ≠ i := by
      rintro rfl
      exact swap_clean σ x p hi y hxy hpar
    have hxp : x ≠ p := by
      rintro rfl
      have hclean := swap_clean σ x i hp y hxy
      rw [Equiv.swap_comm x i] at hclean
      exact hclean hpar
    unfold τ
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hxi hxp]
  have hsub : clashes τ ⊆ clashes σ := by
    intro z hz
    have hz' := (mem_clashes τ z).mp hz
    refine (mem_clashes σ z).mpr ⟨hz'.1, ?_⟩
    have hrev : parallel τ (z.1.1, z.2) z.1 := ⟨hz'.1.symm, hz'.2.symm⟩
    rw [← hfix z.1 (z.1.1, z.2) rfl hz', ← hfix (z.1.1, z.2) z.1 rfl hrev]
    exact hz'.2
  have hpair := (mem_clashes σ (i, k)).mp hk
  refine ⟨i, p, card_lt_card ((ssubset_iff_of_subset hsub).mpr ⟨(i, k), hk, ?_⟩),
    (i.1, k), rfl, hpair.1.symm, fun h => hi (i.1, k) rfl (by rw [h]), hpair.2.symm⟩
  exact fun hh => swap_clean σ i p hi (i.1, k) rfl ((mem_clashes τ (i, k)).mp hh)

private theorem repair (σ : Equiv.Perm (Pin A d)) (hsize : (2 * (d*d)) < Fintype.card (Pin A d))
    (hne : (clashes σ).Nonempty) :
    ∃ i p : Pin A d, (clashes (σ * Equiv.swap i p)).card < (clashes σ).card := by
  obtain ⟨i, p, h, _⟩ := repair_with_witness σ hsize hne
  exact ⟨i, p, h⟩

/-- The two ports of a swap suffice to recover the previous permutation.
When no repair is needed, use a swap with two identical ports. The argument
works inside any class of configurations closed under a choice of repairs. -/
private theorem repair_count_for (hsize : (2 * (d*d)) < Fintype.card (Pin A d)) (k : ℕ)
    (P : Equiv.Perm (Pin A d) → Prop) [DecidablePred P]
    (step : ∀ σ, P σ → (clashes σ).Nonempty →
      ∃ i p : Pin A d, (clashes (σ * Equiv.swap i p)).card < (clashes σ).card ∧
        P (σ * Equiv.swap i p)) :
    ((atMost A d k).filter P).card ≤
      #{σ : Equiv.Perm (Pin A d) | SimpleConfig σ ∧ P σ} * (Fintype.card (Pin A d) ^ 2) ^ k := by
  induction k with
  | zero =>
    rw [pow_zero, Nat.mul_one]
    refine card_le_card fun σ hh => ?_
    obtain ⟨hσ, hP⟩ := mem_filter.mp hh
    refine mem_filter.mpr ⟨mem_univ _, ?_, hP⟩
    have he := card_eq_zero.mp (Nat.eq_zero_of_le_zero (mem_filter.mp hσ).2)
    intro i k l hkl
    by_contra hne
    have hb : ((i, k), l) ∈ clashes σ :=
      (mem_clashes σ _).mpr ⟨fun h => hne (congrArg Prod.snd h), hkl⟩
    simp [he] at hb
  | succ k ih =>
    let f := fun z : Equiv.Perm (Pin A d) × (Pin A d × Pin A d) =>
      z.1 * Equiv.swap z.2.1 z.2.2
    have hsub : (atMost A d (k + 1)).filter P ⊆ (((atMost A d k).filter P) ×ˢ univ).image f := by
      intro σ hh
      obtain ⟨hσ, hP⟩ := mem_filter.mp hh
      have hcard : (clashes σ).card ≤ k + 1 := (mem_filter.mp hσ).2
      by_cases h : (clashes σ).card ≤ k
      · obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card (Pin A d) by omega)
        refine mem_image.mpr ⟨(σ, i, i), mem_product.mpr
          ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, h⟩, hP⟩, mem_univ _⟩, ?_⟩
        change σ * Equiv.swap i i = σ
        rw [Equiv.swap_self, ← Equiv.Perm.one_def, mul_one]
      · obtain ⟨i, p, hp, hnew⟩ := step σ hP (card_pos.mp (by omega))
        refine mem_image.mpr ⟨(σ * Equiv.swap i p, i, p), mem_product.mpr
          ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, Nat.le_of_lt_succ (hp.trans_le hcard)⟩,
            hnew⟩, mem_univ _⟩, ?_⟩
        change σ * Equiv.swap i p * Equiv.swap i p = σ
        rw [mul_assoc, Equiv.swap_mul_self, mul_one]
    refine ((card_le_card hsub).trans card_image_le).trans ?_
    rw [card_product, card_univ, Fintype.card_prod, ← Nat.pow_two, Nat.pow_succ _ k,
      ← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ ih

private theorem repair_count (hsize : (2 * (d*d)) < Fintype.card (Pin A d)) (k : ℕ) :
    (atMost A d k).card ≤
      #{σ : Equiv.Perm (Pin A d) | SimpleConfig σ} * (Fintype.card (Pin A d) ^ 2) ^ k := by
  have h := repair_count_for hsize k (fun _ => True) (by
    intro σ _ hσ
    obtain ⟨i, p, hp⟩ := repair σ hsize hσ
    exact ⟨i, p, hp, trivial⟩)
  simpa using h

/-- At least one in 2 N^(4d²) configurations is simple, with N ports per side. -/
theorem simple_polynomial (hsize : (2 * (d*d)) < Fintype.card (Pin A d)) :
    (Fintype.card (Pin A d)).factorial ≤
      #{σ : Pin A d ≃ Pin A d | SimpleConfig σ} * (2 * (Fintype.card (Pin A d) ^ 2) ^ (2 * (d*d))) := by
  rw [← Fintype.card_perm]
  refine (few_clashes (by omega : 0 < Fintype.card (Pin A d))).trans ?_
  rw [Nat.mul_left_comm _ 2]
  exact Nat.mul_le_mul_left _ (repair_count hsize (2 * (d*d)))


#print axioms simple_polynomial
end Comb.Critical.Pair

