import CritForestPair
import CritCompressPair

/-!
# Switching estimate in the simple pairing model

A bound conditioned on simplicity at every step works even for sets of
bounded size. No polynomial loss in the number of vertices is incurred.
-/

namespace Comb.Critical.Repair
open Finset Filter Real
open scoped Classical Topology
noncomputable section
set_option autoImplicit false

variable {d N : ℕ}
abbrev Port (d N : ℕ) := Fin N × Fin d

/-- Keep the exposed ports fixed and forbid endpoints that would create
a repeated neighbour at either of the switched vertices. -/
def valid (σ : ForestPair d N) (I : Finset (Port d N)) (i : Port d N) :=
  let f := fun kl : Fin d × Fin d => σ.symm ((σ (i.1, kl.1)).1, kl.2)
  let g := fun kl : Fin d × Fin d => ((σ.symm ((σ i).1, kl.1)).1, kl.2)
  (I ∪ (univ.image f ∪ univ.image g))ᶜ

theorem many_valid (σ : ForestPair d N) (I : Finset (Port d N)) (i : Port d N)
    (h : 2*(I.card + 2*(d*d)) ≤ N*d) :
    N*d ≤ 2*(valid σ I i).card := by
  unfold valid
  dsimp only
  have ht : ∀ S : Finset (Port d N), S.card + Sᶜ.card = N*d := by
    intro S
    rw [card_add_card_compl, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  have hl (f g : Fin d × Fin d → Port d N) :
      N*d ≤ 2*(I ∪ (univ.image f ∪ univ.image g))ᶜ.card := by
    have hu := card_union_le I (univ.image f ∪ univ.image g)
    have hs := (card_union_le (univ.image f) (univ.image g)).trans
      (Nat.add_le_add card_image_le card_image_le)
    rw [card_univ, Fintype.card_prod, Fintype.card_fin] at hs
    specialize ht (I ∪ (univ.image f ∪ univ.image g))
    omega
  exact hl _ _

private theorem switch_simple (σ : ForestPair d N) (hs : Pair.SimpleConfig σ)
    (I : Finset (Port d N)) (i p : Port d N) (hp : p ∈ valid σ I i) :
    Pair.SimpleConfig (σ * Equiv.swap i p) := by
  have hn := mem_compl.mp hp
  have hi (x : Port d N) (hx : x.1 = i.1) : (σ x).1 ≠ (σ p).1 := by
    intro he
    apply hn
    refine mem_union_right _ (mem_union_left _ (mem_image.mpr
      ⟨(x.2, (σ p).2), mem_univ _, ?_⟩))
    change σ.symm ((σ (i.1, x.2)).1, (σ p).2) = p
    rw [← hx, Prod.mk.eta, he, Prod.mk.eta, σ.symm_apply_apply]
  have hj (x : Port d N) (hx : x.1 = p.1) : (σ x).1 ≠ (σ i).1 := by
    intro he
    apply hn
    refine mem_union_right _ (mem_union_right _ (mem_image.mpr
      ⟨((σ x).2, p.2), mem_univ _, ?_⟩))
    change ((σ.symm ((σ i).1, (σ x).2)).1, p.2) = p
    rw [← he, Prod.mk.eta, σ.symm_apply_apply, hx, Prod.mk.eta]
  let τ := σ * Equiv.swap i p
  have fix (x y : Port d N) (hxy : y.1 = x.1) (hne : x ≠ y)
      (he : (τ x).1 = (τ y).1) : τ x = σ x := by
    have hxi : x ≠ i := by
      rintro rfl
      have hyp : y ≠ p := fun h => hi y hxy (by rw [h])
      unfold τ at he
      rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.swap_apply_left,
        Equiv.swap_apply_of_ne_of_ne hne.symm hyp] at he
      exact hi y hxy he.symm
    have hxp : x ≠ p := by
      rintro rfl
      have hyi : y ≠ i := fun h => hj y hxy (by rw [h])
      unfold τ at he
      rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.swap_apply_right,
        Equiv.swap_apply_of_ne_of_ne hyi hne.symm] at he
      exact hj y hxy he.symm
    rw [show τ = σ * Equiv.swap i p by rfl, Equiv.Perm.mul_apply,
      Equiv.swap_apply_of_ne_of_ne hxi hxp]
  intro j a b he
  by_contra hne
  have hn' : (j,a) ≠ (j,b) := fun h => hne (congrArg Prod.snd h)
  have ha := fix (j,a) (j,b) rfl hn' he
  have hb := fix (j,b) (j,a) rfl hn'.symm he.symm
  apply hne
  apply hs j
  exact (congrArg Prod.fst ha).symm.trans (he.trans (congrArg Prod.fst hb))

/-- Prescribed left ports must land in B. -/
def lands (I : Finset (Port d N)) (B : Finset (Fin N)) :=
  univ.filter fun σ : ForestPair d N => Pair.SimpleConfig σ ∧ ∀ i ∈ I, (σ i).1 ∈ B

theorem lands_step (I : Finset (Port d N)) (B : Finset (Fin N)) (i : Port d N)
    (hi : i ∉ I) (h : 2*(I.card + 2*(d*d)) ≤ N*d) :
    (lands (insert i I) B).card * (N*d) ≤ (lands I B).card * (2*B.card*d) := by
  let E := lands (insert i I) B
  let F : Finset (ForestPair d N × Port d N) := lands I B ×ˢ (B ×ˢ univ)
  let recov (z : ForestPair d N × Port d N) : Σ _ : ForestPair d N, Port d N :=
    let p := z.1.symm z.2
    ⟨z.1 * Equiv.swap i p, p⟩
  have hsub : E.sigma (fun σ => valid σ I i) ⊆ F.image recov := by
    rintro ⟨σ,p⟩ hz
    obtain ⟨he,hp⟩ := mem_sigma.mp hz
    obtain ⟨hs,hl⟩ := (mem_filter.mp he).2
    let τ := σ * Equiv.swap i p
    have ht : τ ∈ lands I B := by
      refine mem_filter.mpr ⟨mem_univ _,switch_simple σ hs I i p hp,?_⟩
      intro j hj
      have hji : j ≠ i := fun h => hi (h ▸ hj)
      have hjp : j ≠ p := fun h => (mem_compl.mp hp) (mem_union_left _ (h ▸ hj))
      unfold τ
      rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hji hjp]
      exact hl j (mem_insert_of_mem hj)
    refine mem_image.mpr ⟨(τ,σ i),mem_product.mpr ⟨ht, mem_product.mpr
      ⟨hl _ (mem_insert_self _ _),mem_univ _⟩⟩,?_⟩
    have hinv : τ.symm (σ i) = p := τ.symm_apply_eq.mpr (by simp [τ])
    dsimp only [recov]
    rw [hinv, show τ * Equiv.swap i p = σ by
      unfold τ; rw [mul_assoc, Equiv.swap_mul_self, mul_one]]
  calc
    _ = ∑ _σ ∈ E, N*d := (sum_const_nat fun _ _ => rfl).symm
    _ ≤ ∑ σ ∈ E, 2*(valid σ I i).card := sum_le_sum fun σ _ => many_valid σ I i h
    _ = 2*(E.sigma fun σ => valid σ I i).card := by rw [← mul_sum, card_sigma]
    _ ≤ 2 * F.card := Nat.mul_le_mul_left _ ((card_le_card hsub).trans card_image_le)
    _ = _ := by
      unfold F
      rw [card_product, card_product, card_univ, Fintype.card_fin]
      ring

theorem lands_bound (I : Finset (Port d N)) (B : Finset (Fin N))
    (hd : 0 < d) (hN : 0 < N) (h : 2*(I.card + 2*(d*d)) ≤ N*d) :
    ((lands I B).card : ℝ) ≤ Fintype.card (Pair.Cfg (Fin N) d) *
      (2*(B.card : ℝ)/N)^I.card := by
  induction I using Finset.induction_on with
  | empty =>
    simp only [lands, not_mem_empty, false_implies, implies_true, and_true, card_empty, pow_zero,
      mul_one, ← Fintype.card_subtype]
    exact le_rfl
  | @insert i I hi ih =>
    rw [card_insert_of_not_mem hi] at h ⊢
    have hh : 2*(I.card + 2*(d*d)) ≤ N*d := by omega
    have he := lands_step I B i hi hh
    have ht : ((lands (insert i I) B).card : ℝ) * N * d ≤
        ((lands I B).card : ℝ) * (2*B.card) * d := by
      rw [mul_assoc, mul_assoc ((lands I B).card : ℝ)]
      exact_mod_cast he
    have hs := le_of_mul_le_mul_right ht (by positivity : 0 < (d : ℝ))
    rw [pow_succ, ← mul_assoc]
    refine le_trans (b := ((lands I B).card : ℝ) * (2*B.card/N)) ?_
      (mul_le_mul_of_nonneg_right (ih hh) (by positivity))
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
    exact hs

#print axioms lands_step
#print axioms lands_bound

end
end Comb.Critical.Repair
