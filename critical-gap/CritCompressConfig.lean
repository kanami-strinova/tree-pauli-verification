import CritCompressPair
import Internal
import Extension

namespace Comb.Critical.Pair
open Finset
noncomputable section
set_option autoImplicit false
variable {A : Type} {d : ℕ} [Fintype A] [DecidableEq A]

variable (C : Finset (A ⊕ A))

def cfgMask (σ : Cfg A d) (i : C) := univ.filter fun k => nbr σ i k ∈ C

abbrev CL := {i : A // Sum.inl i ∈ C}
abbrev CR := {i : A // Sum.inr i ∈ C}

def leftC (i : CL C) : C := ⟨.inl i.val,i.property⟩
def rightC (i : CR C) : C := ⟨.inr i.val,i.property⟩

variable (s : C → Finset (Fin d))

abbrev LS (i : CL C) := ↥(s (leftC C i))
abbrev RS (i : CR C) := ↥(s (rightC C i))
def lp (p : Sigma (LS C s)) : Pin A d := (p.1.val,p.2.val)
def rp (p : Sigma (RS C s)) : Pin A d := (p.1.val,p.2.val)
def extendsCfg (σ : Cfg A d) (e : Sigma (LS C s) ≃ Sigma (RS C s)) :=
  ∀ p, σ.val (lp C s p) = rp C s (e p)

variable (z : C → ZMod 2) (a : C → CoreBits (A ⊕ A))

def restrictedPairs := goodPairs (LS C s) (RS C s)
  (a ∘ leftC C) (fun i k => z (leftC C i) * a (leftC C i) k)
  (a ∘ rightC C) (fun i k => z (rightC C i) * a (rightC C i) k)

def sparseLabel : Prop :=
  lowCollision (id : Sigma (LS C s) ⊕ Sigma (RS C s) → _)
    (d * Nat.sqrt (Fintype.card (A ⊕ A)))
    (Sum.elim (start (LS C s) (a ∘ leftC C)) (start (RS C s) (a ∘ rightC C)))

end
end Comb.Critical.Pair


/-!
# Induced subgraphs of simple bipartite configurations

Numbered ports at a vertex correspond bijectively to its neighbours.
The subset of internal ports gives the induced degrees, the restricted
matching, and the same functions of the half-edge labels as those used
in the graph definition of a table.
-/

namespace Comb.Critical.Pair
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
variable {A : Type} {d : ℕ}

variable (C : Finset (A ⊕ A)) (s : C → Finset (Fin d))

def cfgSides : CL C ⊕ CR C ≃ C where
  toFun := Sum.elim (leftC C) (rightC C)
  invFun
    | ⟨.inl i, hi⟩ => .inl ⟨i, hi⟩
    | ⟨.inr i, hi⟩ => .inr ⟨i, hi⟩
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with ⟨i|i, _⟩ <;> rfl

theorem lp_injective : Function.Injective (lp C s) := by
  rintro ⟨⟨i, hi⟩, ⟨k, hk⟩⟩ ⟨⟨j, hj⟩, ⟨l, hl⟩⟩ h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
  rfl

theorem rp_injective : Function.Injective (rp C s) := by
  rintro ⟨⟨i, hi⟩, ⟨k, hk⟩⟩ ⟨⟨j, hj⟩, ⟨l, hl⟩⟩ h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
  rfl

variable [DecidableEq A]

variable [Fintype A]

theorem cfgSides_card : Fintype.card (CL C) + Fintype.card (CR C) = C.card := by
  rw [← Fintype.card_sum, Fintype.card_congr (cfgSides C), Fintype.card_coe]

section Restriction

omit [Fintype A]

variable (σ : Cfg A d)

/-- Follow a matched internal left port to its right port. -/
private def cfgLR (u : Sigma (LS C (cfgMask C σ))) : Sigma (RS C (cfgMask C σ)) := by
  let p := σ.val (lp C (cfgMask C σ) u)
  have hp : Sum.inr p.1 ∈ C := (mem_filter.mp u.2.property).2
  refine ⟨⟨p.1, hp⟩, p.2, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
  change Sum.inl (σ.val.symm (p.1, p.2)).1 ∈ C
  rw [Prod.mk.eta, show σ.val.symm p = lp C (cfgMask C σ) u from σ.val.symm_apply_apply _]
  exact u.1.property

private def cfgRL (u : Sigma (RS C (cfgMask C σ))) : Sigma (LS C (cfgMask C σ)) := by
  let p := σ.val.symm (rp C (cfgMask C σ) u)
  have hp : Sum.inl p.1 ∈ C := (mem_filter.mp u.2.property).2
  refine ⟨⟨p.1, hp⟩, p.2, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
  change Sum.inr (σ.val (p.1, p.2)).1 ∈ C
  rw [Prod.mk.eta, show σ.val p = rp C (cfgMask C σ) u from σ.val.apply_symm_apply _]
  exact u.1.property

def cfgRestricted : Sigma (LS C (cfgMask C σ)) ≃ Sigma (RS C (cfgMask C σ)) where
  toFun := cfgLR C σ
  invFun := cfgRL C σ
  left_inv u := lp_injective C _ (σ.val.symm_apply_apply (lp C (cfgMask C σ) u))
  right_inv u := rp_injective C _ (σ.val.apply_symm_apply (rp C (cfgMask C σ) u))

theorem cfg_restricted_extends : extendsCfg C (cfgMask C σ) σ (cfgRestricted C σ) :=
  fun _ => rfl

private def internalNeighbor (i : C) (k : cfgMask C σ i) : C :=
  ⟨nbr σ i k, (mem_filter.mp k.property).2⟩

theorem cfg_mask_card (i : C) :
    (cfgMask C σ i).card = (C ∩ cfgGraph σ i).card := by
  have he : (cfgMask C σ i).image (nbr σ i) = C ∩ cfgGraph σ i := by
    ext j
    simp only [cfgMask, cfgGraph, mem_image, mem_inter, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨k, hk, rfl⟩
      exact ⟨hk, k, rfl⟩
    · rintro ⟨hj, k, rfl⟩
      exact ⟨k, hj, rfl⟩
  rw [← he, card_image_of_injective _ (nbr_injective σ i)]

private theorem sum_internal {B : Type} [AddCommMonoid B] (i : C) (f : C → B) :
    ∑ k : cfgMask C σ i, f (internalNeighbor C σ i k) =
      ∑ j ∈ (C ∩ cfgGraph σ i).subtype (· ∈ C), f j := by
  refine sum_bij (fun k _ => internalNeighbor C σ i k) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro k _
    exact mem_subtype.mpr (mem_inter.mpr ⟨(mem_filter.mp k.property).2,
      mem_image.mpr ⟨k.val, mem_univ _, rfl⟩⟩)
  · intro k _ l _ h
    exact Subtype.ext (nbr_injective σ i (congrArg Subtype.val h))
  · intro j hj
    obtain ⟨k, _, hk⟩ := mem_image.mp (mem_inter.mp (mem_subtype.mp hj)).2
    have hm : nbr σ i k ∈ C := hk.symm ▸ j.property
    exact ⟨⟨k, mem_filter.mpr ⟨mem_univ _, hm⟩⟩, mem_univ _, Subtype.ext hk⟩

end Restriction

private def cfgOrigin : Sigma (LS C s) ⊕ Sigma (RS C s) → C :=
  Sum.elim (fun p => leftC C p.1) (fun p => rightC C p.1)

/-- Each class of originating vertices gives the same count of half-edges
whether counted with graph incidences or with numbered internal ports. -/
private theorem cfg_filter (σ : Cfg A d) (p : C → Prop) [DecidablePred p] :
    #{t | p (cfgOrigin C (cfgMask C σ) t)} =
      #{t : ports (cfgGraph σ) C | p t.val.1} := by
  have h (i : C) : (∑ _k : cfgMask C σ i, if p i then 1 else 0) =
      if p i then (C ∩ cfgGraph σ i).card else 0 := by
    by_cases hi : p i <;> simp [hi, cfg_mask_card]
  rw [port_filter_card, card_filter, sum_filter, ← (cfgSides C).sum_comp,
    Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sigma, Fintype.sum_sigma]
  exact congrArg₂ (· + ·) (sum_congr rfl fun i _ => h (leftC C i))
    (sum_congr rfl fun i _ => h (rightC C i))

private theorem cfg_sparse (σ : Cfg A d) (a : C → CoreBits (A ⊕ A))
    (hc : lowCollision (fun t : ports (cfgGraph σ) C => t.val.1)
      (d * Nat.sqrt (Fintype.card (A ⊕ A))) a) :
    sparseLabel C (cfgMask C σ) a := by
  have hcard : Fintype.card (Sigma (LS C (cfgMask C σ)) ⊕ Sigma (RS C (cfgMask C σ))) =
      Fintype.card (ports (cfgGraph σ) C) := by
    simpa using cfg_filter C σ (fun _ => True)
  have horigin : Sum.elim (start (LS C (cfgMask C σ)) (a ∘ leftC C))
      (start (RS C (cfgMask C σ)) (a ∘ rightC C)) = a ∘ cfgOrigin C (cfgMask C σ) := by
    funext u
    cases u <;> rfl
  unfold sparseLabel
  rw [horigin]
  simp only [lowCollision, collision_eq_sum_sq, hcard, id_eq, Function.comp_apply] at hc ⊢
  have heq (b : CoreBits (A ⊕ A)) :
      #{t | a (cfgOrigin C (cfgMask C σ) t) = b} =
      #{t : ports (cfgGraph σ) C | a t.val.1 = b} :=
    cfg_filter C σ (fun i => a i = b)
  simp_rw [heq]
  exact hc

private theorem cfg_pair (σ : Cfg A d) (z : C → ZMod 2) (a : C → CoreBits (A ⊕ A))
    (ha : a ∈ coreTables (cfgGraph σ) d C z) :
    cfgRestricted C σ ∈ restrictedPairs C (cfgMask C σ) z a := by
  have h (i : C) (b : Fin (coreSamples (Fintype.card (A ⊕ A)))) :
      (∑ k : cfgMask C σ i, a (internalNeighbor C σ i k) b) = z i * a i b :=
    (sum_internal C σ i (fun j => a j b)).trans ((mem_filter.mp ha).2.1 i b)
  refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
  · intro i
    funext b
    rw [sum_apply]
    exact h (leftC C i) b
  · intro i
    funext b
    rw [sum_apply]
    exact h (rightC C i) b

/-- Every graph table appears among the restricted matchings for its
actual mask and labels. This direction suffices for an upper bound. -/
theorem cfg_witness (z : C → ZMod 2) (a : C → CoreBits (A ⊕ A)) (σ : Cfg A d)
    (he : cfgMask C σ = s) (hmin : ∀ i ∈ C, 2 ≤ (C ∩ cfgGraph σ i).card)
    (ha : a ∈ coreTables (cfgGraph σ) d C z) :
    (∀ i, 2 ≤ (s i).card) ∧ sparseLabel C s a ∧
      ∃ e ∈ restrictedPairs C s z a, extendsCfg C s σ e := by
  subst s
  refine ⟨?_, cfg_sparse C σ a (mem_filter.mp ha).2.2, cfgRestricted C σ,
    cfg_pair C σ z a ha, cfg_restricted_extends C σ⟩
  intro i
  rw [cfg_mask_card]
  exact hmin i i.property


#print axioms cfg_witness
#print axioms cfgSides_card
#print axioms lp_injective
#print axioms rp_injective

end
end Comb.Critical.Pair


