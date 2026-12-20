import CritCompressWhp
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Prod

namespace Comb.Critical.Pair

/-- A fixed number of labelled ports at each vertex on one side of the bipartition. -/
abbrev Pin (A : Type) (d : ℕ) := A × Fin d

/-- No two edges at a left vertex lead to the same right vertex. -/
def SimpleConfig {A : Type} {d : ℕ} (σ : Pin A d ≃ Pin A d) : Prop :=
  ∀ i : A, Function.Injective (fun k : Fin d => (σ (i, k)).1)

instance {A : Type} {d : ℕ} [Fintype A] [DecidableEq A] (σ : Pin A d ≃ Pin A d) :
    Decidable (SimpleConfig σ) := by
  unfold SimpleConfig Function.Injective
  exact inferInstance

end Comb.Critical.Pair


namespace Comb.Critical.Pair
open Finset
noncomputable section
set_option autoImplicit false
variable {A : Type} {d : ℕ} [Fintype A] [DecidableEq A]

abbrev Cfg (A : Type) (d : ℕ) := {σ : Pin A d ≃ Pin A d // SimpleConfig σ}

def nbr (σ : Cfg A d) : A ⊕ A → Fin d → A ⊕ A
  | .inl i, k => .inr (σ.val (i,k)).1
  | .inr j, k => .inl (σ.val.symm (j,k)).1

def cfgGraph (σ : Cfg A d) (i : A ⊕ A) := univ.image (nbr σ i)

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

private theorem cfg_reverse (σ : Cfg A d) : SimpleConfig σ.val.symm := by
  intro j k l h
  obtain ⟨i, a, ha⟩ : ∃ i a, σ.val.symm (j, k) = (i, a) :=
    ⟨(σ.val.symm (j,k)).1, (σ.val.symm (j,k)).2, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, σ.val.symm (j, l) = (i, b) := by
    refine ⟨(σ.val.symm (j, l)).2, Prod.ext ?_ rfl⟩
    have hi : (σ.val.symm (j, k)).1 = i := congrArg Prod.fst ha
    exact h.symm.trans hi
  have ea : σ.val (i, a) = (j, k) := σ.val.symm_apply_eq.mp ha |>.symm
  have eb : σ.val (i, b) = (j, l) := σ.val.symm_apply_eq.mp hb |>.symm
  have hab : a = b := σ.property i ((congrArg Prod.fst ea).trans (congrArg Prod.fst eb).symm)
  subst b
  exact congrArg Prod.snd (ea.symm.trans eb)

theorem nbr_injective (σ : Cfg A d) (i : A ⊕ A) : Function.Injective (nbr σ i) := by
  cases i with
  | inl i => exact fun _ _ h => σ.property i (Sum.inr.inj h)
  | inr i => exact fun _ _ h => cfg_reverse σ i (Sum.inl.inj h)

variable [DecidableEq A]

private theorem cfg_adj (σ : Cfg A d) (i j : A) :
    Sum.inr j ∈ cfgGraph σ (.inl i) ↔ Sum.inl i ∈ cfgGraph σ (.inr j) := by
  constructor
  · intro h
    obtain ⟨k, _, hk⟩ := mem_image.mp h
    have he : (σ.val (i,k)).1 = j := Sum.inr.inj hk
    subst j
    exact mem_image.mpr ⟨(σ.val (i,k)).2, mem_univ _, by simp [nbr]⟩
  · intro h
    obtain ⟨k, _, hk⟩ := mem_image.mp h
    have he : (σ.val.symm (j,k)).1 = i := Sum.inl.inj hk
    subst i
    exact mem_image.mpr ⟨(σ.val.symm (j,k)).2, mem_univ _, by simp [nbr]⟩

structure Reg (d : ℕ) (G : A ⊕ A → Finset (A ⊕ A)) : Prop where
  symm : ∀ i j, j ∈ G i ↔ i ∈ G j
  loopless : ∀ i, i ∉ G i
  deg : ∀ i, (G i).card = d

theorem cfg_regular (σ : Cfg A d) : Reg d (cfgGraph σ) where
  symm := by
    rintro (i|i) (j|j)
    · simp [cfgGraph, nbr]
    · exact cfg_adj σ i j
    · exact (cfg_adj σ j i).symm
    · simp [cfgGraph, nbr]
  loopless := by rintro (i|i) <;> simp [cfgGraph, nbr]
  deg := by
    intro i
    rw [cfgGraph, card_image_of_injective _ (nbr_injective σ i), card_univ, Fintype.card_fin]

end
end Comb.Critical.Pair

namespace Comb.Critical.Pair

open Finset
open scoped Classical

noncomputable section

set_option autoImplicit false

variable {A : Type} {d : ℕ}

/-- A simple regular graph on a fixed labelled bipartition. -/
def BipRegular (d : ℕ) (N : A ⊕ A → Finset (A ⊕ A)) : Prop :=
  Reg d N ∧ (∀ i j : A, Sum.inl j ∉ N (.inl i)) ∧
    (∀ i j : A, Sum.inr j ∉ N (.inr i))

/-- A simple port matching produces a graph of the required type. -/
theorem cfg_bipRegular [DecidableEq A] (σ : Cfg A d) : BipRegular d (cfgGraph σ) := by
  refine ⟨cfg_regular σ, ?_, ?_⟩ <;> intro i j <;> simp [cfgGraph, nbr]

/-- Knowing both endpoint numberings recovers the entire port matching. -/
private theorem cfg_eq_of_nbr {σ τ : Cfg A d} (h : ∀ i k, nbr σ i k = nbr τ i k) :
    σ = τ := by
  apply Subtype.ext
  apply Equiv.ext
  rintro ⟨a, k⟩
  have hfst : (σ.val (a, k)).1 = (τ.val (a, k)).1 := Sum.inr.inj (h (.inl a) k)
  apply Prod.ext hfst
  apply nbr_injective τ (.inr (σ.val (a, k)).1)
  calc
    _ = nbr σ (.inr (σ.val (a, k)).1) (σ.val (a, k)).2 := (h _ _).symm
    _ = Sum.inl a := by simp [nbr]
    _ = _ := by rw [hfst]; simp [nbr]

variable (N : A ⊕ A → Finset (A ⊕ A))

/-- The numbering of the neighbors at each vertex in a configuration
lying over the graph `N`. -/
private def numbering [DecidableEq A] (σ : {σ : Cfg A d // cfgGraph σ = N}) (i : A ⊕ A) :
    Fin d ≃ ↥(N i) :=
  Equiv.ofBijective (fun k => ⟨nbr σ.val i k, by
    rw [← congrFun σ.property i]
    exact mem_image.mpr ⟨k, mem_univ _, rfl⟩⟩) (by
      constructor
      · exact fun _ _ he => nbr_injective σ.val i (congrArg Subtype.val he)
      · rintro ⟨j, hj⟩
        rw [← σ.property] at hj
        obtain ⟨k, _, hk⟩ := mem_image.mp hj
        exact ⟨k, Subtype.ext hk⟩)

/-- For a prescribed numbering, every left port has a right mate. -/
private theorem mate_exists (hN : BipRegular d N) (e : ∀ i, Fin d ≃ ↥(N i)) (p : Pin A d) :
    ∃ q : Pin A d, (e (.inl p.1) p.2).val = Sum.inr q.1 ∧
      (e (.inr q.1) q.2).val = Sum.inl p.1 := by
  have hm := (e (.inl p.1) p.2).property
  cases he : (e (.inl p.1) p.2).val with
  | inl a => exact (hN.2.1 p.1 a (he ▸ hm)).elim
  | inr b =>
    have hback : Sum.inl p.1 ∈ N (Sum.inr b) :=
      (hN.1.symm (.inl p.1) (.inr b)).mp (he ▸ hm)
    obtain ⟨k, hk⟩ := (e (.inr b)).surjective ⟨Sum.inl p.1, hback⟩
    exact ⟨(b, k), rfl, congrArg Subtype.val hk⟩

/-- Glue the independently numbered neighborhoods. Different left ports
have different mates, so the resulting self-map of the finite pin type is
a bijection. -/
private theorem realize_numbering [Fintype A] (hN : BipRegular d N)
    (e : ∀ i, Fin d ≃ ↥(N i)) :
    ∃ σ : Cfg A d, ∀ i k, nbr σ i k = (e i k).val := by
  let go (p : Pin A d) := Classical.choose (mate_exists N hN e p)
  have hl (p : Pin A d) : (e (.inl p.1) p.2).val = Sum.inr (go p).1 :=
    (Classical.choose_spec (mate_exists N hN e p)).1
  have hr (p : Pin A d) : (e (.inr (go p).1) (go p).2).val = Sum.inl p.1 :=
    (Classical.choose_spec (mate_exists N hN e p)).2
  have hs : ∀ p q : Pin A d, p.1 = q.1 → (go p).1 = (go q).1 → p.2 = q.2 := by
    rintro ⟨a, k⟩ ⟨b, l⟩ hab h
    change a = b at hab
    subst b
    exact (e (.inl a)).injective (Subtype.ext
      ((hl (a, k)).trans ((congrArg Sum.inr h).trans (hl (a, l)).symm)))
  have hinj : Function.Injective go := by
    intro p q hp
    have he := hr p
    rw [hp] at he
    have hfst : p.1 = q.1 := Sum.inl.inj (he.symm.trans (hr q))
    exact Prod.ext hfst (hs p q hfst (congrArg Prod.fst hp))
  let σ : Cfg A d := ⟨Equiv.ofBijective go (Finite.injective_iff_bijective.mp hinj),
    fun a k l h => hs (a, k) (a, l) rfl h⟩
  refine ⟨σ, ?_⟩
  rintro (a|b) k
  · exact (hl (a, k)).symm
  · have he := hr (σ.val.symm (b, k))
    have hh : go (σ.val.symm (b, k)) = (b, k) := σ.val.apply_symm_apply _
    rw [hh] at he
    exact he.symm

variable [Fintype A] [DecidableEq A]

private theorem numbering_bijective (hN : BipRegular d N) :
    Function.Bijective (numbering (d:=d) N) := by
  constructor
  · intro σ τ he
    apply Subtype.ext
    apply cfg_eq_of_nbr
    intro i k
    exact congrArg (fun g : Fin d ≃ ↥(N i) => (g k).val) (congrFun he i)
  · intro e
    obtain ⟨σ, hσ⟩ := realize_numbering N hN e
    have he : cfgGraph σ = N := by
      funext i
      ext j
      constructor
      · intro hj
        obtain ⟨k, _, rfl⟩ := mem_image.mp hj
        rw [hσ]
        exact (e i k).property
      · intro hj
        obtain ⟨k, hk⟩ := (e i).surjective ⟨j, hj⟩
        exact mem_image.mpr ⟨k, mem_univ _, (hσ i k).trans (congrArg Subtype.val hk)⟩
    refine ⟨⟨σ, he⟩, ?_⟩
    funext i
    exact Equiv.ext fun k => Subtype.ext (hσ i k)

/-- Each vertex independently orders its neighbors. This is the
entire multiplicity of the graph among the simple configurations. -/
theorem cfg_fiber_card {d : ℕ} (hN : BipRegular d N) :
    Fintype.card {σ : Cfg A d // cfgGraph σ = N} =
      (Nat.factorial d) ^ Fintype.card (A ⊕ A) := by
  have hcard (i : A ⊕ A) : Fintype.card (Fin d) = Fintype.card ↥(N i) := by
    rw [Fintype.card_fin, Fintype.card_coe, hN.1.deg]
  rw [Fintype.card_of_bijective (numbering_bijective N hN), Fintype.card_pi,
    ← card_univ, ← prod_const]
  refine prod_congr rfl fun i _ => ?_
  rw [Fintype.card_equiv (Fintype.equivOfCardEq (hcard i)), Fintype.card_fin]

/-- Summing a graph statistic over simple configurations weights all labelled
simple bipartite regular graphs by the same explicit factor. -/
theorem cfgGraph_sum (d : ℕ) (f : (A ⊕ A → Finset (A ⊕ A)) → ℕ) :
    (∑ σ : Cfg A d, f (cfgGraph σ)) =
      (Nat.factorial d) ^ Fintype.card (A ⊕ A) *
        ∑ G : {G // BipRegular (A := A) d G}, f G.val := by
  let π : Cfg A d → {G // BipRegular (A := A) d G} := fun σ => ⟨cfgGraph σ, cfg_bipRegular σ⟩
  rw [← sum_fiberwise univ π, mul_sum]
  refine sum_congr rfl fun G _ => ?_
  have hpre : (univ.filter fun σ => π σ = G) =
      (univ.filter fun σ : Cfg A d => cfgGraph σ = G.val) := by
    ext σ
    simp only [mem_filter, Subtype.ext_iff, π]
  rw [hpre, sum_const_nat (m := f G.val) (fun _ h => congrArg f (mem_filter.mp h).2),
    ← Fintype.card_subtype, cfg_fiber_card _ G.property]

/-- The graph and configuration sample sizes differ by exactly the same factor. -/
theorem cfgGraph_card (d : ℕ) :
    Fintype.card (Cfg A d) = (Nat.factorial d) ^ Fintype.card (A ⊕ A) *
      Fintype.card {G // BipRegular (A := A) d G} := by
  simpa using cfgGraph_sum (A := A) d (fun _ => 1)

/-- An average upper bound transfers in either direction, without division
or a nonemptiness assumption on the graph family. -/
theorem cfgGraph_sum_le_iff (d : ℕ) (f : (A ⊕ A → Finset (A ⊕ A)) → ℕ) (B : ℕ) :
    (∑ σ : Cfg A d, f (cfgGraph σ)) ≤ Fintype.card (Cfg A d) * B ↔
    (∑ G : {G // BipRegular (A := A) d G}, f G.val) ≤
      Fintype.card {G // BipRegular (A := A) d G} * B := by
  rw [cfgGraph_sum, cfgGraph_card, Nat.mul_assoc]
  exact ⟨fun h => Nat.le_of_mul_le_mul_left h (Nat.pow_pos (Nat.factorial_pos _)),
    Nat.mul_le_mul_left _⟩

end
end Comb.Critical.Pair


namespace Comb.Critical.Pair
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false

variable {N d : ℕ}

theorem cfgRegular (σ : Cfg (Fin N) d) : Regular d (cfgGraph σ) :=
  let h := cfg_bipRegular σ
  ⟨h.1.symm, h.1.deg, h.2.1, h.2.2⟩

theorem mem_sample_iff (G : Graph N) : G ∈ sample d N ↔ BipRegular d G := by
  simp only [sample, mem_filter, mem_univ, true_and]
  exact ⟨fun h => ⟨⟨h.symm, h.loopless, h.deg⟩, h.left, h.right⟩, fun h =>
    ⟨h.1.symm, h.1.deg, h.2.1, h.2.2⟩⟩

theorem cfg_sample_sum (d : ℕ) (f : Graph N → ℕ) :
    (∑ σ : Cfg (Fin N) d, f (cfgGraph σ)) =
      (Nat.factorial d) ^ size N * ∑ G ∈ sample d N, f G := by
  rw [cfgGraph_sum, sum_subtype (sample d N) (fun G => mem_sample_iff G) f]

theorem cfg_sample_card (d N : ℕ) :
    Fintype.card (Cfg (Fin N) d) = (Nat.factorial d) ^ size N * (sample d N).card := by
  simpa using cfg_sample_sum (N:=N) d (fun _ => 1)

theorem cfg_sample_filter (d : ℕ) (E : Graph N → Prop) [DecidablePred E] :
    (univ.filter fun σ : Cfg (Fin N) d => E (cfgGraph σ)).card =
      (Nat.factorial d) ^ size N * ((sample d N).filter E).card := by
  rw [card_filter, card_filter]
  exact cfg_sample_sum d (fun G => if E G then 1 else 0)

#print axioms cfg_sample_sum
#print axioms cfg_sample_card
#print axioms cfg_sample_filter
end
end Comb.Critical.Pair
