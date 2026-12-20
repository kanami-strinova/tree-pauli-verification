import CritCoins
namespace Comb.Critical
open Finset Filter Quantum
open scoped Classical Topology
noncomputable section
set_option autoImplicit false

variable {V : Type} [DecidableEq V] {G : V → Finset V}
  {U W M : Finset V} {ρ : ℝ} {k t r : ℕ}

/-- A deterministic certificate. In the second case each witness vertex
uses a disjoint set of auxiliary colours on the other shore. -/
structure Palette (G : V → Finset V) (U W : Finset V) (k t r : ℕ)
    extends Shores G U W where
  primary : V → Fin k
  aux : V → Fin t
  strong : ∀ i ∈ W, ∀ c ∈ U, c ∈ G i → ∀ e ∈ U, e ∈ G i →
    primary c = primary e → e = c
  localTest : ∀ M : Finset V, M.Nonempty → M ⊆ W →
    (∃ i ∈ M, (partners G U M i).card ≤ 1) ∨
    (∃ D ⊆ M, r ≤ D.card ∧ ∀ i ∈ D, ∀ j ∈ D, i ≠ j →
      ∀ c ∈ U, c ∈ G i → ∀ e ∈ U, e ∈ G j → aux c ≠ aux e)

variable (a : Palette G U W k t r)
def Palette.take (z : Ticket k t) :=
  U.filter fun c => a.primary c = z.1 ∧ z.2 (a.aux c) = true

theorem Palette.stars (z : Ticket k t) : Stars G U W (a.take z) := by
  refine ⟨a.toShores, filter_subset _ _, ?_⟩
  intro i hi c hc hc' e he he'
  obtain ⟨hu, h₁, _⟩ := mem_filter.mp hc
  obtain ⟨hv, h₂, _⟩ := mem_filter.mp he
  exact a.strong i hi c hu hc' e hv he' (h₁.trans h₂.symm)

def Palette.touched (M : Finset V) (z : Ticket k t) : Prop :=
  ∀ i ∈ M, ∃ c ∈ a.take z, c ∈ G i

theorem Palette.hit_bound (hk : 0 < k) (hρ : 0 < ρ) (hρ' : ρ < 1)
    (hm : M ⊆ W) (D : Finset V) (hd : D ⊆ M) (hcard : r ≤ D.card)
    (ha : ∀ i ∈ D, ∀ j ∈ D, i ≠ j → ∀ c ∈ U, c ∈ G i → ∀ e ∈ U, e ∈ G j →
      a.aux c ≠ a.aux e) :
    ∑ z with a.touched M z, lottery ρ z ≤ ρ ^ r := by
  refine lottery_bound hk hρ hρ' _ ?_
  intro c m he
  have hn (i : D) := he i (hd i.property)
  choose f hf hg using hn
  let b (i : D) := a.aux (f i)
  have hinj : Function.Injective b := by
    intro i j h
    by_contra hne
    exact ha i i.property j j.property (fun h => hne (Subtype.ext h))
      _ (mem_filter.mp (hf i)).1 (hg i) _ (mem_filter.mp (hf j)).1 (hg j) h
  refine ⟨univ.image b, ?_, ?_⟩
  · rw [card_image_of_injective _ hinj, card_univ, Fintype.card_coe]
    exact hcard
  intro m' he' v hv
  obtain ⟨i, _, rfl⟩ := mem_image.mp hv
  obtain ⟨e, he, he'⟩ := he' i (hd i.property)
  obtain ⟨hu, hcolor, hbit⟩ := mem_filter.mp he
  obtain ⟨hv, hc, _⟩ := mem_filter.mp (hf i)
  have heq := a.strong _ (hm (hd i.property)) _ hv (hg i) _ hu he' (hc.trans hcolor.symm)
  subst e
  exact hbit


def Palette.draw (hk : 0 < k) (hρ : 0 < ρ) (hρ' : ρ < 1) (hr : ρ ^ r ≤ ρ / k) :
    Draw G U W (ρ/k) where
  R := Ticket k t
  w := lottery ρ
  C := a.take
  pos := fun z => div_pos (prob_pos hρ hρ' z.2) (by positivity)
  total := lottery_total hk ρ
  stars := a.stars
  marginal := by
    intro i hi
    simpa [Palette.take, hi] using lottery_single (a.primary i) (a.aux i) ρ
  spread := by
    intro M hM hm
    rcases a.localTest M hM hm with hl | ⟨D, hd, hcard, ha⟩
    · exact Or.inl hl
    right
    refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ ?_)
      ((a.hit_bound hk hρ hρ' hm D hd hcard ha).trans hr)
    · exact fun z hz => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hz).2⟩
    · exact fun z _ _ => (div_pos (prob_pos hρ hρ' z.2) (Nat.cast_pos.mpr hk)).le

#print axioms Palette.hit_bound
#print axioms Palette.draw

end
end Comb.Critical

