import CritGap
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.Pi
namespace Comb.Critical
open Finset Filter Quantum
open scoped Classical Topology
noncomputable section
set_option autoImplicit false


abbrev Sites (N : ℕ) := Fin N ⊕ Fin N
abbrev Graph (N : ℕ) := Sites N → Finset (Sites N)

structure Regular (d : ℕ) {N : ℕ} (G : Graph N) : Prop where
  symm : ∀ i j, j ∈ G i ↔ i ∈ G j
  deg : ∀ i, (G i).card = d
  left : ∀ i j, Sum.inl j ∉ G (.inl i)
  right : ∀ i j, Sum.inr j ∉ G (.inr i)

theorem Regular.loopless {d N : ℕ} {G : Graph N} (h : Regular d G) : ∀ i, i ∉ G i
  | .inl i => h.left i i
  | .inr i => h.right i i

def sample (d N : ℕ) := (univ : Finset (Graph N)).filter (Regular d)
abbrev Event := ∀ N : ℕ, Graph N → Prop

/-- Uniform measure on the labelled simple graphs, no connectivity conditioning. -/
def Whp (d : ℕ) (E : Event) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ N in atTop, (sample d N).Nonempty ∧
    (1 - δ) * ((sample d N).card : ℝ) ≤ ((sample d N).filter (E N)).card

/-- A bounded number of rows, independent of side size. Duplicating a setting
does not enlarge the achievable gaps, by conditioning on the setting. -/
def Achieves (S : ℕ) (ν : ℝ) : Event := fun _ G =>
  ∃ (R : Type) (_ : Fintype R), Fintype.card R ≤ S ∧
    ∃ P : R → _ → Axis, ∃ w : R → ℝ, ∃ accept, Rule w accept ∧ GapAt G P w accept ν

def Attain (d : ℕ) (ν : ℝ) : Prop := ∃ S : ℕ, Whp d (Achieves S ν)

def gamma (d : ℕ) : ℝ := sSup (insert 0 {ν | ν ∈ Set.Icc (0 : ℝ) 1 ∧ Attain d ν})

variable {d S N : ℕ} {G : Graph N} {E F : Event} {ν : ℝ}

theorem le_gamma (h : Attain d ν) (hv : ν ∈ Set.Icc (0 : ℝ) 1) : ν ≤ gamma d := by
  refine le_csSup ⟨1, ?_⟩ (Set.mem_insert_of_mem _ (show ν ∈ {u | u ∈ Set.Icc (0:ℝ) 1 ∧ Attain d u}
    from ⟨hv, h⟩))
  rintro x (rfl | h')
  · exact zero_le_one
  exact h'.1.2

theorem gamma_le (hν : 0 ≤ ν) (h : ∀ u : ℝ, u ∈ Set.Icc (0:ℝ) 1 → Attain d u → u ≤ ν) :
    gamma d ≤ ν := by
  refine csSup_le ⟨0, Set.mem_insert _ _⟩ ?_
  rintro x (rfl | hx)
  · exact hν
  exact h x hx.1 hx.2

theorem Whp.mono (h : Whp d E) (hEF : ∀ N G, Regular d G → E N G → F N G) :
    Whp d F := by
  intro δ hδ
  filter_upwards [h δ hδ] with N hN
  refine ⟨hN.1, hN.2.trans (Nat.cast_le.mpr (card_le_card ?_))⟩
  intro G hG
  obtain ⟨hs, he⟩ := mem_filter.mp hG
  exact mem_filter.mpr ⟨hs, hEF _ _ (mem_filter.mp hs).2 he⟩

theorem Whp.meet (h : Whp d E) (g : Whp d F) :
    ∀ᶠ N in atTop, ∃ G : Graph N, Regular d G ∧ E N G ∧ F N G := by
  filter_upwards [h (1/4) (by norm_num), g (1/4) (by norm_num)] with N he hf
  have hi : ((sample d N).filter (E N) ∩ (sample d N).filter (F N)).Nonempty := by
    apply card_pos.mp
    have ht := card_union_add_card_inter ((sample d N).filter (E N)) ((sample d N).filter (F N))
    have hu := card_le_card (union_subset (filter_subset (E N) (sample d N))
      (filter_subset (F N) (sample d N)))
    have hp := card_pos.mpr he.1
    have he' := he.2
    have hf' := hf.2
    have ht' := congrArg Nat.cast (α := ℕ) (β := ℝ) ht
    rw [Nat.cast_add, Nat.cast_add] at ht'
    have hu' := (Nat.cast_le (α := ℝ)).mpr hu
    have hp' := (Nat.cast_pos (α := ℝ)).mpr hp
    apply (Nat.cast_pos (α := ℝ)).mp
    linarith
  obtain ⟨G, hG⟩ := hi
  obtain ⟨h₁, h₂⟩ := mem_inter.mp hG
  exact ⟨G, (mem_filter.mp (mem_filter.mp h₁).1).2, (mem_filter.mp h₁).2, (mem_filter.mp h₂).2⟩

theorem achieves_iff (hG : Regular d G) : Achieves S ν N G ↔
    ∃ (R : Type) (_ : Fintype R), Fintype.card R ≤ S ∧
      ∃ (P : R → Sites N → Axis) (w : R → ℝ),
        (∀ r, 0 < w r) ∧ (∑ r, w r) = 1 ∧
          ∀ M : Finset (Sites N), M.Nonempty → ∑ r ∈ passingRows G P M, w r ≤ 1 - ν := by
  simp only [Achieves, gap_iff hG.symm hG.loopless]

#print axioms achieves_iff

end
end Comb.Critical

