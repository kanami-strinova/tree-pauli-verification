import CritThreshold
namespace RedCheck
open Comb Comb.Critical Comb.Quantum Finset Filter
open scoped Classical Topology
noncomputable section
set_option autoImplicit false

def direct (S : ℕ) (ν : ℝ) : Event := fun N G =>
  ∃ (R : Type) (_ : Fintype R) (P : R → Sites N → Axis)
    (w : R → ℝ) (accept : R → (Sites N → Bit) → ℝ),
    (univ.image P).card ≤ S ∧ Rule w accept ∧
    rate P w accept (graphState G ∅) = 1 ∧
    ∀ ψ : State (Sites N), ψ ≠ 0 → orthogonal ψ (graphState G ∅) →
      rate P w accept ψ ≤ 1 - ν

def rawProb (d S : ℕ) (ν : ℝ) (N : ℕ) : ℝ :=
  (((univ : Finset (Graph N)).filter (Regular d)).filter (direct S ν N)).card /
  (((univ : Finset (Graph N)).filter (Regular d)).card : ℝ)

theorem raw_eq (d S : ℕ) (ν : ℝ) : rawProb d S ν = chance d (Achieves S ν) := by
  funext N
  have he : (sample d N).filter (direct S ν N) = (sample d N).filter (Achieves S ν N) := by
    apply filter_congr
    intro G hG
    exact (distinct_iff (mem_filter.mp hG).2).symm
  unfold rawProb chance
  unfold sample at *
  rw [he]

def rawSet (d : ℕ) : Set ℝ :=
  {ν : ℝ | ∃ S : ℕ, Tendsto (rawProb d S ν) atTop (𝓝 1)}

theorem raw_mem (d : ℕ) (ν : ℝ) : ν ∈ rawSet d ↔ Attain d ν := by
  simp only [rawSet, Set.mem_setOf_eq, Attain, raw_eq, whp_iff]

theorem attained_le_one {d : ℕ} {ν : ℝ} (h : Attain d ν) : ν ≤ 1 := by
  obtain ⟨S,h⟩ := h
  obtain ⟨N,hN,G,hG,ha,_⟩ := ((eventually_gt_atTop 0).and (h.meet h)).exists
  obtain ⟨R,_,_,P,w,hp,_,hb⟩ := (achieves_iff hG).mp ha
  let i : Sites N := Sum.inl ⟨0,hN⟩
  have hnon := (sum_nonneg (s := passingRows G P {i}) (fun r _ => (hp r).le)).trans
    (hb {i} (singleton_nonempty i))
  exact sub_nonneg.mp hnon

theorem raw_supremum (d : ℕ) : sSup (rawSet d) = gamma d := by
  have hlow : (1:ℝ)/4 ∈ rawSet d :=
    (raw_mem d _).mpr (below_supremum (by norm_num) (lt_of_lt_of_le (by norm_num) (baseline d)))
  have hb : BddAbove (rawSet d) := ⟨1,fun x hx => attained_le_one ((raw_mem d x).mp hx)⟩
  apply le_antisymm
  · refine csSup_le ⟨_,hlow⟩ ?_
    intro x hx
    have hm := (raw_mem d x).mp hx
    rcases le_total 0 x with hx'|hx'
    · exact le_gamma hm ⟨hx',attained_le_one hm⟩
    · exact hx'.trans (le_trans (by norm_num) (baseline d))
  · apply gamma_le (le_trans (by norm_num : (0:ℝ) ≤ 1/4) (le_csSup hb hlow))
    intro x _ hx
    exact le_csSup hb ((raw_mem d x).mpr hx)

theorem raw_limit :
    Tendsto (fun d : ℕ => (d:ℝ)^2 / Real.log d * (sSup (rawSet d) - 1/2)) atTop (𝓝 2) := by
  simp only [raw_supremum]
  exact critical_gap_constant_two

theorem raw_threshold (ε : ℝ) (hε : 0 < ε) (h₂ : ε < 2) :
    ∀ᶠ d : ℕ in atTop,
      (∃ S : ℕ, Tendsto (rawProb d S (1/2 + (2-ε)*(Real.log d / (d:ℝ)^2))) atTop (𝓝 1)) ∧
      (∀ S : ℕ, Tendsto (rawProb d S (1/2 + (2+ε)*(Real.log d / (d:ℝ)^2))) atTop (𝓝 0)) := by
  simp only [raw_eq]
  exact critical_threshold ε hε h₂

#print axioms raw_supremum
#print axioms raw_limit
#print axioms raw_threshold
end
end RedCheck
