import CritGeometry
import CritRepairWhp
import CritKLOptimum
namespace Comb.Critical
open Finset Filter Quantum
open scoped Classical Topology
noncomputable section
set_option autoImplicit false


variable {d k S L N r : ℕ} {G : Graph N}

def Coloured (k : ℕ) : Event := fun N G =>
  ∃ f : Sites N → Fin k, StrongOn G univ f

/-- A local decomposition, independent of any strong colouring. -/
structure Region (G : Graph N) (L S : ℕ) where
  I : Finset (Sites N)
  U : Finset (Sites N)
  W : Finset (Sites N)
  cut : Apart G I (U ∪ W)
  patch : Patch G I (3/5)
  cap : Fintype.card patch.R ≤ S
  shores : Shores G U W
  clean : ∀ x ∈ U ∪ W, Forest G ((U ∪ W) ∩ ball G x L)

def Decomposable (d L S : ℕ) : Event := fun _ G =>
  ∃ Z : Fin (d^2) → Region G L S, ∀ i, ∃ j, ∀ l, l ≠ j →
    i ∈ (Z l).I ∪ ((Z l).U ∪ (Z l).W)

theorem zones_of_colouring (hG : Regular d G) (hc : Coloured k N G)
    (hz : Decomposable d (radius d r) S N G) :
    Zones d k (auxCount d r) r S N G := by
  obtain ⟨f,hf⟩ := hc
  obtain ⟨Z,hu⟩ := hz
  have hl (j) := geo_palette (r := r) (Z j).shores hG.deg
    (fun _ hx => (Z j).clean _ (mem_union_right _ hx)) f hf
  have hr (j) : Nonempty (Palette G (Z j).W (Z j).U k (auxCount d r) r) := by
    have hh := (Z j).shores
    refine geo_palette ⟨hh.sym, fun _ h _h => hh.dis _ _h h, hh.sink, hh.source⟩
      hG.deg ?_ f hf
    intro x hx
    rw [union_comm]
    exact (Z j).clean _ (mem_union_left _ hx)
  exact ⟨fun j => ⟨_, _, _, (Z j).cut, (Z j).patch, (Z j).cap,
    Classical.choice (hl j), Classical.choice (hr j)⟩, hu⟩

theorem palette_eq (η : ℝ) (d : ℕ) :
    palette η d = CritKL.colours η d + (2*d + 1) := by
  have hh : (1+η)/4 / scale d = (1+η)*(d:ℝ)^2/(4*Real.log d) := by
    unfold scale
    rw [div_div_eq_mul_div]
    ring
  rw [palette, hh, Nat.add_assoc, CritKL.colours]

def Almost (k K : ℕ) : Event := fun N G =>
  ∃ (T : Finset (Sites N)) (f : Sites N → Fin k), K*T.card ≤ N ∧ StrongOn G (univ \ T) f

theorem colour_whp (hd : 2 ≤ d) (η : ℝ)
    (h : ∀ K : ℕ, 0 < K → Whp d (Almost (CritKL.colours η d) K)) :
    Whp d (Coloured (palette η d)) := by
  obtain ⟨K,hK,hw⟩ := repair_whp d hd
  rw [palette_eq]
  apply (hw.inter (h K hK)).mono
  rintro N G _ ⟨hh,T,f,ht,hf⟩
  obtain ⟨g,hg,_⟩ := hh _ _ ht _ f hf
  exact ⟨g,hg⟩

/-- Probabilistic partial colouring on all but an arbitrarily small fraction
of sites. There is no balance requirement on the output. -/
def NearlyColoured : Prop :=
  ∀ η : ℝ, 0 < η → η < 1/2 → ∀ᶠ d : ℕ in atTop, ∀ K : ℕ, 0 < K →
    Whp d (Almost (CritKL.colours η d) K)

/-- Short cycles, local inner protocols and moving the isolation layer. -/
def LocalRegions : Prop :=
  ∀ᶠ d : ℕ in atTop, ∀ L : ℕ, ∃ S : ℕ, Whp d (Decomposable d L S)

/-- Conditional full limit. Both outstanding inputs are named in the type. -/
theorem critical_two (hp : NearlyColoured) (hi : LocalRegions) :
    Tendsto (fun d : ℕ => (d:ℝ)^2 / Real.log d * (gamma d - 1/2)) atTop (𝓝 2) := by
  apply critical_of_local
  intro η hη hη'
  filter_upwards [hp η hη hη', hi, eventually_ge_atTop 2] with d hc hreg hd
  intro r
  obtain ⟨S,hS⟩ := hreg (radius d r)
  exact ⟨auxCount d r, S, ((colour_whp hd η hc).inter hS).mono
    fun _ _ hG h => zones_of_colouring hG h.1 h.2⟩

#print axioms zones_of_colouring
#print axioms critical_two

end
end Comb.Critical

