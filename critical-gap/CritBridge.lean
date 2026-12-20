import CritUpperFinal
import CritPalette
namespace Comb.Critical
open Finset Filter Quantum
open scoped Classical Topology
noncomputable section
set_option autoImplicit false


variable {d k r S t N : ℕ} {η : ℝ}

def Patch.weaken {V : Type} {G : V → Finset V} {A : Finset V} {q q' : ℝ}
    (p : Patch G A q) (hq : q' ≤ q) : Patch G A q' :=
  {p with bound := fun M hm hs => (p.bound M hm hs).trans (sub_le_sub_left hq 1)}

/-- Data of one layer only. Inner components are treated by a local
3/5 protocol. No gap inequality is required of the outer graph. -/
structure Zone (G : Graph N) (k t r S : ℕ) where
  I : Finset (Sites N)
  U : Finset (Sites N)
  W : Finset (Sites N)
  cut : Apart G I (U ∪ W)
  inner : Patch G I (3/5)
  cap : Fintype.card inner.R ≤ S
  left : Palette G U W k t r
  right : Palette G W U k t r

def Zones (d k t r S : ℕ) : Event := fun _ G =>
  ∃ Z : Fin (d^2) → Zone G k t r S, ∀ i, ∃ j, ∀ l, l ≠ j →
    i ∈ (Z l).I ∪ ((Z l).U ∪ (Z l).W)

theorem palette_min (η : ℝ) (d : ℕ) : (2:ℝ)*d+1 ≤ palette η d := by
  exact_mod_cast (show 2*d+1 ≤ palette η d by unfold palette; omega)

theorem inside_margin (hd : 1 < d) (hη : 0 < η) : outsideGap η d ≤ 3/5 := by
  have hh : 2 ≤ (d:ℝ) := by exact_mod_cast hd
  have he : (1-2*η)/palette η d ≤ 1/5 := by
    rw [div_le_iff₀ (palette_pos η d)]
    linarith [palette_min η d]
  unfold outsideGap
  linarith

theorem zone_layers {G : Graph N} (hG : Regular d G)
    (hd : 1 < d) (hη : 0 < η) (hη' : η < 1/2)
    (hr : (1-η)^r ≤ (1-η)/palette η d)
    (hz : Zones d (palette η d) t r S N G) :
    Layers (d^2) (S*(2*(palette η d * 2^t))) (outsideGap η d) N G := by
  obtain ⟨Z, hu⟩ := hz
  let p := (1-η)/palette η d
  have hρ : 0 < 1-η := by linarith
  have hρ' : 1-η < 1 := by linarith
  have hp := palette_pos η d
  have hk := Nat.cast_pos.mp hp
  have hp0 : 0 ≤ p := (div_pos hρ hp).le
  have hp1 : (2*d+1)*p ≤ 1 := by
    unfold p
    rw [← mul_div_assoc, div_le_iff₀ hp]
    nlinarith [palette_min η d, Nat.cast_nonneg (α := ℝ) d]
  have hq : outsideGap η d ≤ (1+p)/2 := by
    unfold outsideGap p
    gcongr
    linarith
  let Q := fun l => outerPatch
    ((Z l).left.draw hk hρ hρ' hr) ((Z l).right.draw hk hρ hρ' hr)
    (fun i => (hG.deg i).le) hp0 hp1 _ hq
  let P := fun l => ((Z l).inner.weaken (inside_margin hd hη)).join
    (Q l) hG.symm (Z l).cut
  refine ⟨_, P, hu, ?_⟩
  intro l
  change Fintype.card ((Z l).inner.R ×
    (Ticket (palette η d) t ⊕ Ticket (palette η d) t)) ≤ _
  simp only [Ticket, Mask, Fintype.card_prod, Fintype.card_sum, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_bool, ← two_mul]
  exact Nat.mul_le_mul_right _ (Z l).cap

/-- Precisely the remaining lower-side input, for all sufficiently
large degrees. The palettes, isolation layers and inner treatment can
depend on the graph. Row bound and palette sizes cannot depend on N. -/
def LocalConstruction : Prop :=
  ∀ η : ℝ, 0 < η → η < 1/2 → ∀ᶠ d : ℕ in atTop, ∀ r : ℕ,
    ∃ t S, Whp d (Zones d (palette η d) t r S)

theorem critical_of_local (h : LocalConstruction) :
    Tendsto (fun d : ℕ => (d:ℝ)^2 / Real.log d * (gamma d - 1/2)) atTop (𝓝 2) := by
  apply critical_of_layers ((eventually_gt_atTop 0).mono fun _ hd => thin_whp hd) forest_whp
  intro η hη hη'
  filter_upwards [eventually_gt_atTop 1, h η hη hη'] with d hd hh
  obtain ⟨r, hr⟩ := exists_pow_lt_of_lt_one
    (div_pos (show 0 < 1-η by linarith) (palette_pos η d)) (show 1-η < 1 by linarith)
  obtain ⟨t, S, hZ⟩ := hh r
  exact ⟨_, hZ.mono (fun _ _ hG => zone_layers hG hd hη hη' hr.le)⟩

#print axioms zone_layers
#print axioms critical_of_local

end
end Comb.Critical

