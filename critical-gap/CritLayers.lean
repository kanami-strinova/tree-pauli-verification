import CritPatch
import CritScale

namespace Comb.Critical
open Finset Filter Quantum
open scoped Classical Topology
noncomputable section
set_option autoImplicit false


variable {V : Type} [DecidableEq V] {G : V → Finset V} {q : ℝ} {J : ℕ}
  (A : Fin J → Finset V) (p : ∀ j, Patch G (A j) q)

abbrev LayerIndex := Σ j, (p j).R

def layerP (r : LayerIndex A p) := (p r.1).P r.2
def layerW (r : LayerIndex A p) := (p r.1).w r.2 / J

omit [DecidableEq V] in
theorem layer_total (hJ : 0 < J) :
    ∑ r, layerW A p r = 1 := by
  rw [Fintype.sum_sigma]
  simp [layerW, ← sum_div, Patch.total, hJ.ne']

theorem layer_bound (hJ : 0 < J)
    (hu : ∀ i, ∃ j, ∀ k, k ≠ j → i ∈ A k) (M : Finset V) (hm : M.Nonempty) :
    ∑ r ∈ passingRows G (layerP A p) M, layerW A p r ≤ 1 - (1 - 1 / J) * q := by
  obtain ⟨i, hi⟩ := hm
  obtain ⟨j, hj⟩ := hu i
  have hh (k : Fin J) : ∑ r ∈ passingRows G (p k).P M, (p k).w r ≤
      1 - q + if k = j then q else 0 := by
    split
    · rw [sub_add_cancel, ← (p k).total]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun r _ _ => ((p k).pos r).le)
    · rename_i he
      rw [add_zero]
      exact (p k).restrict M ⟨i, mem_inter.mpr ⟨hi, hj k he⟩⟩
  have he : ∑ r ∈ passingRows G (layerP A p) M, layerW A p r =
      (∑ k, ∑ r ∈ passingRows G (p k).P M, (p k).w r) / J := by
    rw [passingRows, sum_filter, Fintype.sum_sigma, sum_div]
    refine sum_congr rfl fun k _ => ?_
    rw [passingRows, sum_filter, sum_div]
    refine sum_congr rfl fun r _ => ?_
    simp only [layerP, layerW, ite_div, zero_div]
  rw [he]
  refine (div_le_div_of_nonneg_right (sum_le_sum (fun k _ => hh k))
    (Nat.cast_nonneg J)).trans ?_
  rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    Fintype.sum_ite_eq']
  apply le_of_eq
  field_simp
  ring


def Layers (J S : ℕ) (q : ℝ) : Event := fun N G =>
  ∃ (A : Fin J → Finset (Sites N)) (p : ∀ j, Patch G (A j) q),
    (∀ i, ∃ j, ∀ k, k ≠ j → i ∈ A k) ∧ (∀ j, Fintype.card (p j).R ≤ S)

theorem attain_layers {d J S : ℕ} (hJ : 0 < J) (h : Whp d (Layers J S q)) :
    Attain d ((1-1/J) * q) := by
  refine ⟨J*S, h.mono ?_⟩
  rintro N G hG ⟨A, p, hu, hs⟩
  refine (achieves_iff hG).mpr ⟨LayerIndex A p, inferInstance, ?_, layerP A p, layerW A p,
    fun r => div_pos ((p r.1).pos r.2) (Nat.cast_pos.mpr hJ), layer_total A p hJ,
    layer_bound A p hJ hu⟩
  change Fintype.card (Σ j, (p j).R) ≤ J*S
  rw [Fintype.card_sigma]
  simpa using sum_le_sum (s := univ) (fun j _ => hs j)

def outsideGap (η : ℝ) (d : ℕ) : ℝ := (1 + (1-2*η) / palette η d) / 2

theorem gamma_layers {d S : ℕ} {η : ℝ} (hd : 1 < d) (hη : 0 < η) (hη' : η < 1/2)
    (h : Whp d (Layers (d^2) S (outsideGap η d))) :
    target η d ≤ gamma d := by
  have hd' : 0 < d := by omega
  apply le_gamma _ (target_unit hd hη hη')
  simpa only [Nat.cast_pow, target, outsideGap] using attain_layers (by positivity) h

#print axioms gamma_layers

end
end Comb.Critical

