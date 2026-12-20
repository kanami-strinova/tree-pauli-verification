import CritCompressOverhead

/-! Count all admissible completions for one fixed choice of the vertex set,
its internal port mask, the binary diagonal, and a vertex label table. -/
namespace Comb.Critical.Pair
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false

variable {A : Type} {d : ℕ} [Fintype A] [DecidableEq A]
    (C : Finset (A ⊕ A)) (s : C → Finset (Fin d))

theorem bit_card_pow (V : Type) [Fintype V] (h : 0 < Fintype.card V) :
    Fintype.card (CoreBits V) ^ 8 ≤ Fintype.card V := by
  unfold CoreBits coreSamples
  rw [Fintype.card_fun, Fintype.card_fin, ZMod.card, ← Nat.pow_mul]
  exact Nat.pow_le_of_le_log h.ne' (Nat.div_mul_le_self _ _)

theorem port_range (ht : ∀ i, 2 ≤ (s i).card) (T : ℕ)
    (hl : Fintype.card (Sigma (LS C s)) = T) (hr : Fintype.card (Sigma (RS C s)) = T) :
    C.card ≤ T ∧ T ≤ Fintype.card (Pin A d) := by
  have a := twice_card_le (LS C s) fun i => (ht (leftC C i)).trans_eq (Fintype.card_coe _).symm
  have b := twice_card_le (RS C s) fun i => (ht (rightC C i)).trans_eq (Fintype.card_coe _).symm
  have hc := cfgSides_card C
  exact ⟨by omega, hl.ge.trans (Fintype.card_le_of_injective _ (lp_injective C s))⟩

variable (z : C → ZMod 2) (a : C → CoreBits (A ⊕ A))

theorem pair_budget (T : ℕ)
    (hn : 16 ≤ Fintype.card (A ⊕ A)) (hd : d^8 ≤ Fintype.card (A ⊕ A))
     (hm : Fintype.card (A ⊕ A) ^ 3 ≤ C.card ^ 4)
    (ht : ∀ i, 2 ≤ (s i).card)
    (hl : Fintype.card (Sigma (LS C s)) = T) (hr : Fintype.card (Sigma (RS C s)) = T)
    (hc : sparseLabel C s a) :
    Fintype.card (C → CoreBits (A ⊕ A)) * (restrictedPairs C s z a).card ≤
      T.factorial * 2^((10+2*d)*Fintype.card (A ⊕ A)) := by
  have hscaled := internal_scaled (LS C s) (RS C s)
    (a ∘ leftC C) (fun i k => z (leftC C i) * a (leftC C i) k)
    (a ∘ rightC C) (fun i k => z (rightC C i) * a (rightC C i) k)
    T (d * Nat.sqrt (Fintype.card (A ⊕ A))) hl hr
    (fun i => (ht _).trans_eq (Fintype.card_coe _).symm)
    (fun i => (ht _).trans_eq (Fintype.card_coe _).symm) hc
  have hp : 0 < T ^ T := by
    cases T with
    | zero => decide
    | succ t => exact Nat.pow_pos (Nat.succ_pos t)
  obtain ⟨ht1,ht2⟩ := port_range C s ht T hl hr
  have hp' : Fintype.card (Pin A d) ≤ d * Fintype.card (A ⊕ A) := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_sum, Nat.mul_comm]
    exact Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
  have hb := overhead hn hd hm ht1 (ht2.trans hp') (bit_card_pow (A ⊕ A) (by omega))
  rw [cfgSides_card] at hscaled
  rw [Fintype.card_fun, Fintype.card_coe]
  apply Nat.le_of_mul_le_mul_right _ hp
  rw [Nat.mul_assoc T.factorial]
  exact hscaled.trans (Nat.mul_le_mul_left _ hb)

set_option maxHeartbeats 1800000 in
theorem extension_budget (T : ℕ)
    (hn : 16 ≤ Fintype.card (A ⊕ A)) (hd : d^8 ≤ Fintype.card (A ⊕ A))
     (hm : Fintype.card (A ⊕ A) ^ 3 ≤ C.card ^ 4)
    (ht : ∀ i, 2 ≤ (s i).card)
    (hl : Fintype.card (Sigma (LS C s)) = T) (hr : Fintype.card (Sigma (RS C s)) = T)
    (hc : sparseLabel C s a) :
    Fintype.card (C → CoreBits (A ⊕ A)) *
      #{σ : Cfg A d | ∃ e ∈ restrictedPairs C s z a, extendsCfg C s σ e} ≤
      T.factorial * (Fintype.card (Pin A d) - T).factorial * 2^((10+2*d)*Fintype.card (A ⊕ A)) := by
  have he := extension_bound (fun σ : Cfg A d => σ.val) Subtype.val_injective
    (lp C s) (rp C s) (lp_injective C s) (rp_injective C s) (restrictedPairs C s z a) T hl hr
  have hc' : #{σ : Cfg A d | ∃ e ∈ restrictedPairs C s z a, extendsCfg C s σ e} ≤
      (restrictedPairs C s z a).card * (Fintype.card (Pin A d) - T).factorial :=
    le_trans (b := #{σ : Cfg A d | ∃ e ∈ restrictedPairs C s z a,
        ∀ p, σ.val (lp C s p) = rp C s (e p)})
      (card_le_card (fun _ hσ => mem_filter.mpr (mem_filter.mp hσ))) he
  refine (Nat.mul_le_mul_left _ hc').trans ?_
  rw [← Nat.mul_assoc, Nat.mul_right_comm T.factorial]
  exact Nat.mul_le_mul_right _ (pair_budget C s z a T hn hd hm ht hl hr hc)

#print axioms extension_budget
end
end Comb.Critical.Pair


namespace Comb.Critical.Pair

open Finset
open scoped Classical

noncomputable section

set_option autoImplicit false

variable {d : ℕ} {Ω V : Type} [Fintype Ω] [Fintype V] [DecidableEq V]

/-- The number of tables from a fixed core, internal port mask and diagonal,
summed over all samples with that mask and with induced minimum degree two. -/
def candidateMass (G : Ω → V → Finset V) (C : Finset V)
    (mask : Ω → ↥C → Finset (Fin d)) (s : ↥C → Finset (Fin d)) (z : ↥C → ZMod 2) : ℕ :=
  ∑ ω : Ω, if mask ω = s ∧ (∀ i ∈ C, 2 ≤ (C ∩ G ω i).card)
    then (coreTables (G ω) d C z).card else 0

/-- For every sample exactly one mask contributes. No distributional
assumption on the masks is needed. -/
theorem sum_candidateMass (G : Ω → V → Finset V) (C : Finset V)
    (mask : Ω → ↥C → Finset (Fin d)) :
    (∑ ω : Ω, if ∀ i ∈ C, 2 ≤ (C ∩ G ω i).card
      then ∑ z : ↥C → ZMod 2, (coreTables (G ω) d C z).card else 0) =
    ∑ s, ∑ z, candidateMass G C mask s z := by
  calc
    _ = ∑ ω : Ω, ∑ s : ↥C → Finset (Fin d), ∑ z : ↥C → ZMod 2,
        if mask ω = s ∧ (∀ i ∈ C, 2 ≤ (C ∩ G ω i).card)
        then (coreTables (G ω) d C z).card else 0 := by
      refine sum_congr rfl (fun ω _ => ?_)
      rw [← Fintype.sum_ite_eq (mask ω) (fun _ =>
        if ∀ i ∈ C, 2 ≤ (C ∩ G ω i).card
        then ∑ z : ↥C → ZMod 2, (coreTables (G ω) d C z).card else 0)]
      refine sum_congr rfl (fun s _ => ?_)
      rw [sum_ite_irrel, sum_const_zero]
      by_cases hs : mask ω = s
      · simp only [hs, if_true, true_and]
      · simp only [hs, false_and, if_false]
    _ = _ := by
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm


end
end Comb.Critical.Pair

namespace Comb.Critical.Pair
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false

private theorem by_labels {Ω X : Type} [Fintype Ω] [Fintype X] [DecidableEq X]
    (test : Ω → Prop) [DecidablePred test] (F : Ω → Finset X) :
    (∑ ω, if test ω then (F ω).card else 0) =
      ∑ x, #{ω | test ω ∧ x ∈ F ω} := by
  simp_rw [card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun ω _ => ?_
  by_cases he : test ω
  · simp [he, ← card_filter]
  · simp [he]

private theorem labels_le {X : Type} [Fintype X] [Nonempty X]
    (f : X → ℕ) (B : ℕ) (hf : ∀ x, Fintype.card X * f x ≤ B) :
    ∑ x, f x ≤ B := by
  apply Nat.le_of_mul_le_mul_left _ (Fintype.card_pos (α := X))
  rw [mul_sum]
  exact (sum_le_sum (fun i _ => hf i)).trans_eq
    (by rw [sum_const_nat (m := B) (fun _ _ => rfl), card_univ])

variable {A : Type} {d : ℕ} [Fintype A] [DecidableEq A]
    (C : Finset (A ⊕ A)) (s : C → Finset (Fin d)) (z : C → ZMod 2)

def used (a : C → CoreBits (A ⊕ A)) : Finset (Cfg A d) :=
  univ.filter fun σ => (cfgMask C σ = s ∧ ∀ i ∈ C, 2 ≤ (C ∩ cfgGraph σ i).card) ∧
    a ∈ coreTables (cfgGraph σ) d C z

theorem budget_split :
    candidateMass cfgGraph C (cfgMask C) s z = ∑ a, (used C s z a).card := by
  unfold candidateMass used
  exact by_labels (fun σ => cfgMask C σ = s ∧ ∀ i ∈ C, 2 ≤ (C ∩ cfgGraph σ i).card)
    (fun σ => coreTables (cfgGraph σ) d C z)

theorem used_bound (a : C → CoreBits (A ⊕ A)) (T : ℕ)
    (hn : 16 ≤ Fintype.card (A ⊕ A)) (hd : d^8 ≤ Fintype.card (A ⊕ A))
     (hm : Fintype.card (A ⊕ A) ^ 3 ≤ C.card ^ 4)
    (ht : ∀ i, 2 ≤ (s i).card)
    (hl : Fintype.card (Sigma (LS C s)) = T) (hr : Fintype.card (Sigma (RS C s)) = T)
    :
    Fintype.card (C → CoreBits (A ⊕ A)) * (used C s z a).card ≤
      T.factorial * (Fintype.card (Pin A d) - T).factorial * 2^((10+2*d)*Fintype.card (A ⊕ A)) := by
  have wit (σ : Cfg A d) (hσ : σ ∈ used C s z a) :
      sparseLabel C s a ∧ ∃ e ∈ restrictedPairs C s z a, extendsCfg C s σ e := by
    obtain ⟨⟨he, hmin⟩, ha⟩ := (mem_filter.mp hσ).2
    exact (cfg_witness C s z a σ he hmin ha).2
  rcases (used C s z a).eq_empty_or_nonempty with he|⟨σ, hσ⟩
  · simp [he]
  refine le_trans ?_ (extension_budget C s z a T hn hd hm ht hl hr (wit σ hσ).1)
  exact Nat.mul_le_mul_left _ (card_le_card fun u hu =>
    mem_filter.mpr ⟨mem_univ u,(wit u hu).2⟩)

theorem candidate_budget
    (hn : 16 ≤ Fintype.card (A ⊕ A)) (hd : d^8 ≤ Fintype.card (A ⊕ A))
     (hm : Fintype.card (A ⊕ A) ^ 3 ≤ C.card ^ 4) :
    candidateMass cfgGraph C (cfgMask C) s z ≤
      (Fintype.card (Pin A d)).factorial * 2^((10+2*d)*Fintype.card (A ⊕ A)) := by
  rw [budget_split]
  by_cases ha : ∃ a, (used C s z a).Nonempty
  · obtain ⟨a,σ,hσ⟩ := ha
    obtain ⟨⟨he, hmin⟩, ha⟩ := (mem_filter.mp hσ).2
    obtain ⟨ht,_,e,_,_⟩ := cfg_witness C s z a σ he hmin ha
    let T := Fintype.card (Sigma (LS C s))
    have hr : Fintype.card (Sigma (RS C s)) = T := (Fintype.card_congr e).symm
    have hport := (port_range C s ht T rfl hr).2
    have hfac : T.factorial * (Fintype.card (Pin A d) - T).factorial ≤
        (Fintype.card (Pin A d)).factorial := by
      refine (Nat.le_mul_of_pos_left _ (Nat.choose_pos hport)).trans_eq ?_
      rw [← Nat.mul_assoc]
      exact Nat.choose_mul_factorial_mul_factorial hport
    exact (labels_le _ _ (fun a => used_bound C s z a T hn hd hm ht rfl hr)).trans
      (Nat.mul_le_mul_right _ hfac)
  · have hem (a) : used C s z a = ∅ :=
      not_nonempty_iff_eq_empty.mp (fun h => ha ⟨a,h⟩)
    simp [hem]

#print axioms candidate_budget
end
end Comb.Critical.Pair


