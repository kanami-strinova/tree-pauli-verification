import CritCompressCell
import CritCompressSimple

/-!
Sum the general-degree pairing bound over masks, diagonals and vertex
sets. A polynomial lower bound on simplicity suffices. The exponent below
is deliberately loose, since d is fixed before the limit in the shore size.
-/

namespace Comb.Critical.Pair
open Finset Filter
open scoped Classical
noncomputable section
set_option autoImplicit false

private theorem sum_cost {X : Type} [Fintype X] (f : X → ℕ) {a b c : ℕ}
    (hc : Fintype.card X ≤ 2^c) (hf : ∀ x, f x ≤ a * 2^b) :
    ∑ x, f x ≤ a * 2^(b+c) := by
  refine (sum_le_sum (s := univ) (fun x _ => hf x)).trans ?_
  rw [sum_const_nat (m := a*2^b) (fun _ _ => rfl), card_univ, Nat.mul_comm,
    Nat.pow_add, ← Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ hc

variable {A : Type} [Fintype A] [DecidableEq A] {d : ℕ}

private theorem core_cost (C : Finset (A ⊕ A))
    (hn : 16 ≤ Fintype.card (A ⊕ A)) (hd : d^8 ≤ Fintype.card (A ⊕ A)) :
    (∑ σ : Cfg A d, if Fintype.card (A ⊕ A) ^ 3 ≤ C.card ^ 4 ∧
        (∀ i ∈ C, 2 ≤ (C ∩ cfgGraph σ i).card) then
      ∑ z : C → ZMod 2, (coreTables (cfgGraph σ) d C z).card else 0) ≤
    (Fintype.card (Pin A d)).factorial *
      2^(((10+2*d)*Fintype.card (A ⊕ A) + Fintype.card (A ⊕ A)) + d*Fintype.card (A ⊕ A)) := by
  by_cases hm : Fintype.card (A ⊕ A) ^ 3 ≤ C.card ^ 4
  · simp only [hm, true_and]
    rw [sum_candidateMass (d:=d) cfgGraph C (cfgMask C)]
    refine sum_cost _ ?_ (fun s => sum_cost _ ?_ (fun z => candidate_budget C s z hn hd hm))
    · rw [Fintype.card_fun, Fintype.card_finset, Fintype.card_fin, Fintype.card_coe,
        ← Nat.pow_mul]
      exact Nat.pow_le_pow_right Nat.zero_lt_two (Nat.mul_le_mul_left _ (card_le_univ C))
    · rw [Fintype.card_fun, Fintype.card_coe, ZMod.card]
      exact Nat.pow_le_pow_right Nat.zero_lt_two (card_le_univ C)
  · simp only [hm, false_and, if_false, sum_const_zero, Nat.zero_le]

/-- Sum of table counts over simple pairings, with all pairings used as
the normalization on the right. -/
theorem total_core_cost (hn : 16 ≤ Fintype.card (A ⊕ A))
    (hd : d^8 ≤ Fintype.card (A ⊕ A)) :
    (∑ σ : Cfg A d, coreMass (cfgGraph σ) d) ≤
      (Fintype.card (Pin A d)).factorial * 2^((12+3*d)*Fintype.card (A ⊕ A)) := by
  unfold coreMass
  rw [sum_comm]
  have he : (12+3*d)*Fintype.card (A ⊕ A) =
      ((10+2*d)*Fintype.card (A ⊕ A) + Fintype.card (A ⊕ A)) + d*Fintype.card (A ⊕ A) +
        Fintype.card (A ⊕ A) := by ring
  rw [he]
  exact sum_cost _ Fintype.card_finset.le (fun C => core_cost C hn hd)

/-- Common exponential upper bound for the inverse simplicity fraction. -/
theorem simple_overhead (hsize : 2*(d*d) < Fintype.card (Pin A d))
    (hn : 0 < Fintype.card (A ⊕ A)) :
    (Fintype.card (Pin A d)).factorial ≤
      Fintype.card (Cfg A d) * 2^((1+4*d^3)*Fintype.card (A ⊕ A)) := by
  have hs := simple_polynomial hsize
  rw [← Fintype.card_subtype] at hs
  refine hs.trans (Nat.mul_le_mul_left _ ?_)
  have hb : Fintype.card (Pin A d) ≤ d * Fintype.card (A ⊕ A) := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_sum, Nat.mul_comm]
    exact Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
  have hp : Fintype.card (Pin A d) ≤ 2^(d * Fintype.card (A ⊕ A)) :=
    hb.trans Nat.lt_two_pow_self.le
  calc
    _ ≤ 2 * ((2^(d * Fintype.card (A ⊕ A))) ^ 2) ^ (2 * (d*d)) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.pow_le_pow_left hp _) _)
    _ = 2^(1+4*d^3*Fintype.card (A ⊕ A)) := by
      rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.pow_add 2 1]
      congr 2
      ring
    _ ≤ _ := Nat.pow_le_pow_right Nat.zero_lt_two (by rw [Nat.add_mul, one_mul]; omega)

/-- The actual simple-configuration average. -/
theorem cfg_coreMoment (hn : 16 ≤ Fintype.card (A ⊕ A))
    (hd : d^8 ≤ Fintype.card (A ⊕ A))
    (hsize : 2*(d*d) < Fintype.card (Pin A d)) :
    (∑ σ : Cfg A d, coreMass (cfgGraph σ) d) ≤
      Fintype.card (Cfg A d) * 2^((13+3*d+4*d^3)*Fintype.card (A ⊕ A)) := by
  refine (total_core_cost hn hd).trans ((Nat.mul_le_mul_right _
    (simple_overhead hsize (by omega))).trans_eq ?_)
  rw [Nat.mul_assoc, ← Nat.pow_add, ← Nat.add_mul]
  congr 3
  ring

/-- The uniform labelled graph average has the same bound. -/
theorem sample_coreMoment (N : ℕ) (hn : 16 ≤ size N)
    (hd : d^8 ≤ size N) (hsize : 2*(d*d) < N*d) :
    (∑ G ∈ sample d N, coreMass G d) ≤
      (sample d N).card * 2^((13+3*d+4*d^3)*size N) := by
  have h := cfg_coreMoment (A := Fin N) hn hd
    (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; exact hsize)
  rw [cfg_sample_sum d (fun G => coreMass G d), cfg_sample_card, Nat.mul_assoc] at h
  exact Nat.le_of_mul_le_mul_left h (Nat.pow_pos (Nat.factorial_pos _))

#print axioms total_core_cost
#print axioms simple_overhead
#print axioms cfg_coreMoment
#print axioms sample_coreMoment
end
end Comb.Critical.Pair

namespace Comb.Critical
open Filter
set_option autoImplicit false

/-- The table first moment is now established for every fixed positive
degree in the uniform simple bipartite model. -/
theorem coreMoment_proved (d : ℕ) (hd : 0 < d) : CoreMoment d (13+3*d+4*d^3) := by
  filter_upwards [eventually_ge_atTop 16, eventually_ge_atTop (d^8),
    eventually_gt_atTop (2*(d*d))] with N hn hs ht
  have hN : N ≤ size N := by simp [size, Sites]
  exact Pair.sample_coreMoment N (hn.trans hN) (hs.trans hN)
    (ht.trans_le (Nat.le_mul_of_pos_right _ hd))

theorem thin_whp {d : ℕ} (hd : 0 < d) (δ : ℝ) (hδ : 0 < δ) : Whp d (Thin δ) :=
  (coreMoment_proved d hd).thin δ hδ

/-- Only the maximum induced forest estimate remains on the upper side. -/
theorem upper_of_sparse {d : ℕ} (hd : 0 < d) {q : ℝ} (hq : 0 ≤ q)
    (hf : Whp d (Sparse q)) : gamma d ≤ q :=
  upper hq (thin_whp hd) hf

#print axioms coreMoment_proved
#print axioms thin_whp
#print axioms upper_of_sparse
end Comb.Critical
