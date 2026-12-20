import CritKLRecords

/-! Summing empirical-word likelihoods and bounding the probability of a
prescribed overlap. The polynomial is independent of the chosen table. -/

namespace Comb.CritKL
open Finset Real Filter
open scoped Classical Topology
set_option autoImplicit false
noncomputable section

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq B]

def likelihood (x : A → B) := ∏ a, empirical x (x a)

omit [Fintype B] in
theorem likelihood_nonneg (x : A → B) : 0 ≤ likelihood x :=
  prod_nonneg fun _ _ => (empirical_unit _ _).1

theorem likelihood_fiber [DecidableEq A] (hn : 0 < Fintype.card A) (u : B → ℕ) :
    (∑ x : A → B with freq x = u, likelihood x) ≤ 1 := by
  by_cases h : ∃ x : A → B, freq x = u
  · obtain ⟨y, rfl⟩ := h
    calc
      _ = ∑ x : A → B with freq x = freq y, ∏ i, empirical y (x i) := by
        refine sum_congr rfl fun x hx => ?_
        have he : empirical x = empirical y := by
          funext b
          rw [empirical, (mem_filter.mp hx).2, empirical]
        rw [likelihood, he]
      _ ≤ ∑ x : A → B, ∏ i, empirical y (x i) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          (fun _ _ _ => prod_nonneg fun _ _ => (empirical_unit _ _).1)
      _ = _ := by
        rw [← Fintype.prod_sum (fun _ : A => empirical y)]
        simp [empirical_sum y hn]
  · have he : (univ.filter fun x : A → B => freq x = u) = ∅ :=
      filter_eq_empty_iff.mpr fun x _ hx => h ⟨x,hx⟩
    simp [he]

theorem likelihood_sum (A B : Type) [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (hn : 0 < Fintype.card A) :
    (∑ x : A → B, likelihood x) ≤ (Fintype.card A + 1 : ℝ)^Fintype.card B := by
  let T := Fintype.piFinset fun _ : B => range (Fintype.card A + 1)
  have hm (x : A → B) (_ : x ∈ univ) : freq x ∈ T :=
    Fintype.mem_piFinset.mpr fun b => mem_range.mpr (Nat.lt_succ_of_le (card_le_univ _))
  rw [← sum_fiberwise_of_maps_to hm]
  refine (sum_le_sum fun u _ => likelihood_fiber hn u).trans_eq ?_
  simp [T]

variable {N d k : ℕ}

theorem likelihood_entropy (x : Fin N → Fin k × Fin k) (hn : 0 < N) :
    likelihood x = exp (-(N:ℝ) * entropy (empirical x)) := by
  have hn' : 0 < (N : ℝ) := by exact_mod_cast hn
  have he : (N : ℝ) * ∑ b, empirical x b * log (empirical x b) =
      ∑ b, (freq x b : ℝ) * log (empirical x b) := by
    rw [mul_sum]
    refine sum_congr rfl fun b _ => ?_
    rw [← mul_assoc, empirical, Fintype.card_fin, mul_div_cancel₀ _ hn'.ne']
  rw [likelihood, prod_by_freq, entropy, neg_mul_neg, he, exp_sum]
  refine prod_congr rfl fun b _ => ?_
  rw [exp_nat_mul]
  by_cases h : freq x b = 0
  · simp [h]
  · rw [exp_log (by unfold empirical; rw [Fintype.card_fin]; positivity)]

def goodPairsOfColors (k d : ℕ) := (univ : Finset (Fin d → Fin k × Fin k)).filter (fun f =>
  Function.Injective (fun i => (f i).1) ∧ Function.Injective (fun i => (f i).2))

def overhead (N d k : ℕ) :=
  (4 * ((N:ℝ) * d + 1)) ^ (k*k)

theorem slot_card (N d : ℕ) : Fintype.card (Slot N d) = N*d := by
  simp [Slot]

theorem perm_card (N d : ℕ) : Fintype.card (Perm N d) = (N*d).factorial := by
  rw [Fintype.card_perm, slot_card]

theorem fixed_pair_probability (x : Fin N → Fin k × Fin k) (hn : 0 < N) (hd : 0 < d) :
    (#{σ : Perm N d | record (liftLabel d x) σ ∈ successful N (goodPairsOfColors k d)} : ℝ) ≤
      (Fintype.card (Perm N d) : ℝ) * overhead N d k * (F d (empirical x)) ^ N := by
  have hh := record_event_bound (liftLabel d x)
    (by rw [slot_card]; exact Nat.mul_pos hn hd) (successful N (goodPairsOfColors k d))
  rw [successful_weight, empirical_lift hd, slot_card, Nat.cast_mul] at hh
  rw [perm_card, overhead, F_eq_matching_probability]
  simpa only [goodPairsOfColors, Fintype.card_prod, Fintype.card_fin] using hh

theorem pair_rate (x : Fin N → Fin k × Fin k) (hn : 0 < N) {R : ℝ}
    (hf : 0 < F d (empirical x))
    (hr : entropy (empirical x) + log (F d (empirical x)) ≤ R) :
    (F d (empirical x))^N ≤ exp (N * R) * likelihood x := by
  rw [likelihood_entropy x hn, ← exp_add]
  conv_lhs => rw [← exp_log hf, ← exp_nat_mul]
  exact exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg N)])

#print axioms likelihood_sum
#print axioms fixed_pair_probability
end
end Comb.CritKL
