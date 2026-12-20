import CritConc
import CritPad
import CritRepairFew

namespace Comb.Critical
open Finset Filter CritKL
open scoped Classical Topology
noncomputable section
set_option autoImplicit false
variable {M N d k K L : ℕ}

open Real
variable [NeZero k]

private theorem cancel_bound {A B P E q : ℝ} (hp : 0 < P) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hl : P ≤ exp q*A) (h : A*B*exp E ≤ P^2) (he : q+q ≤ E) :
    B ≤ P*exp (-q) := by
  rw [exp_neg, ← div_eq_mul_inv, le_div_iff₀ (exp_pos q)]
  apply le_of_mul_le_mul_left _ hp
  calc
    _ ≤ (exp q*A)*(B*exp q) := mul_le_mul_of_nonneg_right hl (by positivity)
    _ = A*B*exp (q+q) := by rw [exp_add]; ring
    _ ≤ A*B*exp E := mul_le_mul_of_nonneg_left (exp_le_exp.mpr he) (by positivity)
    _ ≤ P^2 := h
    _ = _ := sq _

theorem cost_separated {u : ℝ} (hu : u = 1 / (2 * ((K:ℝ)*d)))
    (hd : 0 < d) (hk : 0 < K) (hL : (L:ℝ) ≤ u*N)
    (a : Perm N d) (ha : a ∈ feasible k d N L)
    (b : Perm N d) (hb : ¬ FewBad k K b) :
    u*N ≤ (best k b:ℝ) - best k a := by
  have h₁ := (Nat.cast_le (α := ℝ)).mpr (mem_filter.mp ha).2
  obtain ⟨x,hx⟩ := best_attained k b
  have h₂ : N < K*d*best k b := lt_of_not_ge fun h => hb ⟨x, by rw [← hx] at h; exact h⟩
  have h₃ : (N:ℝ) < (K:ℝ)*d*(best k b:ℝ) := by exact_mod_cast h₂
  have ht : 2*(u*N) < (best k b:ℝ) := by
    rw [hu]
    field_simp
    rw [div_lt_iff₀ (by positivity)]
    linarith
  linarith

theorem few_bad_exp (hd : 0 < d) (hL : 0 < L) (h : OnMultiples d k L)
    (K : ℕ) (hK : 0 < K) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ N : ℕ in atTop,
      ((univ.filter fun σ : Perm N d => ¬ FewBad k K σ).card : ℝ) ≤
        (Fintype.card (Perm N d) : ℝ) * exp (-ε*N) := by
  let u := 1 / (2 * ((K:ℝ)*d))
  have hu : 0 < u := by unfold u; positivity
  let c := min (1/8) (u/(32*d))
  have hc : 0 < c := lt_min (by norm_num) (by positivity)
  have hc' : c ≤ 1/8 := min_le_left _ _
  have hc'' : c * (32*d) ≤ u :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  let ε := c*u/4
  have hε : 0 < ε := by unfold ε; positivity
  refine ⟨ε,hε,?_⟩
  filter_upwards [padding_success hd hL h ε hε,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (L/u)] with N hpad hn
  have hL' : (L:ℝ) ≤ u*N := by rw [mul_comm]; exact (div_le_iff₀ hu).mp hn
  have hconc := perm_concentration (α := Slot N d) (fun σ => (best k σ:ℝ)) best_lip
    (feasible k d N L) (univ.filter fun σ : Perm N d => ¬ FewBad k K σ)
    (fun a ha b hb => cost_separated rfl hd hK hL' a ha b (mem_filter.mp hb).2) hc hc'
  rw [neg_mul, mul_comm ε]
  have hp : (0:ℝ) < Fintype.card (Perm N d) := Nat.cast_pos.mpr Fintype.card_pos
  apply cancel_bound hp (by positivity) (by positivity) hpad hconc
  simp only [Slot, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
  unfold ε
  linarith only [mul_le_mul_of_nonneg_left hc'' (show 0 ≤ c*N by positivity)]

#print axioms few_bad_exp

end
end Comb.Critical

