import CritConcBlock

/-!
The two-sided moment bound is proved by induction on the number of
unrevealed positions. No martingale or independence assumption is needed.
-/
namespace Comb.Critical.Concentration
open Finset Real
noncomputable section
set_option autoImplicit false

variable {α : Type} [DecidableEq α] {S : Finset (Perm α)} {U : Finset α}
    {c : ℝ}

def Bound (f : Perm α → ℝ) (c : ℝ) (S : Finset (Perm α)) (n : ℕ) : Prop :=
  score f c S * score f (-c) S ≤ (S.card : ℝ)^2 * exp (4*c^2*n)

variable (f : Perm α → ℝ)
    (hL : ∀ (σ : Perm α) (i j : α), |f (σ * Equiv.swap i j) - f σ| ≤ 2)

include hL in
private theorem crossed (h : Block S U) (y : α) {i j : α} (hi : i ∈ U) (hj : j ∈ U)
    (hc : 0 ≤ c) (hc' : c ≤ 1/2) (n : ℕ)
    (h₁ : Bound f c (fiber S y i) n) (h₂ : Bound f c (fiber S y j) n) :
    score f c (fiber S y i) * score f (-c) (fiber S y j) +
    score f c (fiber S y j) * score f (-c) (fiber S y i) ≤
    (fiber S y i).card * (fiber S y j).card *
      (2 * exp (4*c^2*((n:ℝ)+1))) := by
  let u := fun k => score f c (fiber S y k)
  let v := fun k => score f (-c) (fiber S y k)
  let m := ((fiber S y i).card : ℝ)^2 * exp (4*c^2*n)
  have hm : 0 ≤ m := by unfold m; positivity
  have hi' : u i * v i ≤ m := h₁
  have hj' : u j * v j ≤ m := by
    unfold m
    rw [h.same_card hi hj y]
    exact h₂
  have ha : u i * v j ≤ m * exp (2*c) := by
    refine (mul_le_mul_of_nonneg_right (Block.compare f hL h hi hj y hc)
      (score_nonneg f (-c) _)).trans ?_
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right hj' (exp_nonneg _)
  have hb : u j * v i ≤ m * exp (2*c) := by
    refine (mul_le_mul_of_nonneg_right (Block.compare f hL h hj hi y hc)
      (score_nonneg f (-c) _)).trans ?_
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right hi' (exp_nonneg _)
  have hab : u i * v j * (u j * v i) ≤ m^2 := by
    rw [show u i * v j * (u j * v i) = (u i * v i) * (u j * v j) by ring, sq]
    exact mul_le_mul hi' hj' (mul_nonneg (score_nonneg _ _ _) (score_nonneg _ _ _)) hm
  refine (cross_bound hm hc hc' ha hb hab).trans_eq ?_
  unfold m
  rw [h.same_card hi hj y, mul_add (4*c^2), mul_one, exp_add]
  ring

omit [DecidableEq α] in
private theorem pair_sum (U : Finset α) (u v : α → ℝ) :
    (∑ i ∈ U, ∑ j ∈ U, (u i * v j + u j * v i)) =
      2 * ((∑ i ∈ U, u i) * ∑ j ∈ U, v j) := by
  simp only [sum_add_distrib, ← sum_mul, ← mul_sum]
  ring

omit [DecidableEq α] in
private theorem pair_cost (U : Finset α) (w : α → ℝ) (x : ℝ) :
    (∑ i ∈ U, ∑ j ∈ U, w i * w j * (2*x)) =
      2 * ((∑ i ∈ U, w i)^2 * x) := by
  simp only [← sum_mul, ← mul_sum]
  ring

private theorem sum_fiber_card {y : α} (h : ∀ σ ∈ S, σ.symm y ∈ U) :
    ∑ i ∈ U, ((fiber S y i).card : ℝ) = S.card := by
  simpa only [fiber, sum_const, nsmul_eq_mul, mul_one] using
    (sum_fiberwise_of_maps_to (g := fun σ : Perm α => σ.symm y) h (fun _ => (1:ℝ)))

private theorem sum_fiber_score {y : α} (h : ∀ σ ∈ S, σ.symm y ∈ U) (c : ℝ) :
    ∑ i ∈ U, score f c (fiber S y i) = score f c S :=
  sum_fiberwise_of_maps_to (g := fun σ : Perm α => σ.symm y) h (fun σ => exp (c*f σ))

include hL in
private theorem merge (h : Block S U) (y : α) (hy : ∀ σ ∈ S, σ.symm y ∈ U)
    (hc : 0 ≤ c) (hc' : c ≤ 1/2) (n : ℕ)
    (ih : ∀ i ∈ U, Bound f c (fiber S y i) n) :
    Bound f c S (n+1) := by
  have hh := sum_le_sum (s:=U) fun i hi => sum_le_sum (s:=U) fun j hj =>
    crossed f hL h y hi hj hc hc' n (ih i hi) (ih j hj)
  rw [pair_sum U (fun i => score f c (fiber S y i)) (fun i => score f (-c) (fiber S y i)),
    pair_cost U (fun i => ((fiber S y i).card : ℝ)), sum_fiber_card hy,
    sum_fiber_score f hy c, sum_fiber_score f hy (-c)] at hh
  unfold Bound
  rw [Nat.cast_succ]
  exact le_of_mul_le_mul_left hh (by norm_num)

include hL in
theorem bound (hc : 0 ≤ c) (hc' : c ≤ 1/2) (h : Block S U) :
    Bound f c S U.card := by
  induction U using Finset.strongInductionOn generalizing S with
  | _ U ih =>
    rcases S.eq_empty_or_nonempty with hS | ⟨σ,hσ⟩
    · simp [Bound,score,hS]
    rcases U.eq_empty_or_nonempty with hU | ⟨i,hi⟩
    · have hS : S = {σ} := by
        refine eq_singleton_iff_unique_mem.mpr ⟨hσ,fun τ hτ => ?_⟩
        exact Equiv.ext fun j => h.frozen τ hτ σ hσ j (by simp [hU])
      simp only [hS, hU, Bound, score, sum_singleton, card_singleton, card_empty,
        Nat.cast_one, Nat.cast_zero, mul_zero, one_pow, exp_zero, one_mul]
      rw [← exp_add, neg_mul, add_neg_cancel, exp_zero]
    let n := U.card - 1
    have he : U.card = n+1 := (Nat.sub_add_cancel (card_pos.mpr ⟨i,hi⟩)).symm
    rw [he]
    refine merge f hL h (σ i) (h.maps hσ hi) hc hc' n ?_
    intro j hj
    simpa only [card_erase_of_mem hj] using
      ih (U.erase j) (erase_ssubset hj) (h.child (σ i) j)

#print axioms bound
end
end Comb.Critical.Concentration
