import RowMass
import Extraction
import Mathlib.Analysis.MeanInequalities

/-!
# A bound on the product of the two marginal masses

Each port contributes its own label's frequency on its side. Their sum
counts same-side collisions, a subset of all collisions. AM–GM on the
disjoint union controls both marginal products at once.
-/

namespace Comb

open Finset

set_option autoImplicit false

/-- AM–GM with an upper bound on the sum and a common scaling factor. -/
private theorem scaled_prod_bound {I : Type} [Fintype I] (m : I → ℕ) (q c : ℕ)
    (hs : q * (∑ i, m i) ≤ c * Fintype.card I) :
    (q : ℝ) ^ Fintype.card I * (∏ i, (m i : ℝ)) ≤ (c : ℝ) ^ Fintype.card I := by
  by_cases he : Fintype.card I = 0
  · letI : IsEmpty I := Fintype.card_eq_zero_iff.mp he
    rw [Fintype.prod_empty, he, pow_zero, pow_zero, one_mul]
  have hn : 0 < (Fintype.card I : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero he
  let x := fun i => (q : ℝ) * m i
  have hx (i : I) : 0 ≤ x i := by unfold x; positivity
  have hsum : (∑ i, x i) ≤ (c : ℝ) * Fintype.card I := by
    unfold x
    rw [← mul_sum, ← Nat.cast_sum]
    exact_mod_cast hs
  have hone : (∑ _i : I, (1 : ℝ)) = Fintype.card I := by simp
  have hgm := Real.geom_mean_le_arith_mean univ (fun _ : I => 1) x
    (fun _ _ => zero_le_one) (hone.symm ▸ hn) (fun i _ => hx i)
  simp only [Real.rpow_one, hone, one_mul] at hgm
  have hp : 0 ≤ ∏ i, x i := prod_nonneg fun i _ => hx i
  have hpow := pow_le_pow_left₀ (Real.rpow_nonneg hp _) (hgm.trans ((div_le_iff₀ hn).mpr hsum))
    (Fintype.card I)
  rw [Real.rpow_inv_natCast_pow hp he] at hpow
  unfold x at hpow
  rw [prod_mul_distrib, prod_const, card_univ] at hpow
  exact hpow

private theorem massProd_sq {I Q : Type} [Fintype I] [DecidableEq Q] (a : I → Q) :
    massProd a ^ 2 = ∏ i, (freq a (a i) : ℝ) := by
  unfold massProd
  rw [← prod_pow]
  exact prod_congr rfl fun i _ => Real.sq_sqrt (Nat.cast_nonneg _)

/-- A collision bound for both sides together controls their marginal masses. -/
theorem mass_estimate {L R Q : Type} [Fintype L] [Fintype R] [Fintype Q] [DecidableEq Q]
    (a : L → Q) (b : R → Q) (T M : ℕ) (hl : Fintype.card L = T) (hr : Fintype.card R = T)
    (h : lowCollision (id : L ⊕ R → L ⊕ R) M (Sum.elim a b)) :
    (Fintype.card Q : ℝ) ^ T * (massProd a * massProd b) ≤
      (2 * (T : ℝ) + 2 * Fintype.card Q * M) ^ T := by
  let m : L ⊕ R → ℕ := Sum.elim (fun i => freq a (a i)) (fun j => freq b (b j))
  have hside (p : L ⊕ R) : m p ≤ freq (Sum.elim a b) (Sum.elim a b p) := by
    cases p with
    | inl i =>
      exact card_le_card_of_injOn Sum.inl
        (fun _ hj => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hj).2⟩) Sum.inl_injective.injOn
    | inr j =>
      exact card_le_card_of_injOn Sum.inr
        (fun _ hi => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2⟩) Sum.inr_injective.injOn
  have hc : Fintype.card (L ⊕ R) = T + T := by rw [Fintype.card_sum, hl, hr]
  have hs : Fintype.card Q * (∑ p, m p) ≤
      (2 * T + 2 * Fintype.card Q * M) * Fintype.card (L ⊕ R) := by
    refine (Nat.mul_le_mul_left _ (sum_le_sum (fun p _ => hside p))).trans (le_trans h ?_)
    rw [Nat.add_mul, hc, Nat.two_mul T]
  have hp := scaled_prod_bound m _ _ hs
  rw [hc, Fintype.prod_sum_type] at hp
  push_cast at hp
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_two, mul_pow, massProd_sq, massProd_sq]
  exact hp

#print axioms mass_estimate

end Comb
