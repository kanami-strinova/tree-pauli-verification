import CritForest

/-!
# Exponential tests for independent half-edge sampling

A sample assigns a set of selected slots to each opposite vertex.
All estimates are finite sums over these assignments. The cost of
conditioning on the exact total is kept separate.
-/

namespace Comb.Critical
open Real Finset Filter
open scoped Topology
noncomputable section
set_option autoImplicit false

abbrev SlotMask (d N : ℕ) := Fin N → Finset (Fin d)

variable {d N : ℕ} {y : ℝ}

def blockMass (y : ℝ) (S : Finset (Fin d)) : ℝ :=
  y ^ S.card * (1-y) ^ (d-S.card)

def maskMass (y : ℝ) (x : SlotMask d N) : ℝ :=
  ∏ i, blockMass y (x i)

theorem blockMass_nonneg (hy : 0 ≤ y) (hy' : y ≤ 1) (S : Finset (Fin d)) :
    0 ≤ blockMass y S :=
  mul_nonneg (pow_nonneg hy _) (pow_nonneg (sub_nonneg.mpr hy') _)

theorem blockMass_sum (d : ℕ) (y : ℝ) :
    ∑ S : Finset (Fin d), blockMass y S = 1 := by
  have h := sum_pow_mul_eq_add_pow y (1-y) (univ : Finset (Fin d))
  rw [powerset_univ, card_univ, Fintype.card_fin,
    show y + (1-y) = 1 by ring, one_pow] at h
  exact h

theorem maskMass_sum (d N : ℕ) (y : ℝ) :
    ∑ x : SlotMask d N, maskMass y x = 1 := by
  unfold maskMass
  rw [← Fintype.prod_sum (fun _ : Fin N => fun S : Finset (Fin d) => blockMass y S)]
  simp [blockMass_sum]

private theorem blockMass_two (d : ℕ) (y : ℝ) :
    (∑ S : Finset (Fin d) with S.card = 2, blockMass y S) = twoHit d y := by
  have he : (univ.filter fun S : Finset (Fin d) => S.card = 2) = powersetCard 2 univ := by
    rw [powersetCard_eq_filter, powerset_univ]
  rw [he]
  calc
    _ = ∑ _S ∈ powersetCard 2 (univ : Finset (Fin d)), y^2 * (1-y)^(d-2) := by
      apply sum_congr rfl
      intro S hS
      rw [blockMass, (mem_powersetCard.mp hS).2]
    _ = _ := by
      rw [sum_const, nsmul_eq_mul, card_powersetCard, card_univ, Fintype.card_fin, twoHit]
      ring

/-- A finite version of the exponential Markov bound. The masks are
independent across vertices and the event may be any subfamily. -/
theorem mask_test (hy : 0 ≤ y) (hy' : y ≤ 1)
    (E : Finset (SlotMask d N)) (f : Fin N → Finset (Fin d) → ℝ)
    (c : Fin N → ℝ) (b : ℝ)
    (hE : ∀ x ∈ E, 0 ≤ b + ∑ i, f i (x i))
    (hf : ∀ i, ∑ S, blockMass y S * exp (f i S) ≤ exp (c i)) :
    ∑ x ∈ E, maskMass y x ≤ exp (b + ∑ i, c i) := by
  have hn (x : SlotMask d N) : 0 ≤ maskMass y x :=
    prod_nonneg fun i _ => blockMass_nonneg hy hy' (x i)
  calc
    _ ≤ ∑ x ∈ E, maskMass y x * exp (b + ∑ i, f i (x i)) := by
      apply sum_le_sum
      intro x hx
      exact le_mul_of_one_le_right (hn x) (one_le_exp (hE x hx))
    _ ≤ ∑ x : SlotMask d N, maskMass y x * exp (b + ∑ i, f i (x i)) :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ =>
        mul_nonneg (hn x) (exp_nonneg _)
    _ = exp b * ∏ i, ∑ S, blockMass y S * exp (f i S) := by
      rw [Fintype.prod_sum, mul_sum]
      refine sum_congr rfl fun x _ => ?_
      rw [exp_add, exp_sum, prod_mul_distrib, maskMass]
      ring
    _ ≤ exp (b + ∑ i, c i) := by
      rw [exp_add, exp_sum]
      exact mul_le_mul_of_nonneg_left
        (prod_le_prod (fun _ _ => sum_nonneg fun _ _ =>
          mul_nonneg (blockMass_nonneg hy hy' _) (exp_nonneg _)) (fun i _ => hf i))
        (exp_nonneg _)

/-- Counting the choice of the smaller shore by one binomial term. -/
theorem forest_choose {k : ℕ} (hk : k ≤ N) (hy : 0 < y) (h : (k : ℝ) = N*y) :
    (N.choose k : ℝ) ≤ exp (N * (y * (1-log y))) := by
  have h1 : y^k * (N.choose k : ℝ) ≤ (y+1)^N := by
    rw [add_pow]
    simp only [one_pow, mul_one]
    exact single_le_sum (f := fun j => y^j * (N.choose j : ℝ))
      (fun _ _ => by positivity) (mem_range.mpr (Nat.lt_succ_of_le hk))
  apply le_of_mul_le_mul_left _ (show 0 < y^k by positivity)
  calc
    _ ≤ _ := h1
    _ ≤ exp y ^ N := pow_le_pow_left₀ (by positivity) (add_one_le_exp _) _
    _ = y^k * exp (N * (y * (1-log y))) := by
      rw [← exp_nat_mul, ← exp_log hy, ← exp_nat_mul, ← exp_add, exp_log hy, h]
      congr 1
      ring

private theorem block_two_test (d : ℕ) (y L : ℝ) :
    (∑ S : Finset (Fin d), blockMass y S * exp (if S.card = 2 then -L else 0)) ≤
      exp (-(1-exp (-L)) * twoHit d y) := by
  calc
    _ = ∑ S : Finset (Fin d), (blockMass y S -
            (1-exp (-L)) * (if S.card = 2 then blockMass y S else 0)) := by
      refine sum_congr rfl fun S _ => ?_
      by_cases h : S.card = 2
      · rw [if_pos h, if_pos h]
        ring
      · rw [if_neg h, if_neg h, exp_zero]
        ring
    _ = -(1-exp (-L)) * twoHit d y + 1 := by
      rw [sum_sub_distrib, ← mul_sum, ← sum_filter, blockMass_two, blockMass_sum]
      ring
    _ ≤ _ := add_one_le_exp _

/-- After choosing k vertices, a large forest forces at most 2k blocks
of opposite slots to be hit exactly twice. -/
theorem forest_sparse_test {k : ℕ} (hk : k ≤ N) (hy : 0 < y) (hy' : y ≤ 1)
    (h : (k : ℝ) = N*y) (L : ℝ) (hL : 0 < L) (E : Finset (SlotMask d N))
    (hE : ∀ x ∈ E, (univ.filter fun i => (x i).card = 2).card ≤ 2*k) :
    (N.choose k : ℝ) * ∑ x ∈ E, maskMass y x ≤ exp (N * forestExponent d L y) := by
  let f := fun (_ : Fin N) (S : Finset (Fin d)) => if S.card = 2 then -L else 0
  let c := fun _ : Fin N => -(1-exp (-L)) * twoHit d y
  have hb (x : SlotMask d N) (hx : x ∈ E) : 0 ≤ 2*L*k + ∑ i, f i (x i) := by
    have he := hE x hx
    have ha : ((univ.filter fun i => (x i).card = 2).card : ℝ) ≤ 2*k := by exact_mod_cast he
    unfold f
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    linarith only [mul_le_mul_of_nonneg_left ha hL.le]
  have hm := mask_test hy.le hy' E f c _ hb (fun _ => block_two_test d y L)
  calc
    _ ≤ exp (N * (y * (1-log y))) * exp (2*L*k + ∑ i, c i) :=
      mul_le_mul (forest_choose hk hy h) hm
        (sum_nonneg fun _ _ => prod_nonneg fun _ _ => blockMass_nonneg hy.le hy' _)
        (exp_nonneg _)
    _ = _ := by
      unfold c forestExponent
      rw [← exp_add, sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin, h]
      congr 1
      ring

private theorem block_count_test (d : ℕ) (y : ℝ) (hy : 0 ≤ y) (hy' : y ≤ 1) :
    (∑ S : Finset (Fin d), blockMass y S * exp (-(S.card : ℝ))) ≤
      exp (d * (-(1-exp (-1)) * y)) := by
  have ht := sum_pow_mul_eq_add_pow (y * exp (-1)) (1-y) (univ : Finset (Fin d))
  rw [powerset_univ, card_univ, Fintype.card_fin] at ht
  calc
    _ = (y * exp (-1) + (1-y))^d := by
      rw [← ht]
      refine sum_congr rfl fun S _ => ?_
      rw [show -(S.card : ℝ) = S.card * (-1 : ℝ) by ring, exp_nat_mul, mul_pow, blockMass]
      ring
    _ ≤ exp (-(1-exp (-1)) * y) ^ d := by
      apply pow_le_pow_left₀ (add_nonneg (mul_nonneg hy (exp_nonneg _)) (sub_nonneg.mpr hy'))
      convert add_one_le_exp (-(1-exp (-1)) * y) using 1
      ring
    _ = _ := (exp_nat_mul _ _).symm

/-- When at least half the opposite vertices are retained, test all
their slots. The factor 4^N covers the choices of both retained shores. -/
theorem forest_dense_test (hy : 0 ≤ y) (hy' : y ≤ 1)
    (B : Finset (Fin N)) (hB : N ≤ 2*B.card) (E : Finset (SlotMask d N))
    (hE : ∀ x ∈ E, (∑ i ∈ B, (x i).card) ≤ 2*N) :
    (4 : ℝ)^N * ∑ x ∈ E, maskMass y x ≤ exp (N * denseExponent (d*y)) := by
  let f := fun (i : Fin N) (S : Finset (Fin d)) => if i ∈ B then -(S.card : ℝ) else 0
  let c := fun i : Fin N => if i ∈ B then d * (-(1-exp (-1)) * y) else 0
  have hb (x : SlotMask d N) (hx : x ∈ E) : 0 ≤ 2*(N : ℝ) + ∑ i, f i (x i) := by
    have he : (∑ i ∈ B, ((x i).card : ℝ)) ≤ 2*N := by exact_mod_cast hE x hx
    unfold f
    rw [sum_ite_mem, univ_inter, sum_neg_distrib]
    linarith
  have hf (i : Fin N) : (∑ S, blockMass y S * exp (f i S)) ≤ exp (c i) := by
    by_cases hi : i ∈ B
    · simpa only [f, c, if_pos hi] using block_count_test d y hy hy'
    · simp [f, c, hi, blockMass_sum]
  have hm := mask_test hy hy' E f c _ hb hf
  have hB' : (N : ℝ) ≤ 2*B.card := by exact_mod_cast hB
  have hc : 0 ≤ (d : ℝ) * ((1 - exp (-1)) * y) :=
    mul_nonneg (Nat.cast_nonneg d) (mul_nonneg
      (sub_nonneg.mpr (exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0)).le) hy)
  calc
    _ ≤ (4 : ℝ)^N * exp (2*N + ∑ i, c i) := mul_le_mul_of_nonneg_left hm (by positivity)
    _ = exp (N * log 4 + (2*N + B.card * (d * (-(1-exp (-1)) * y)))) := by
      unfold c
      rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul,
        exp_add (N * log 4), exp_nat_mul,
        exp_log (by norm_num : (0 : ℝ) < 4)]
    _ ≤ _ := exp_le_exp.mpr (by
      unfold denseExponent
      linarith only [mul_le_mul_of_nonneg_right hB' hc])

#print axioms mask_test
#print axioms forest_sparse_test
#print axioms forest_dense_test

end
end Comb.Critical
