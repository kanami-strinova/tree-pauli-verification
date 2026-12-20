import CritForestTest

/-!
# Conditioning independent slots on an exact total

The binomial mass at the integral mean is maximal, including the two
endpoint parameters 0 and 1. Thus the loss is at most the number of
possible totals. The final estimates count masks with no independence
assumption on the event itself.
-/

namespace Comb.Critical
open Real Finset Filter
open scoped Topology
noncomputable section
set_option autoImplicit false

variable {n k i d N : ℕ} {y : ℝ}

private def atom (n i : ℕ) (y : ℝ) := y^i * (1-y)^(n-i) * (n.choose i : ℝ)

private theorem atom_step (hi : i < n) (y : ℝ) :
    ((i : ℝ)+1) * (atom n (i+1) y - atom n i y) =
      (y^i * (1-y)^(n-(i+1)) * (n.choose i : ℝ)) * (n*y + y - (i+1)) := by
  have hh : (n.choose (i+1) : ℝ) * ((i : ℝ)+1) = (n.choose i : ℝ) * ((n-i : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_succ_right_eq n i
  rw [Nat.cast_sub hi.le] at hh
  unfold atom
  rw [pow_succ y, show n-i = n-(i+1)+1 by omega, pow_succ (1-y)]
  linarith only [congrArg (fun w : ℝ => w * y^i * y * (1-y)^(n-(i+1))) hh]

private theorem atom_max (hk : k ≤ n) (hy : 0 ≤ y) (hy' : y ≤ 1)
    (h : (k : ℝ) = n*y) (hi : i ≤ n) : atom n i y ≤ atom n k y := by
  have hp (j : ℕ) : 0 ≤ y^j * (1-y)^(n-(j+1)) * (n.choose j : ℝ) :=
    mul_nonneg (mul_nonneg (pow_nonneg hy _) (pow_nonneg (sub_nonneg.mpr hy') _))
      (Nat.cast_nonneg _)
  rcases le_total i k with hik | hki
  · clear hi
    induction hik using Nat.decreasingInduction with
    | self => exact le_rfl
    | of_succ j hj ih =>
      refine le_trans ?_ ih
      have hj' : (j : ℝ) + 1 ≤ k := by exact_mod_cast hj
      apply sub_nonneg.mp
      apply nonneg_of_mul_nonneg_right _ (by positivity : 0 < (j : ℝ)+1)
      rw [atom_step (hj.trans_le hk)]
      exact mul_nonneg (hp j) (by linarith)
  · induction i, hki using Nat.le_induction with
    | base => exact le_rfl
    | succ j hj ih =>
      refine le_trans ?_ (ih (by omega))
      have hj' : (k : ℝ) ≤ j := by exact_mod_cast hj
      apply sub_nonpos.mp
      apply nonpos_of_mul_nonpos_right _ (by positivity : 0 < (j : ℝ)+1)
      rw [atom_step (show j < n by omega)]
      exact mul_nonpos_of_nonneg_of_nonpos (hp j) (by linarith)

/-- Conditioning on the exact integral mean costs at most n+1. -/
theorem forest_binomial_mode (hk : k ≤ n) (hy : 0 ≤ y) (hy' : y ≤ 1)
    (h : (k : ℝ) = n*y) :
    1 ≤ ((n : ℝ)+1) * (n.choose k : ℝ) * (y^k * (1-y)^(n-k)) := by
  calc
    (1 : ℝ) = (y + (1-y))^n := by rw [show y + (1-y) = 1 by ring, one_pow]
    _ = ∑ i ∈ range (n+1), atom n i y := add_pow _ _ _
    _ ≤ ∑ _i ∈ range (n+1), atom n k y :=
      sum_le_sum fun _ hi => atom_max hk hy hy' h (Nat.le_of_lt_succ (mem_range.mp hi))
    _ = _ := by
      rw [sum_const, nsmul_eq_mul, card_range, Nat.cast_add, Nat.cast_one, atom]
      ring

def totalSlots (x : SlotMask d N) := ∑ i, (x i).card

theorem maskMass_eq (x : SlotMask d N) (y : ℝ) :
    maskMass y x = y ^ totalSlots x * (1-y) ^ (N*d-totalSlots x) := by
  have ha (i : Fin N) (_ : i ∈ univ) : (x i).card ≤ d :=
    (card_le_univ _).trans_eq (Fintype.card_fin _)
  unfold maskMass blockMass totalSlots
  rw [prod_mul_distrib, prod_pow_eq_pow_sum, prod_pow_eq_pow_sum,
    sum_tsub_distrib _ ha, sum_const, smul_eq_mul, card_univ, Fintype.card_fin]

theorem conditioned_mask_bound (hk : k ≤ N) (hy : 0 ≤ y) (hy' : y ≤ 1)
    (h : (k : ℝ) = N*y) (E : Finset (SlotMask d N))
    (ht : ∀ x ∈ E, totalSlots x = k*d) :
    (E.card : ℝ) ≤ ((N*d : ℕ) + 1 : ℝ) * ((N*d).choose (k*d) : ℝ) *
      ∑ x ∈ E, maskMass y x := by
  have hkd : ((k*d : ℕ) : ℝ) = ((N*d : ℕ) : ℝ) * y := by
    rw [Nat.cast_mul, Nat.cast_mul, h]
    ring
  have hb := forest_binomial_mode (Nat.mul_le_mul_right d hk) hy hy' hkd
  rw [mul_sum, show (E.card : ℝ) = ∑ _x ∈ E, (1 : ℝ) by simp]
  apply sum_le_sum
  intro x hx
  rw [maskMass_eq, ht x hx]
  exact hb

/-- Masks and subsets of the set of all slots are equivalent. -/
def slotsEquiv (d N : ℕ) : SlotMask d N ≃ Finset (Fin N × Fin d) where
  toFun x := univ.filter fun p => p.2 ∈ x p.1
  invFun T i := univ.filter fun j => (i,j) ∈ T
  left_inv x := by funext i; ext; simp
  right_inv T := by ext; simp

theorem card_slotsEquiv (x : SlotMask d N) :
    (slotsEquiv d N x).card = totalSlots x := by
  change (univ.filter fun p : Fin N × Fin d => p.2 ∈ x p.1).card = _
  rw [card_filter, Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  change (∑ j : Fin d, if j ∈ x i then 1 else 0) = (x i).card
  rw [← sum_filter, filter_mem_eq_inter, univ_inter, ← card_eq_sum_ones]

/-- The denominator for a uniform mask of prescribed size. -/
theorem totalSlots_card (d N k : ℕ) :
    (univ.filter fun x : SlotMask d N => totalSlots x = k*d).card =
      (N*d).choose (k*d) := by
  have hh : (univ : Finset (Fin N × Fin d)).card = N*d := by simp
  rw [← hh, ← card_powersetCard]
  refine card_bij (fun x _ => slotsEquiv d N x) ?_
    (fun _ _ _ _ h => (slotsEquiv d N).injective h) ?_
  · intro x hx
    exact mem_powersetCard.mpr ⟨subset_univ _, by
      rw [card_slotsEquiv]; exact (mem_filter.mp hx).2⟩
  · intro T hT
    obtain ⟨x, rfl⟩ := (slotsEquiv d N).surjective T
    exact ⟨x, mem_filter.mpr ⟨mem_univ _, by
      rw [← card_slotsEquiv]; exact (mem_powersetCard.mp hT).2⟩, rfl⟩

/-- Sharp-scale first moment on uniform subsets of slots. In the sparse
regime the choice of the small shore is included. In the dense regime
the two choices of retained sets are both included. -/
theorem forest_mask_first_moment (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ d : ℕ in atTop, ∃ c : ℝ, c < 0 ∧
      ∀ (N k : ℕ) (y : ℝ), k ≤ N → 0 ≤ y → y ≤ 1 → (k : ℝ) = N*y →
        (4+ε)*log d / (d : ℝ)^2 ≤ y →
        ∀ E : Finset (SlotMask d N), (∀ x ∈ E, totalSlots x = k*d) →
          let bound := (((N*d : ℕ) : ℝ) + 1) * ((N*d).choose (k*d) : ℝ) * exp (N*c)
          (d*y ≤ 16 → (∀ x ∈ E, (univ.filter fun i => (x i).card = 2).card ≤ 2*k) →
            (N.choose k : ℝ) * E.card ≤ bound) ∧
          (16 ≤ d*y → ∀ B : Finset (Fin N), N ≤ 2*B.card →
            (∀ x ∈ E, (∑ i ∈ B, (x i).card) ≤ 2*N) → (4 : ℝ)^N * E.card ≤ bound) := by
  obtain ⟨L, hL, hs⟩ := forest_exponent_uniform ε hε
  filter_upwards [hs, eventually_gt_atTop (0 : ℕ)] with d hd hd'
  let c := max (-(1 / (d : ℝ)^2)) (denseExponent 16)
  have hc : c < 0 := max_lt (neg_neg_of_pos (by positivity)) (forest_dense_uniform 16 le_rfl).2
  refine ⟨c, hc, ?_⟩
  intro N k y hk hy hy' h hcut E ht
  have hh := conditioned_mask_bound hk hy hy' h E ht
  let b := (((N*d : ℕ) : ℝ) + 1) * ((N*d).choose (k*d) : ℝ)
  have htst (a z : ℝ) (ha : 0 ≤ a) (hz : z ≤ c)
      (htest : a * ∑ x ∈ E, maskMass y x ≤ exp (N*z)) :
      a * E.card ≤ b * exp (N*c) := by
    calc
      _ ≤ a * (b * ∑ x ∈ E, maskMass y x) := mul_le_mul_of_nonneg_left hh ha
      _ = b * (a * ∑ x ∈ E, maskMass y x) := mul_left_comm _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (htest.trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg N))))
        (by unfold b; positivity)
  constructor
  · intro hdy hE
    obtain ⟨hy0, _, he⟩ := hd y hcut hdy
    have hpos : 0 < y := lt_of_lt_of_le (by positivity) hy0
    exact htst _ _ (by positivity) (he.trans ((neg_le_neg hy0).trans (le_max_left _ _)))
      (forest_sparse_test hk hpos hy' h L hL E hE)
  · intro hdy B hB hE
    exact htst _ _ (by positivity) ((forest_dense_uniform _ hdy).1.trans (le_max_right _ _))
      (forest_dense_test hy hy' B hB E hE)

/-- Exponential saving absorbs the conditioning cost and the union over
the two shores and all possible sizes. -/
theorem forest_first_moment_vanishes (d : ℕ) {c : ℝ} (hc : c < 0) :
    Tendsto (fun N : ℕ => 2 * ((N : ℝ)+1) * (N*d+1 : ℝ) * exp (N*c)) atTop (𝓝 0) := by
  have ht (j : ℕ) := tendsto_pow_const_mul_const_pow_of_lt_one j
    (exp_nonneg c) (exp_lt_one_iff.mpr hc)
  have h := (((ht 2).const_mul (2*(d : ℝ))).add
    ((ht 1).const_mul (2*(d : ℝ)+2))).add ((ht 0).const_mul 2)
  simp only [mul_zero, add_zero] at h
  refine h.congr' (Eventually.of_forall fun N => ?_)
  simp only [exp_nat_mul]
  ring

#print axioms forest_binomial_mode
#print axioms conditioned_mask_bound
#print axioms totalSlots_card
#print axioms forest_mask_first_moment
#print axioms forest_first_moment_vanishes

end
end Comb.Critical
