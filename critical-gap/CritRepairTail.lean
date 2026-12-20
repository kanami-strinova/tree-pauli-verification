import CritRepairSwitch

/-!
# Counting trapped neighbourhoods

In the simple pairing model a prescribed set of m vertices sending every
port into (d-2)m vertices has a sufficiently small probability for a union
bound over both sets. The cost after this union is at most (C m/N)^m.
-/

namespace Comb.Critical.Repair
open Finset Filter Real
open scoped Classical Topology
noncomputable section
set_option autoImplicit false

variable {m N k d : ℕ}

def loss (d : ℕ) : ℝ := exp 1 * exp 1 * (2*((d-2 : ℕ) : ℝ))^d

private theorem choose_test (hN : 0 < N) (hk : k ≤ N) (m : ℕ) :
    (N.choose k : ℝ) * ((m : ℝ)/N)^k ≤ exp 1 ^ m := by
  let y := (m : ℝ)/N
  have hy : 0 ≤ y := by unfold y; positivity
  calc
    _ = y^k * (N.choose k : ℝ) := mul_comm _ _
    _ ≤ (y+1)^N := by
      rw [add_pow]
      simp only [one_pow, mul_one]
      exact single_le_sum (f := fun j => y^j * (N.choose j : ℝ))
        (fun _ _ => by positivity) (mem_range.mpr (Nat.lt_succ_of_le hk))
    _ ≤ exp y ^ N := pow_le_pow_left₀ (by positivity) (add_one_le_exp _) _
    _ = exp 1 ^ m := by
      rw [← exp_nat_mul, ← exp_nat_mul, mul_one, mul_div_cancel₀ _ (by positivity : (N : ℝ) ≠ 0)]

theorem entropy_cost (hN : 0 < N) (hd : 2 ≤ d) (hm : m ≤ N) (hl : (d-2)*m ≤ N) :
    (N.choose m : ℝ) * (N.choose ((d-2)*m) : ℝ) * (2*(((d-2)*m : ℕ) : ℝ)/N)^(m*d) ≤
      (loss d * (m/N : ℝ))^m := by
  let y := (m : ℝ)/N
  let c := (2*((d-2 : ℕ) : ℝ))
  have h1 := choose_test hN hm m
  have h2 := choose_test hN hl m
  have hc : (2*(((d-2)*m : ℕ) : ℝ)/N)^(m*d) =
      (c^d)^m * (y^m * y^((d-2)*m) * y^m) := by
    rw [show 2*(((d-2)*m : ℕ) : ℝ)/N = c*y by
      unfold c y; rw [Nat.cast_mul]; ring, mul_pow, ← pow_mul, Nat.mul_comm m d,
      ← pow_add, ← pow_add]
    have he : m + (d-2)*m + m = d*m := by
      rw [Nat.sub_mul]
      have hmul := Nat.mul_le_mul_right m hd
      omega
    rw [he]
  let u := (N.choose m : ℝ)
  let v := (N.choose ((d-2)*m) : ℝ)
  have hpos : 0 ≤ y := by unfold y; positivity
  have hcp : 0 ≤ c := by unfold c; positivity
  calc
    _ = (u*y^m) * (v*y^((d-2)*m)) * ((c^d)^m*y^m) := by rw [hc]; unfold u v; ring
    _ ≤ exp 1^m * exp 1^m * ((c^d)^m*y^m) :=
      mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 (by positivity) (by positivity)) (by positivity)
    _ = _ := by unfold loss c y; rw [← mul_pow, ← mul_pow, ← mul_pow]; ring

def trapAt (d N m : ℕ) : Finset (ForestPair d N) :=
  let W := powersetCard m (univ : Finset (Fin N)) ×ˢ powersetCard ((d-2)*m) univ
  W.biUnion fun p => lands (p.1 ×ˢ (univ : Finset (Fin d))) p.2

theorem trapAt_bound (hN : 0 < N) (hd : 2 ≤ d) (hm : m ≤ N) (hl : (d-2)*m ≤ N)
    (hs : 2*(m*d + 2*(d*d)) ≤ N*d) :
    ((trapAt d N m).card : ℝ) ≤ Fintype.card (Pair.Cfg (Fin N) d) * (loss d * (m/N : ℝ))^m := by
  let W := powersetCard m (univ : Finset (Fin N)) ×ˢ
    powersetCard ((d-2)*m) (univ : Finset (Fin N))
  let b := Fintype.card (Pair.Cfg (Fin N) d) * (2*(((d-2)*m : ℕ) : ℝ)/N)^(m*d)
  unfold trapAt
  dsimp only
  refine (Nat.cast_le (α := ℝ) |>.mpr card_biUnion_le).trans ?_
  rw [Nat.cast_sum]
  calc
    _ ≤ ∑ _p ∈ W, b := by
      apply sum_le_sum
      rintro ⟨A,B⟩ hp
      have ha : (A ×ˢ (univ : Finset (Fin d))).card = m*d := by
        rw [card_product, (mem_powersetCard.mp (mem_product.mp hp).1).2,
          card_univ, Fintype.card_fin]
      have hb : B.card = (d-2)*m := (mem_powersetCard.mp (mem_product.mp hp).2).2
      have hh := lands_bound (A ×ˢ univ) B (d := d) (by omega) hN (by rw [ha]; exact hs)
      rw [ha,hb] at hh
      exact hh
    _ ≤ _ := by
      unfold W b
      rw [sum_const, nsmul_eq_mul, card_product, card_powersetCard, card_powersetCard,
        card_univ, Fintype.card_fin, Nat.cast_mul, mul_left_comm]
      exact mul_le_mul_of_nonneg_left (entropy_cost hN hd hm hl) (Nat.cast_nonneg _)

private theorem loss_nonneg (d : ℕ) : 0 ≤ loss d := by unfold loss; positivity

private theorem geom_term (hN : 0 < N) (hm : 0 < m)
    (hc : 4 * loss d * m ≤ N) :
    (loss d * (m/N : ℝ))^m ≤ (4 * loss d / N) * (1/2)^m := by
  have hp := loss_nonneg d
  have hn : 0 < (N : ℝ) := by positivity
  have hb : loss d * (m/N : ℝ) ≤ 1/4 := by
    rw [← mul_div_assoc, div_le_iff₀ hn]
    linarith
  have h2 : (m : ℝ) ≤ (2 : ℝ)^m := by exact_mod_cast (Nat.lt_two_pow_self (n := m)).le
  calc
    _ = loss d * (m/N : ℝ) * (loss d * (m/N : ℝ))^(m-1) := by
      rw [← pow_succ', Nat.sub_add_cancel hm]
    _ ≤ loss d * (2^m/N : ℝ) * (1/4)^(m-1) := by
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h2 hn.le) hp)
        (pow_le_pow_left₀ (by positivity) hb _) (by positivity) (by positivity)
    _ = _ := by
      rw [show (1/4 : ℝ)^(m-1) = 4 * (1/4 : ℝ)^m by
        cases m with
        | zero => omega
        | succ m => rw [Nat.add_sub_cancel, pow_succ]; ring]
      rw [show (1/2 : ℝ)^m = 2^m * (1/4 : ℝ)^m by
        rw [← mul_pow]; norm_num]
      ring

/-- A fixed integer reciprocal controls how small the repair set must be. -/
def traps (d N K : ℕ) : Finset (ForestPair d N) :=
  ((range (N+1)).filter fun m => 0 < m ∧ K*m ≤ N).biUnion (trapAt d N)

theorem traps_bound {K : ℕ} (hd : 2 ≤ d) (hK : 4 ≤ K) (hKd : d ≤ K)
    (hl : 4 * loss d ≤ K) (hN : 8*d ≤ N) :
    ((traps d N K).card : ℝ) ≤ Fintype.card (Pair.Cfg (Fin N) d) * (8 * loss d / N) := by
  let S := (range (N+1)).filter fun m => 0 < m ∧ K*m ≤ N
  have hn : 0 < N := by omega
  have hp := loss_nonneg d
  have hg : (∑ m ∈ S, (1/2 : ℝ)^m) ≤ 2 := by
    refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)).trans ?_
    linarith only [geom_sum_mul (1/2 : ℝ) (N+1), show (0:ℝ) ≤ (1/2 : ℝ)^(N+1) by positivity]
  unfold traps
  refine (Nat.cast_le (α := ℝ) |>.mpr card_biUnion_le).trans ?_
  rw [Nat.cast_sum]
  calc
    _ ≤ ∑ m ∈ S, (Fintype.card (Pair.Cfg (Fin N) d) * (4 * loss d / N)) * (1/2)^m := by
      apply sum_le_sum
      intro m h
      obtain ⟨hr,hm,hk⟩ := mem_filter.mp h
      have hsmall := (Nat.mul_le_mul_right m hK).trans hk
      have hs : 2*(m*d + 2*(d*d)) ≤ N*d := by
        linarith only [Nat.mul_le_mul_right d hsmall, Nat.mul_le_mul_right d hN]
      have hc : 4 * loss d * (m : ℝ) ≤ N :=
        (mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg _)).trans (by exact_mod_cast hk)
      refine (trapAt_bound hn hd (Nat.le_of_lt_succ (mem_range.mp hr))
        ((Nat.mul_le_mul_right _ (by omega : d-2 ≤ K)).trans hk) hs).trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (geom_term hn hm hc) (Nat.cast_nonneg _)
    _ ≤ _ := by
      rw [← mul_sum]
      refine (mul_le_mul_of_nonneg_left hg (by positivity)).trans_eq ?_
      ring

#print axioms entropy_cost
#print axioms trapAt_bound
#print axioms traps_bound

end
end Comb.Critical.Repair
