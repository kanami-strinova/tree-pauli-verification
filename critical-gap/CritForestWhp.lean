import CritForestGraph

/-!
# The induced forest bound for uniformly labelled regular bipartite graphs

For each sufficiently large fixed degree the first-moment exponent
is negative. A polynomial allowance for conditioning on simplicity
suffices, even with the union over all retained sizes and both shores.
-/

namespace Comb.Critical
open Finset Filter Real
open scoped Classical Topology
noncomputable section
set_option autoImplicit false

variable {d N : ℕ}

/-- A common upper bound on the inverse fraction of simple pairings. -/
def forestSimpleCost (d N : ℕ) : ℝ := 2 * ((N*d : ℝ)^2)^(2*(d*d))

theorem forest_simple_cost (h : 2*(d*d) < N*d) :
    (Fintype.card (ForestPair d N) : ℝ) ≤
      Fintype.card (Pair.Cfg (Fin N) d) * forestSimpleCost d N := by
  have ht : Fintype.card (Pair.Pin (Fin N) d) = N*d := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  have hs := Pair.simple_polynomial (A := Fin N) (d := d) (by rw [ht]; exact h)
  rw [← Fintype.card_perm, ← Fintype.card_subtype, ht] at hs
  unfold forestSimpleCost
  exact_mod_cast hs

/-- Transfer any finite exceptional set whose simple pairing lifts
are rare relative to *all* pairings. -/
theorem forest_transfer (h : 2*(d*d) < N*d)
    (E : Graph N → Prop) [DecidablePred E] (b : ℝ) (hb : 0 ≤ b)
    (he : ((univ.filter fun σ : Pair.Cfg (Fin N) d => E (Pair.cfgGraph σ)).card : ℝ) ≤
      Fintype.card (ForestPair d N) * b) :
    (((sample d N).filter E).card : ℝ) ≤ (sample d N).card * (forestSimpleCost d N * b) := by
  have ht := he.trans (mul_le_mul_of_nonneg_right (forest_simple_cost h) hb)
  rw [Pair.cfg_sample_filter, Pair.cfg_sample_card, Nat.cast_mul, Nat.cast_mul] at ht
  apply le_of_mul_le_mul_left _ (Nat.cast_pos (α := ℝ) |>.mpr
    (Nat.pow_pos (n := size N) (Nat.factorial_pos d)))
  simpa only [mul_assoc] using ht

/-- Explicit upper bound on the probability of an oversized forest. -/
def forestTail (d N : ℕ) (c : ℝ) : ℝ :=
  forestSimpleCost d N * (2*((N : ℝ)+1)*(N*d+1 : ℝ)*exp (N*c))

theorem forest_tail_tendsto (d : ℕ) {c : ℝ} (hc : c < 0) :
    Tendsto (fun N => forestTail d N c) atTop (𝓝 0) := by
  let p := 2 * (2 * (d*d))
  have ht (j : ℕ) := tendsto_pow_const_mul_const_pow_of_lt_one j
    (exp_nonneg c) (exp_lt_one_iff.mpr hc)
  have h := ((((ht (p+2)).const_mul (d : ℝ)).add
    ((ht (p+1)).const_mul ((d : ℝ)+1))).add (ht p)).const_mul (4*(d : ℝ)^p)
  simp only [mul_zero, add_zero] at h
  refine h.congr' (Eventually.of_forall fun N => ?_)
  simp only [forestTail, forestSimpleCost, exp_nat_mul, ← pow_mul, pow_add, mul_pow, p]
  ring

/-- The first-moment estimate transferred to the labelled sample.
The exponent c may depend on d, and is uniform in N. -/
theorem forest_graph_tail (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ d : ℕ in atTop, ∃ c : ℝ, c < 0 ∧
      ∀ᶠ N : ℕ in atTop, (((sample d N).filter fun G =>
        ¬ Sparse (1/2 + (2+ε)*scale d) N G).card : ℝ) ≤
        (sample d N).card * forestTail d N c := by
  filter_upwards [forest_pair_first_moment (2*ε) (by positivity), eventually_gt_atTop 1]
    with d hd hd'
  obtain ⟨c, hc, hb⟩ := hd
  let t := (4+2*ε)*log d / (d : ℝ)^2
  have ht : 0 ≤ t := by
    have hl : 0 < log d := log_pos (by exact_mod_cast hd')
    unfold t
    positivity
  have he : 1/2 + (2+ε)*scale d = (1+t)/2 := by
    unfold scale t
    ring
  refine ⟨c, hc, ?_⟩
  filter_upwards [eventually_gt_atTop (2*(d*d))] with N hN
  have hsize := hN.trans_le (Nat.le_mul_of_pos_right N (by omega : 0 < d))
  rw [he]
  exact forest_transfer hsize _ _ (by positivity) (forest_pair_tail ht (by omega) (fun k => hb N k (by omega)))

/-- Sharp upper bound for the induced forest density. This theorem
concerns the original uniform simple graph model with both shores labelled. -/
theorem forest_whp (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ d : ℕ in atTop, Whp d (Sparse (1/2 + (2+ε)*scale d)) := by
  filter_upwards [forest_graph_tail ε hε] with d hd
  obtain ⟨c, hc, htail⟩ := hd
  intro δ hδ
  filter_upwards [eventually_gt_atTop d, htail,
    (forest_tail_tendsto d hc).eventually_lt_const hδ] with N hN hbad hsmall
  refine ⟨cyclic_sample_nonempty (by omega) hN.le, ?_⟩
  have he := filter_card_add_filter_neg_card_eq_card (s := sample d N)
    (Sparse (1/2 + (2+ε)*scale d) N)
  have hh := congrArg (Nat.cast (R := ℝ)) he
  rw [Nat.cast_add] at hh
  linarith only [hh, hbad.trans (mul_le_mul_of_nonneg_left hsmall.le
    (Nat.cast_nonneg (α := ℝ) (sample d N).card))]

/-- The upper bound on the critical gap now only needs the rank estimate. -/
theorem forest_upper (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ d : ℕ in atTop, (∀ δ : ℝ, 0 < δ → Whp d (Thin δ)) →
      gamma d ≤ 1/2 + (2+ε)*scale d := by
  filter_upwards [forest_whp ε hε, eventually_gt_atTop 1] with d hw hd
  have hp := scale_pos hd
  exact fun h => upper (by positivity) h hw

#print axioms forest_transfer
#print axioms forest_tail_tendsto
#print axioms forest_graph_tail
#print axioms forest_whp
#print axioms forest_upper

end
end Comb.Critical
