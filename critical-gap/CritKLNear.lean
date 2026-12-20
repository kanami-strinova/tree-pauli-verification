import CritKLTable

/-! Compactness transfers the entropy rate from exact uniform marginals to
integer colour classes with a one-vertex rounding error. -/
namespace Comb.CritKL
open Finset Real Filter
open scoped Topology
set_option autoImplicit false
noncomputable section

variable {d k N : ℕ}

structure Rounded (N : ℕ) (p : Table k) : Prop where
  unit : p ∈ Set.Icc (0 : Table k) 1
  row : ∀ i, |(∑ j, p (i,j)) - 1 / (k:ℝ)| ≤ 1 / (N:ℝ)
  col : ∀ j, |(∑ i, p (i,j)) - 1 / (k:ℝ)| ≤ 1 / (N:ℝ)

theorem continuous_F (d k : ℕ) : Continuous (F d : Table k → ℝ) := by
  have h (s : ℕ) (X : Rect k) : Continuous (fun p : Table k => W p s (fun _ => 1) X) := by
    induction s generalizing X with
    | zero => exact continuous_const
    | succ s ih =>
      simp only [W_left, op]
      exact continuous_finset_sum _ fun a _ => (continuous_apply a).mul (ih _)
  exact h d _

theorem continuous_entropy (k : ℕ) : Continuous (entropy : Table k → ℝ) :=
  (continuous_finset_sum _ fun a _ => continuous_mul_log.comp (continuous_apply a)).neg

private theorem marginal_limit {u : ℕ → ℝ} {m : ℝ} {n : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    (hu : Tendsto u atTop (𝓝 m))
    (h : ∀ i, |u i - 1 / (k : ℝ)| ≤ 1 / (n i : ℝ)) : m = 1 / (k : ℝ) := by
  have hh := (hu.sub_const (1 / (k : ℝ))).abs
  have h₀ := (tendsto_const_nhds (x := (1:ℝ))).div_atTop
    ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hn)
  exact sub_eq_zero.mp (abs_nonpos_iff.mp (le_of_tendsto_of_tendsto' hh h₀ h))

theorem rounded_limit {p : ℕ → Table k} {n : ℕ → ℕ} {P : Table k}
    (hn : Tendsto n atTop atTop) (hp : Tendsto p atTop (𝓝 P))
    (h : ∀ i, Rounded (n i) (p i)) : Balanced P := by
  constructor
  · intro a
    exact ge_of_tendsto' ((continuous_apply a).tendsto P |>.comp hp)
      (fun i => (h i).unit.1 a)
  · intro i
    exact marginal_limit hn
      (tendsto_finset_sum _ fun j _ => (continuous_apply (i,j)).tendsto P |>.comp hp)
      (fun l => (h l).row i)
  · intro j
    exact marginal_limit hn
      (tendsto_finset_sum _ fun i _ => (continuous_apply (i,j)).tendsto P |>.comp hp)
      (fun l => (h l).col j)

theorem rounded_rate_of_balanced (hk : 2*d < k) {R ε : ℝ} (hε : 0 < ε)
    (h : ∀ p : Table k, Balanced p → entropy p + log (F d p) ≤ R) :
    ∀ᶠ N : ℕ in atTop, ∀ p : Table k, Rounded N p →
      0 < F d p ∧ entropy p + log (F d p) ≤ R + ε := by
  by_contra H
  rw [not_eventually] at H
  obtain ⟨n,hn,he⟩ := extraction_of_frequently_atTop H
  push_neg at he
  choose p hp hbad using he
  obtain ⟨P, _, φ, hφ, hP⟩ := (isCompact_Icc (a := (0 : Table k)) (b := 1)).tendsto_subseq
    (fun i => (hp i).unit)
  have hb : Balanced P := rounded_limit (hn.tendsto_atTop.comp hφ.tendsto_atTop) hP
    (fun i => hp (φ i))
  have hpos := F_pos hb hk (le_refl d)
  have hF := ((continuous_F d k).tendsto P).comp hP
  have hE := ((continuous_entropy k).tendsto P).comp hP
  have hL := hE.add (hF.log hpos.ne')
  have hlt := (h P hb).trans_lt (lt_add_of_pos_right R hε)
  obtain ⟨i,hi,hj⟩ := ((hF.eventually (lt_mem_nhds hpos)).and
    (hL.eventually (gt_mem_nhds hlt))).exists
  exact (not_lt.mpr (hbad (φ i) hi).le) hj

theorem rounded_rate_eventually {η : ℝ} (hη : 0 < η) :
    ∀ᶠ d : ℕ in atTop, ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      ∀ p : Table (colours η d), Rounded N p →
      0 < F d p ∧ entropy p + log (F d p) ≤
        2 * (log (colours η d) + log (singleRate (colours η d) d)) + ε := by
  filter_upwards [entropy_rate_bound hη, colours_large hη] with d h hk
  exact fun ε hε => rounded_rate_of_balanced (by omega) hε h

#print axioms rounded_rate_eventually
end
end Comb.CritKL
