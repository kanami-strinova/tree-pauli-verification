import CritKLLikelihood

/-! The actual colouring count on a uniformly permuted set of half-edges.
All the estimates here are for the configuration model, before conditioning
on simplicity. -/
namespace Comb.CritKL
open Finset Real Filter
open scoped Classical Topology
set_option autoImplicit false
noncomputable section

variable {k d N : ℕ}

abbrev Coloring (N k : ℕ) := Fin N → Fin k

def EvenCounts (x : Coloring N k) : Prop :=
  ∀ i, |empirical x i - 1 / (k:ℝ)| ≤ 1 / (N:ℝ)

def Proper (x : Coloring N k) (σ : Perm N d) : Prop :=
  ∀ i, Function.Injective (fun j => x (σ (i,j)).1)

def Z (k : ℕ) (σ : Perm N d) : ℝ :=
  (#{x : Coloring N k | EvenCounts x ∧ Proper x σ} : ℝ)

def pairOK (x : Fin N → Fin k × Fin k) (σ : Perm N d) : Prop :=
  EvenCounts (fun i => (x i).1) ∧ EvenCounts (fun i => (x i).2) ∧
  record (liftLabel d x) σ ∈ successful N (goodPairsOfColors k d)

theorem rounded_pair (x : Fin N → Fin k × Fin k)
    (hx : EvenCounts (fun i => (x i).1)) (hy : EvenCounts (fun i => (x i).2)) :
    Rounded N (empirical x) := by
  constructor
  · exact ⟨fun i => (empirical_unit x i).1, fun i => (empirical_unit x i).2⟩
  · intro i
    have h : ∑ j, freq x (i,j) = freq (fun a => (x a).1) i :=
      joint_sum (fun a => (x a).1) (fun a => (x a).2) i
    simp only [empirical, div_eq_mul_inv, ← sum_mul, ← Nat.cast_sum, h]
    simpa only [empirical, div_eq_mul_inv] using hx i
  · intro j
    have h : ∑ i, freq x (i,j) = freq (fun a => (x a).2) j := by
      rw [← joint_sum (fun a => (x a).2) (fun a => (x a).1) j]
      refine sum_congr rfl fun i _ => ?_
      unfold joint freq
      congr 1
      ext a
      simp [Prod.ext_iff, and_comm]
    simp only [empirical, div_eq_mul_inv, ← sum_mul, ← Nat.cast_sum, h]
    simpa only [empirical, div_eq_mul_inv] using hy j

theorem Z_sq (k : ℕ) (σ : Perm N d) :
    Z k σ ^ 2 = ∑ x : Fin N → Fin k × Fin k, if pairOK x σ then (1:ℝ) else 0 := by
  let E : (Coloring N k × Coloring N k) ≃ (Fin N → Fin k × Fin k) :=
    ⟨fun u i => (u.1 i,u.2 i), fun x => (fun i => (x i).1,fun i => (x i).2),
      fun _ => rfl, fun _ => rfl⟩
  rw [← E.sum_comp, Fintype.sum_prod_type, Z, sq, card_filter, Nat.cast_sum, sum_mul]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun y _ => ?_
  have he : pairOK (E (x,y)) σ ↔
      (EvenCounts x ∧ Proper x σ) ∧ (EvenCounts y ∧ Proper y σ) := by
    simp only [pairOK, E, Equiv.coe_fn_mk, successful, goodPairsOfColors, record, liftLabel,
      mem_filter, mem_univ, true_and, Proper, forall_and]
    tauto
  rw [if_congr he rfl rfl]
  simp [ite_and, mul_ite]
  split_ifs <;> rfl

theorem pair_count (x : Fin N → Fin k × Fin k) (hn : 0 < N) (hd : 0 < d)
    {R : ℝ} (hr : ∀ p : Table k, Rounded N p → 0 < F d p ∧ entropy p + log (F d p) ≤ R) :
    (∑ σ : Perm N d, if pairOK x σ then (1:ℝ) else 0) ≤
    (Fintype.card (Perm N d) : ℝ) * overhead N d k * exp (N * R) * likelihood x := by
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  by_cases hh : EvenCounts (fun i => (x i).1) ∧ EvenCounts (fun i => (x i).2)
  · have he : (univ.filter fun σ : Perm N d => pairOK x σ) =
        (univ.filter fun σ : Perm N d =>
          record (liftLabel d x) σ ∈ successful N (goodPairsOfColors k d)) := by
      ext σ
      simp [pairOK,hh.1,hh.2]
    obtain ⟨hf,h⟩ := hr _ (rounded_pair x hh.1 hh.2)
    rw [he, mul_assoc _ (exp _) _]
    exact (fixed_pair_probability x hn hd).trans
      (mul_le_mul_of_nonneg_left (pair_rate x hn hf h) (by unfold overhead; positivity))
  · have he : (univ.filter fun σ : Perm N d => pairOK x σ) = ∅ :=
      filter_eq_empty_iff.mpr fun σ _ h => hh ⟨h.1,h.2.1⟩
    rw [he,card_empty,Nat.cast_zero]
    exact mul_nonneg (by unfold overhead; positivity) (likelihood_nonneg _)

def penalty (N d k : ℕ) : ℝ := overhead N d k * ((N:ℝ) + 1)^(k*k)
def firstRate (k d : ℕ) := log k + log (singleRate k d)

theorem second_moment_finite (hn : 0 < N) (hd : 0 < d)
    {R : ℝ} (hr : ∀ p : Table k, Rounded N p → 0 < F d p ∧ entropy p + log (F d p) ≤ R) :
    ∑ σ : Perm N d, Z k σ ^ 2 ≤
      (Fintype.card (Perm N d) : ℝ) * penalty N d k * exp (N * R) := by
  simp_rw [Z_sq]
  rw [sum_comm]
  refine (sum_le_sum fun x _ => pair_count x hn hd hr).trans ?_
  rw [← mul_sum]
  have h := likelihood_sum (Fin N) (Fin k × Fin k) (by simpa using hn)
  simp only [Fintype.card_prod,Fintype.card_fin] at h
  refine (mul_le_mul_of_nonneg_left h (show 0 ≤ (Fintype.card (Perm N d) : ℝ) *
    overhead N d k * exp (N * R) by unfold overhead; positivity)).trans_eq ?_
  unfold penalty
  ring

/-- The exponential rate bound for the second moment, with the polynomial
cost of conditioning and summing types still explicit. -/
theorem second_moment_with_penalty {η : ℝ} (hη : 0 < η) :
    ∀ᶠ d : ℕ in atTop, ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      ∑ σ : Perm N d, Z (colours η d) σ ^ 2 ≤
        (Fintype.card (Perm N d) : ℝ) * penalty N d (colours η d) *
          exp (N * (2 * firstRate (colours η d) d + ε)) := by
  filter_upwards [rounded_rate_eventually hη, eventually_gt_atTop 0] with d h hd
  intro ε hε
  filter_upwards [h ε hε, eventually_gt_atTop 0] with N hr hn
  exact second_moment_finite hn hd hr

#print axioms second_moment_with_penalty
end
end Comb.CritKL
