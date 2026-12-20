import CritKLOptimum
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Pi

/-! Identification of the matching operator with the ordered independent-draw
model and the entropy form of the second-moment inequality. -/
namespace Comb.CritKL
open Finset Real Filter
open scoped Classical Topology
set_option autoImplicit false
noncomputable section

variable {k d : ℕ}

def valid (X : Rect k) (f : Fin d → Fin k × Fin k) : Prop :=
  (∀ i, f i ∈ X.1 ×ˢ X.2) ∧ Function.Injective (fun i => (f i).1) ∧
    Function.Injective (fun i => (f i).2)

private theorem valid_cons (X : Rect k) (a : Fin k × Fin k) (f : Fin d → Fin k × Fin k) :
    valid X (Fin.cons a f : Fin (d+1) → Fin k × Fin k) ↔
      a ∈ X.1 ×ˢ X.2 ∧ valid (cut X a) f := by
  let g := (Fin.cons a f : Fin (d+1) → Fin k × Fin k)
  have he : (fun i => (g i).1) = Fin.cons a.1 (fun i => (f i).1) := by
    funext i
    cases i using Fin.cases <;> simp [g]
  have he' : (fun i => (g i).2) = Fin.cons a.2 (fun i => (f i).2) := by
    funext i
    cases i using Fin.cases <;> simp [g]
  change valid X g ↔ _
  rw [valid, he, he', Fin.cons_injective_iff, Fin.cons_injective_iff, valid, Fin.forall_fin_succ]
  simp only [g, Fin.cons_zero, Fin.cons_succ, Set.mem_range, not_exists, cut, mem_product,
    mem_erase, ne_eq]
  aesop

theorem matching_sum (q : Table k) (d : ℕ) (X : Rect k) :
    W q d (fun _ => 1) X =
      ∑ f : Fin d → Fin k × Fin k, if valid X f then ∏ i, q (f i) else 0 := by
  induction d generalizing X with
  | zero =>
    have hv (f : Fin 0 → Fin k × Fin k) : valid X f :=
      ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
    simp [hv, W]
  | succ d ih =>
    rw [W_left, op, ← (Fin.consEquiv (n := d) (fun _ => Fin k × Fin k)).sum_comp,
      Fintype.sum_prod_type]
    have h : X.1 ×ˢ X.2 = univ.filter (fun a => a ∈ X.1 ×ˢ X.2) := by ext; simp
    conv_lhs => rw [h, sum_filter]
    refine sum_congr rfl fun a _ => ?_
    rw [ih, mul_sum]
    by_cases ha : a ∈ X.1 ×ˢ X.2 <;>
      simp [Fin.consEquiv, valid_cons, Fin.prod_univ_succ, ha, mul_ite]

theorem F_eq_matching_probability (q : Table k) (d : ℕ) :
    F d q = ∑ f ∈ (univ : Finset (Fin d → Fin k × Fin k)).filter (fun f =>
      Function.Injective (fun i => (f i).1) ∧ Function.Injective (fun i => (f i).2)),
        ∏ i, q (f i) := by
  rw [F, matching_sum, sum_filter]
  simp [valid, full]

def singleRate (k d : ℕ) : ℝ := (k.descFactorial d : ℝ) / (k:ℝ)^d

theorem F_uniform (hk : 0 < k) (hd : d ≤ k) :
    F d (uniform k) = singleRate k d ^ 2 := by
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  induction d with
  | zero => simp [F, W, singleRate]
  | succ d ih =>
    have h : F (d+1) (uniform k) = area k d * F d (uniform k) := by
      rw [← W_const, F, W_right]
      exact W_eq _ (uniform_balanced hk) d (fun X hx =>
        (op_one _ X).trans (area_mass hk (by omega) hx))
    rw [h, ih (by omega), area, singleRate, singleRate, Nat.descFactorial_succ,
      Nat.cast_mul, Nat.cast_sub (by omega : d ≤ k), pow_succ]
    field_simp
    ring

def entropy (p : Table k) := -(∑ a, p a * log (p a))

theorem kl_eq_entropy {p : Table k} (hp : Balanced p) (hk : 0 < k) :
    kl p (uniform k) = 2 * log k - entropy p := by
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  have H (a : Fin k × Fin k) :
      p a * log (p a / uniform k a) = p a * log (p a) + p a * (2 * log k) := by
    by_cases h : p a = 0
    · simp [h]
    · rw [uniform, log_div h (by positivity), one_div, log_inv, log_pow]
      push_cast
      ring
  unfold kl entropy
  simp_rw [H]
  rw [sum_add_distrib, ← sum_mul, hp.mass hk]
  ring

theorem exponent_eq_entropy {p : Table k} (hp : Balanced p) (hk : 2 * d < k) :
    exponent (F d) p =
      entropy p + log (F d p) - 2 * (log k + log (singleRate k d)) := by
  have hk' : 0 < k := by omega
  rw [exponent, kl_eq_entropy hp hk', log_div (F_pos hp hk le_rfl).ne'
    (F_pos (uniform_balanced hk') hk le_rfl).ne', F_uniform hk' (by omega), log_pow]
  push_cast
  ring

theorem entropy_rate_bound {η : ℝ} (hη : 0 < η) :
    ∀ᶠ d : ℕ in atTop, ∀ p : Table (colours η d), Balanced p →
      entropy p + log (F d p) ≤
        2 * (log (colours η d) + log (singleRate (colours η d) d)) := by
  filter_upwards [matching_optimizer hη, colours_large hη] with d h hk
  intro p hp
  have he : exponent (F d) p ≤ 0 := h.1.2 ⟨p,hp,rfl⟩
  rw [exponent_eq_entropy hp (by omega : 2*d < colours η d), sub_nonpos] at he
  exact he

#print axioms F_eq_matching_probability
#print axioms F_uniform
#print axioms entropy_rate_bound

end
end Comb.CritKL
