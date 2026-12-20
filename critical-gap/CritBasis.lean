import Mathlib.Algebra.BigOperators.Field
import Quantum
namespace Comb.Quantum
open Finset
open scoped ComplexConjugate
noncomputable section
set_option autoImplicit false

variable {V : Type} [Fintype V] [DecidableEq V]


def marks (x : V → Bit) : Finset V := univ.filter (fun i => x i = 1)
def ket (N : V → Finset V) (x : V → Bit) := graphState N (marks x)

omit [DecidableEq V] in
theorem mark_dot (x t : V → Bit) :
    ∑ i ∈ marks x, t i = ∑ i, x i * t i := by
  rw [marks, sum_filter]
  refine sum_congr rfl fun i _ => ?_
  rcases bit_cases (x i) with h | h <;> simp [h]

private theorem dot_ortho (x y : V → Bit) :
    ∑ t : V → Bit, sign (∑ i, x i * t i) * sign (∑ i, y i * t i) =
      if x = y then (2 : ℂ) ^ Fintype.card V else 0 := by
  simp only [sign_sum, ← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i a => sign (x i * a) * sign (y i * a))]
  have he (u v : Bit) :
      (∑ a, sign (u * a) * sign (v * a)) = if u = v then 2 else 0 := by
    rw [sum_bits]
    rcases bit_cases u with rfl | rfl <;> rcases bit_cases v with rfl | rfl <;>
      norm_num [sign]
  simp_rw [he]
  split
  · subst y; simp
  · rename_i h
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    exact prod_eq_zero (mem_univ i) (if_neg hi)

variable (N : V → Finset V)

theorem ket_inner (x y : V → Bit) :
    ∑ t, ket N x t * conj (ket N y t) =
      if x = y then (2 : ℂ) ^ Fintype.card V else 0 := by
  simp only [ket, graphState, marked, mark_dot, sign_add, map_mul, conj_sign]
  have he (a b c : Bit) : sign a * sign b * (sign a * sign c) = sign b * sign c := by
    rw [mul_mul_mul_comm, ← sign_add, add_self_binary, sign_zero, one_mul]
  simp_rw [he]
  exact dot_ortho _ _

theorem ket_outer (t u : V → Bit) :
    ∑ x, conj (ket N x t) * ket N x u =
      if t = u then (2 : ℂ) ^ Fintype.card V else 0 := by
  simp only [ket, graphState, marked, mark_dot, sign_add, map_mul, conj_sign]
  simp_rw [mul_mul_mul_comm (sign (quadratic N t)) _ (sign (quadratic N u)), ← mul_sum]
  have hem (x y : V → Bit) : (∑ i, x i * y i) = ∑ i, y i * x i :=
    sum_congr rfl fun _ _ => mul_comm _ _
  simp_rw [fun x => hem x t, fun x => hem x u, dot_ortho]
  split
  · subst u; rw [← sign_add, add_self_binary, sign_zero, one_mul]
  · exact mul_zero _

def synth (c : State V) : State V := fun t => ∑ x, c x * ket N x t

def coeff (ψ : State V) : State V := fun x =>
  (∑ t, ψ t * conj (ket N x t)) / 2 ^ Fintype.card V

theorem synth_coeff (ψ : State V) : synth N (coeff N ψ) = ψ := by
  funext u
  simp only [synth, coeff, div_mul_eq_mul_div, ← sum_div]
  simp only [sum_mul, mul_assoc]
  rw [sum_comm]
  simp_rw [← mul_sum, ket_outer]
  simp [mul_ite]

private theorem parseval (A : (V → Bit) → (V → Bit) → ℂ) (w : ℝ)
    (h : ∀ t u, ∑ a, A t a * conj (A u a) = if t = u then (w : ℂ) else 0)
    (ψ : State V) :
    normSquared (fun a => ∑ t, ψ t * A t a) = normSquared ψ * w := by
  apply Complex.ofReal_injective
  simp only [normSquared, Complex.ofReal_sum, ← Complex.mul_conj, map_sum, map_mul,
    Complex.ofReal_mul]
  have he (a : V → Bit) : (∑ t, ψ t * A t a) * (∑ u, conj (ψ u) * conj (A u a)) =
      ∑ t, ∑ u, ψ t * conj (ψ u) * (A t a * conj (A u a)) := by
    rw [sum_mul]
    exact sum_congr rfl fun _ _ => by
      rw [mul_sum]
      exact sum_congr rfl fun _ _ => mul_mul_mul_comm _ _ _ _
  simp_rw [he]
  rw [sum_comm, sum_mul]
  refine sum_congr rfl fun t _ => ?_
  rw [sum_comm]
  simp_rw [← mul_sum, h]
  simp [mul_ite]

theorem synth_norm (c : State V) :
    normSquared (synth N c) = normSquared c * 2 ^ Fintype.card V := by
  apply parseval (ket N)
  intro t u
  simpa using ket_inner N t u

def amp (p : V → Axis) (ψ : State V) : State V :=
  fun a => ∑ t, ψ t * ∏ i, bra (p i) (a i) (t i)

theorem amp_norm (p : V → Axis) (ψ : State V) :
    normSquared (amp p ψ) = normSquared ψ * ∏ i, weight (p i) := by
  classical
  apply parseval (fun t a => ∏ i, bra (p i) (a i) (t i))
  intro t u
  simp only [map_prod, ← prod_mul_distrib, Complex.ofReal_prod]
  rw [← Fintype.prod_sum (fun i a => bra (p i) a (t i) * conj (bra (p i) a (u i)))]
  have he (q : Axis) (b c : Bit) :
      ∑ a, bra q a b * conj (bra q a c) = if b = c then (weight q : ℂ) else 0 := by
    rw [sum_bits]
    cases q <;> rcases bit_cases b with rfl | rfl <;> rcases bit_cases c with rfl | rfl <;>
      simp [bra, sign, weight, Complex.I_mul_I] <;> ring
  simp_rw [he]
  split
  · subst u; simp
  · rename_i h
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    exact prod_eq_zero (mem_univ i) (if_neg hi)

end
end Comb.Quantum

