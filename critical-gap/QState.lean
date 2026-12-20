import QBorn

/-!
# Pure states and the orthogonality of graph-basis errors

We represent a pure state by any nonzero vector of complex amplitudes.
Its measurement probabilities divide by the squared norm. This convention
allows graph-basis representatives with entries exactly +1 or -1.
-/

namespace Comb.Quantum
open Finset
open scoped ComplexConjugate
noncomputable section
set_option autoImplicit false

variable {V : Type} [Fintype V] [DecidableEq V]

abbrev State (V : Type) := (V → Bit) → ℂ

def graphState (N : V → Finset V) (M : Finset V) : State V :=
  fun t => sign (marked N M t)

def normSquared (ψ : State V) : ℝ := ∑ t, Complex.normSq (ψ t)

def orthogonal (ψ ϕ : State V) : Prop := (∑ t, ψ t * conj (ϕ t)) = 0

/-- Born rule for product Pauli measurements on an arbitrary pure state. -/
def readout (ψ : State V) (p : V → Axis) (a : V → Bit) : ℝ :=
  Complex.normSq (∑ t, ψ t * ∏ i, bra (p i) (a i) (t i)) /
    (normSquared ψ * ∏ i, weight (p i))

theorem graphState_norm (N : V → Finset V) (M : Finset V) :
    normSquared (graphState N M) = 2 ^ Fintype.card V := by
  have hsign (b : Bit) : Complex.normSq (sign b) = 1 := by
    unfold sign
    split <;> simp
  simp [normSquared, graphState, hsign, Fintype.card_fun, Bit, ZMod.card]

theorem graphState_nonzero (N : V → Finset V) (M : Finset V) : graphState N M ≠ 0 := by
  intro he
  have h := graphState_norm N M
  rw [he] at h
  have hp : (0 : ℝ) < 2 ^ Fintype.card V := pow_pos (by norm_num) _
  exact hp.ne (by simpa [normSquared] using h)

/-- Flipping one marked bit changes the sign of every summand. -/
private theorem parity_cancel (M : Finset V) (hm : M.Nonempty) :
    (∑ t : V → Bit, sign (∑ i ∈ M, t i)) = 0 := by
  obtain ⟨k, hk⟩ := hm
  let δ : V → Bit := fun i => if i = k then 1 else 0
  let f : (V → Bit) → ℂ := fun t => sign (∑ i ∈ M, t i)
  have hδ : ∑ i ∈ M, δ i = 1 := by simp [δ, hk]
  have hflip (t : V → Bit) : f (δ + t) = -f t := by
    unfold f
    simp only [Pi.add_apply, sum_add_distrib, hδ, sign_add]
    rw [show sign 1 = -1 by simp [sign], neg_one_mul]
  have h : (∑ t, f t) = -(∑ t, f t) := by
    calc
      _ = ∑ t, f (δ + t) := (Equiv.sum_comp (Equiv.addLeft δ) f).symm
      _ = _ := by simp_rw [hflip, sum_neg_distrib]
  have hz : (2 : ℂ) * (∑ t, f t) = 0 := by
    rw [two_mul]
    exact eq_neg_iff_add_eq_zero.mp h
  exact (mul_eq_zero.mp hz).resolve_left two_ne_zero

theorem graphState_orthogonal (N : V → Finset V) (M : Finset V) (hm : M.Nonempty) :
    orthogonal (graphState N M) (graphState N ∅) := by
  unfold orthogonal graphState marked
  simp only [sum_empty, add_zero, conj_sign, ← sign_add]
  have hcancel (a b : Bit) : a + b + a = b := by rw [add_right_comm, add_self_binary, zero_add]
  simp only [hcancel]
  exact parity_cancel M hm

theorem graphState_readout (N : V → Finset V) (M : Finset V) (p : V → Axis) (a : V → Bit) :
    readout (graphState N M) p a = born N p M a := by
  rw [readout, graphState_norm]
  rfl

#print axioms graphState_norm
#print axioms graphState_orthogonal
#print axioms graphState_readout

end
end Comb.Quantum
