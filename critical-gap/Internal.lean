import TwoSide
import PairClass
import MassEstimate

namespace Comb
open Finset
noncomputable section
set_option autoImplicit false

variable {V U Q : Type} [Fintype V] [Fintype U] [DecidableEq V] [DecidableEq U]
  [Fintype Q] [AddCommGroup Q] [DecidableEq Q]
  (S : V → Type) (D : U → Type)
  [∀ i, Fintype (S i)] [∀ i, Fintype (D i)]
  [∀ i, DecidableEq (S i)] [∀ i, DecidableEq (D i)]
  (x g : V → Q) (y h : U → Q) (T M : ℕ)

private theorem pair_arithmetic (q m u v z T B C : ℕ) (A : ℝ)
    (h1 : (z : ℝ) * (T : ℝ)^T ≤ (T.factorial : ℝ) * (B : ℝ) * A)
    (h2 : (q : ℝ)^m * ((u : ℝ) * v) * A ≤ (C : ℝ)) :
    q^m * (u*v*z) * T^T ≤ T.factorial * B * C := by
  have hx : (q : ℝ)^m * ((u : ℝ) * v * z) * (T : ℝ)^T ≤
      (T.factorial : ℝ) * B * C := by
    calc
      _ = (q : ℝ)^m * ((u : ℝ)*v) * ((z : ℝ) * (T : ℝ)^T) := by ring
      _ ≤ (q : ℝ)^m * ((u : ℝ)*v) * ((T.factorial : ℝ) * B * A) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (T.factorial : ℝ) * B * ((q : ℝ)^m * ((u : ℝ)*v) * A) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)
  exact_mod_cast hx

theorem pairClass_scaled (F : Q × Q → ℕ)
    (hl : Fintype.card (Sigma S) = T) (hr : Fintype.card (Sigma D) = T)
    (hs : ∀ i, 2 ≤ Fintype.card (S i)) (hd : ∀ i, 2 ≤ Fintype.card (D i))
    (hc : lowCollision (id : Sigma S ⊕ Sigma D → _) M
      (Sum.elim (start S x) (start D y))) :
    Fintype.card Q ^ (Fintype.card V + Fintype.card U) *
      (pairClass S D x g y h F).card * T^T ≤
      T.factorial * (4 * (T + 1))^(Fintype.card Q ^ 2) * (2*T + 2*Fintype.card Q*M)^T := by
  rcases (pairClass S D x g y h F).eq_empty_or_nonempty with he|⟨σ,hσ⟩
  · simp [he]
  have sumF : ∑ t, F t = T := by
    rw [← (mem_filter.mp hσ).2]
    exact (sum_freq _).trans hl
  have hf := factorial_ratio F T sumF
  rw [Fintype.card_prod, ← pow_two] at hf
  have hw := (two_side S D x g y h T F hl hr hs hd).trans
    (mass_estimate _ _ T M hl hr hc)
  apply (Nat.mul_le_mul_right (T^T)
    (Nat.mul_le_mul_left _ (pairClass_count S D x g y h F))).trans
  refine pair_arithmetic _ _ _ _ _ _ _ _ (∏ t, (F t : ℝ) ^ F t) ?_ ?_
  · simpa only [Nat.cast_pow, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] using hf
  · simpa only [Nat.cast_pow, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] using hw

/-- Explicit finite bound for the bipartite internal matching problem.
The prescribed sums on both shores may vary freely by vertex. -/
theorem internal_scaled
    (hl : Fintype.card (Sigma S) = T) (hr : Fintype.card (Sigma D) = T)
    (hs : ∀ i, 2 ≤ Fintype.card (S i)) (hd : ∀ i, 2 ≤ Fintype.card (D i))
    (hc : lowCollision (id : Sigma S ⊕ Sigma D → _) M
      (Sum.elim (start S x) (start D y))) :
    Fintype.card Q ^ (Fintype.card V + Fintype.card U) *
      (goodPairs S D x g y h).card * T^T ≤
      T.factorial * ((T+1)^(Fintype.card Q^2) *
        (4 * (T+1))^(Fintype.card Q^2) * (2*T + 2*Fintype.card Q*M)^T) := by
  let m := Fintype.card V + Fintype.card U
  let q := Fintype.card Q
  let A := q^m * T^T
  let B := T.factorial * (4 * (T+1))^(q^2) * (2*T + 2*q*M)^T
  have ha : 0 < A := Nat.mul_pos (Nat.pow_pos Fintype.card_pos)
    (by cases T with | zero => decide | succ n => exact Nat.pow_pos (Nat.succ_pos n))
  have hh (F : Q × Q → ℕ) : (pairClass S D x g y h F).card ≤ B / A := by
    apply (Nat.le_div_iff_mul_le ha).mpr
    rw [show A = q^m * T^T from rfl, ← Nat.mul_assoc, Nat.mul_comm _ (q^m)]
    exact pairClass_scaled S D x g y h T M F hl hr hs hd hc
  have hb := goodPairs_count S D x g y h T (B/A) hl hh
  change q^m * _ * _ ≤ T.factorial * ((T+1)^(q^2) * (4 * (T+1))^(q^2) * (2*T + 2*q*M)^T)
  calc
    _ = (goodPairs S D x g y h).card * A := by unfold A; ring
    _ ≤ ((T+1)^(q^2) * (B/A)) * A := Nat.mul_le_mul_right _ hb
    _ ≤ (T+1)^(q^2) * B := by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
    _ = _ := by unfold B; ring

#print axioms internal_scaled
end
end Comb
