import CritKLNear
import Matching
import RowMass
import Factor

/-! Conditioning iid records on the prescribed total cell counts costs
a polynomial factor. All zero-frequency cells remain in the sums. -/
namespace Comb.CritKL
open Finset Real Filter
open scoped Classical Topology
set_option autoImplicit false
noncomputable section

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq B]

def empirical (x : A → B) (b : B) : ℝ := (freq x b : ℝ) / Fintype.card A

omit [Fintype B] in
theorem empirical_unit (x : A → B) (b : B) : empirical x b ∈ Set.Icc (0:ℝ) 1 := by
  unfold empirical
  refine ⟨by positivity, ?_⟩
  exact div_le_one_of_le₀ (Nat.cast_le.mpr (card_le_univ _)) (by positivity)

theorem empirical_sum (x : A → B) (hn : 0 < Fintype.card A) : ∑ b, empirical x b = 1 := by
  unfold empirical
  simp only [div_eq_mul_inv, ← sum_mul]
  rw [← div_eq_mul_inv, ← Nat.cast_sum, sum_freq, div_self (by positivity)]

theorem prod_by_freq (x : A → B) (p : B → ℝ) :
    ∏ i, p (x i) = ∏ b, p b ^ freq x b := by
  rw [← prod_fiberwise univ x]
  refine prod_congr rfl fun b _ => ?_
  calc
    _ = ∏ _i ∈ univ.filter (fun i => x i = b), p b :=
      prod_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]
    _ = _ := by rw [prod_const]; rfl

theorem empirical_factor (x : A → B) (hn : 0 < Fintype.card A) :
    ((∏ b, (freq x b).factorial : ℕ) : ℝ) ≤
      (Fintype.card A).factorial * (4 * (Fintype.card A + 1 : ℝ)) ^ Fintype.card B *
        ∏ i, empirical x (x i) := by
  have h := factorial_ratio (freq x) _ (sum_freq x)
  rw [prod_by_freq x, show (∏ b, empirical x b ^ freq x b) =
      (∏ b, (freq x b : ℝ)^freq x b) / (Fintype.card A : ℝ)^Fintype.card A by
    simp only [empirical, div_pow, prod_div_distrib, prod_pow_eq_pow_sum, sum_freq]]
  rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
  exact h

def record (x : A → B) (σ : Equiv.Perm A) : A → B := fun a => x (σ a)

theorem record_count_bound [DecidableEq A] (x : A → B) (hn : 0 < Fintype.card A) (y : A → B) :
    (#{σ : Equiv.Perm A | record x σ = y} : ℝ) ≤
      (Fintype.card A).factorial * (4 * (Fintype.card A + 1 : ℝ)) ^ Fintype.card B *
        ∏ i, empirical x (y i) := by
  by_cases h : ∃ σ, record x σ = y
  · obtain ⟨σ, rfl⟩ := h
    have hc := color_matching_count_le (record x σ) x
    have hu (b : B) : freq (record x σ) b = freq x b := by
      rw [freq, freq, card_filter, card_filter, ← Equiv.sum_comp σ (fun a => if x a = b then (1:ℕ) else 0)]
      rfl
    have he : (univ.filter fun τ : Equiv.Perm A => record x τ = record x σ) =
        (univ.filter fun τ : A ≃ A => ∀ i, x (τ i) = record x σ i) := by
      ext τ
      simp only [mem_filter, record, funext_iff]
    rw [he]
    have hp := empirical_factor (record x σ) hn
    have hE : empirical (record x σ) = empirical x := funext fun b => by rw [empirical, hu, empirical]
    rw [hE] at hp
    exact (Nat.cast_le.mpr hc).trans hp
  · have h₀ : (univ.filter fun σ : Equiv.Perm A => record x σ = y) = ∅ :=
      filter_eq_empty_iff.mpr fun σ _ he => h ⟨σ,he⟩
    rw [h₀,card_empty,Nat.cast_zero]
    exact mul_nonneg (by positivity) (prod_nonneg fun _ _ => (empirical_unit _ _).1)

theorem record_event_bound [DecidableEq A] (x : A → B) (hn : 0 < Fintype.card A)
    (S : Finset (A → B)) :
    (#{σ : Equiv.Perm A | record x σ ∈ S} : ℝ) ≤
      (Fintype.card A).factorial * (4 * (Fintype.card A + 1 : ℝ)) ^ Fintype.card B *
        ∑ y ∈ S, ∏ i, empirical x (y i) := by
  rw [card_eq_sum_card_fiberwise (s := univ.filter fun σ => record x σ ∈ S) (f := record x) (t := S) (fun _ h => (mem_filter.mp h).2),
    Nat.cast_sum, mul_sum]
  refine sum_le_sum fun y _ => le_trans (Nat.cast_le.mpr ?_) (record_count_bound x hn y)
  exact card_le_card (filter_subset_filter _ (filter_subset _ _))

variable {N d k : ℕ}
abbrev Slot (N d : ℕ) := Fin N × Fin d
abbrev Perm (N d : ℕ) := Equiv.Perm (Slot N d)

def liftLabel (d : ℕ) (x : Fin N → B) : Slot N d → B := fun a => x a.1

omit [Fintype B] in
theorem freq_lift (d : ℕ) (x : Fin N → B) (b : B) :
    freq (liftLabel d x) b = freq x b * d := by
  have he : (univ.filter fun a : Slot N d => liftLabel d x a = b) =
      (univ.filter fun i => x i = b) ×ˢ (univ : Finset (Fin d)) := by
    ext a
    simp [liftLabel]
  rw [freq, he, card_product, card_univ, Fintype.card_fin]
  rfl

omit [Fintype B] in
theorem empirical_lift (hd : 0 < d) (x : Fin N → B) :
    empirical (liftLabel d x) = empirical x := by
  funext b
  rw [empirical, freq_lift, empirical, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
    Nat.cast_mul, Nat.cast_mul, mul_div_mul_right _ _ (show (d:ℝ) ≠ 0 by positivity)]

def successful (N : ℕ) (S : Finset (Fin d → B)) :=
  univ.filter fun y : Slot N d → B => ∀ i : Fin N, (fun j => y (i,j)) ∈ S

theorem successful_weight (N : ℕ) (S : Finset (Fin d → B)) (p : B → ℝ) :
    (∑ y ∈ successful N S, ∏ a, p (y a)) = (∑ f ∈ S, ∏ j, p (f j)) ^ N := by
  let e : (Fin N → Fin d → B) ≃ (Slot N d → B) :=
    ⟨fun x a => x a.1 a.2, fun y i j => y (i,j), fun _ => rfl, fun _ => rfl⟩
  have h := Fintype.prod_sum (fun _ : Fin N => fun f : Fin d → B =>
    if f ∈ S then ∏ j, p (f j) else 0)
  simp only [prod_const, card_univ, Fintype.card_fin, ← sum_filter, filter_mem_eq_inter,
    univ_inter] at h
  rw [h, successful, sum_filter, ← e.sum_comp]
  refine sum_congr rfl fun x _ => ?_
  simp only [e, Equiv.coe_fn_mk, Fintype.prod_prod_type]
  by_cases hx : ∀ i, x i ∈ S
  · simp [hx]
  · rw [if_neg hx]
    obtain ⟨i, hi⟩ := not_forall.mp hx
    exact (prod_eq_zero (mem_univ i) (if_neg hi)).symm

#print axioms record_event_bound
#print axioms successful_weight
end
end Comb.CritKL
