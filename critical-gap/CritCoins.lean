import CritDraw

namespace Comb.Critical
open Finset Filter Quantum
open scoped Classical Topology
noncomputable section
set_option autoImplicit false


abbrev Mask (t : ℕ) := Fin t → Bool
variable {t k r : ℕ} {ρ : ℝ}

def coin (ρ : ℝ) (b : Bool) := if b then ρ else 1-ρ
def prob (ρ : ℝ) (m : Mask t) : ℝ := ∏ i, coin ρ (m i)

theorem prob_pos (hρ : 0 < ρ) (hρ' : ρ < 1) (m : Mask t) : 0 < prob ρ m := by
  unfold prob
  induction (univ : Finset (Fin t)) using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [prod_insert ha]
    refine mul_pos ?_ ih
    unfold coin
    split <;> linarith

theorem prob_total (ρ : ℝ) : ∑ m : Mask t, prob ρ m = 1 := by
  unfold prob
  rw [← Fintype.prod_sum (fun _ : Fin t => coin ρ)]
  simp [Fintype.sum_bool, coin]

/-- A prescribed set of auxiliary colours all survive. -/
theorem prob_all (ρ : ℝ) (S : Finset (Fin t)) :
    ∑ m : Mask t with (∀ i ∈ S, m i = true), prob ρ m = ρ ^ S.card := by
  let f := fun i (b : Bool) => if i ∈ S ∧ b ≠ true then (0:ℝ) else coin ρ b
  have he (i : Fin t) : ∑ b, f i b = if i ∈ S then ρ else 1 := by
    by_cases hi : i ∈ S <;> simp [Fintype.sum_bool, f, coin, hi]
  calc
    _ = ∑ m : Mask t, ∏ i, f i (m i) := by
      rw [sum_filter]
      refine sum_congr rfl fun m _ => ?_
      split
      · rename_i hm
        exact prod_congr rfl fun i _ => (if_neg fun h => h.2 (hm i h.1)).symm
      · rename_i hm
        push_neg at hm
        obtain ⟨i, hi, hi'⟩ := hm
        exact (prod_eq_zero (f := fun j => f j (m j)) (mem_univ i) (if_pos ⟨hi, hi'⟩)).symm
    _ = _ := by
      rw [← Fintype.prod_sum f]
      simp_rw [he]
      rw [← prod_filter]
      simp

abbrev Ticket (k t : ℕ) := Fin k × Mask t

def lottery (ρ : ℝ) (z : Ticket k t) := prob ρ z.2 / k

theorem lottery_total (hk : 0 < k) (ρ : ℝ) :
    ∑ z : Ticket k t, lottery ρ z = 1 := by
  rw [Fintype.sum_prod_type]
  simp [lottery, ← sum_div, prob_total, hk.ne']

theorem lottery_single (c : Fin k) (i : Fin t) (ρ : ℝ) :
    ∑ z : Ticket k t with c = z.1 ∧ z.2 i = true, lottery ρ z = ρ / k := by
  have he : (∑ m : Mask t with m i = true, prob ρ m) = ρ := by
    simpa using prob_all ρ {i}
  rw [sum_filter, Fintype.sum_prod_type]
  simp only [lottery, ite_and, ← ite_sum_zero, Fintype.sum_ite_eq]
  rw [← sum_filter, ← sum_div, he]

theorem lottery_bound (hk : 0 < k) (hρ : 0 < ρ) (hρ' : ρ < 1)
    (E : Ticket k t → Prop) (he : ∀ c, ∀ m : Mask t, E (c,m) →
      ∃ S : Finset (Fin t), r ≤ S.card ∧ ∀ m' : Mask t, E (c,m') → ∀ i ∈ S, m' i = true) :
    ∑ z with E z, lottery ρ z ≤ ρ ^ r := by
  rw [sum_filter, Fintype.sum_prod_type]
  have hh (c : Fin k) : (∑ m : Mask t, if E (c,m) then prob ρ m else 0) ≤ ρ ^ r := by
    by_cases h : ∃ m : Mask t, E (c,m)
    · obtain ⟨m, hm⟩ := h
      obtain ⟨S, hs, ha⟩ := he c m hm
      rw [← sum_filter]
      refine le_trans ?_ (pow_le_pow_of_le_one hρ.le hρ'.le hs)
      rw [← prob_all ρ S]
      exact sum_le_sum_of_subset_of_nonneg (fun m hm =>
        mem_filter.mpr ⟨mem_univ _, ha m (mem_filter.mp hm).2⟩)
        (fun m _ _ => (prob_pos hρ hρ' m).le)
    · push_neg at h
      simpa [h] using (pow_pos hρ r).le
  have heq (P : Prop) [Decidable P] (x : ℝ) : (if P then x/k else 0) = (if P then x else 0)/k := by
    rw [ite_div, zero_div]
  simp only [lottery, heq, ← sum_div]
  apply (div_le_iff₀ (by positivity)).mpr
  simpa [mul_comm] using sum_le_sum (s := univ) (fun c _ => hh c)

end
end Comb.Critical

