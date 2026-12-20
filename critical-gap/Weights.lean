import Mathlib.Combinatorics.SetFamily.LYM
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace Comb
open Finset
set_option autoImplicit false

variable {V R 𝕜 : Type*} [DecidableEq R]
    [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    {Z : V → Finset R} {w : R → 𝕜}

/-- Equal positive row mass forces distinct patterns to be incomparable. -/
theorem patterns_antichain (U : Finset V) (hpos : ∀ r, 0 < w r)
    (hz : ∀ i, ∑ r ∈ Z i, w r = 1/3) :
    IsAntichain (· ⊆ ·) (U.image Z : Set (Finset R)) := by
  intro a ha b hb hne hsub
  obtain ⟨i, _, rfl⟩ := mem_image.mp ha
  obtain ⟨j, _, rfl⟩ := mem_image.mp hb
  obtain ⟨r, hr, hno⟩ := Finset.not_subset.mp
    (show ¬ Z j ⊆ Z i from fun hi => hne (Subset.antisymm hsub hi))
  have hle := sum_le_sum_of_subset_of_nonneg (f := w) (insert_subset hr hsub)
    (fun r _ _ => (hpos r).le)
  rw [sum_insert hno, hz, hz] at hle
  exact not_lt_of_ge hle (lt_add_of_pos_left _ (hpos r))

variable [Fintype V]

def active (Z : V → Finset R) (r : R) : Finset V := univ.filter fun i => r ∉ Z i

@[simp] theorem mem_active {i : V} {r : R} : i ∈ active Z r ↔ r ∉ Z i := by
  simp [active]

variable [Fintype R]

/-- Double count the active sites with the actual row weights. -/
theorem dense_row (hpos : ∀ r, 0 < w r) (ht : ∑ r, w r = 1)
    (hz : ∀ i, ∑ r ∈ Z i, w r = 1/3) :
    ∃ r : R, 2 * Fintype.card V ≤ 3 * (active Z r).card := by
  have hr : (univ : Finset R).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h, sum_empty] at ht
    exact zero_ne_one ht
  have hc : ∑ r, ((active Z r).card : 𝕜) * w r =
      (Fintype.card V : 𝕜) * (1 - 1/3) := by
    calc
      _ = ∑ r, ∑ i : V, if r ∉ Z i then w r else 0 := by
        apply sum_congr rfl
        intro r _
        rw [← sum_filter, sum_const, nsmul_eq_mul]
        rfl
      _ = ∑ _i : V, (1 - 1/3 : 𝕜) := by
        rw [sum_comm]
        apply sum_congr rfl
        intro i _
        have he : univ.filter (fun r => r ∉ Z i) = univ \ Z i := by ext; simp
        rw [← sum_filter, he, sum_sdiff_eq_sub (subset_univ _), ht, hz]
      _ = _ := by rw [sum_const, nsmul_eq_mul, card_univ]
  have hle : (∑ r, 2 * (Fintype.card V : 𝕜) * w r) ≤
      ∑ r, 3 * ((active Z r).card : 𝕜) * w r := by
    simp_rw [mul_assoc (3 : 𝕜)]
    rw [← mul_sum, ← mul_sum, ht, hc]
    exact le_of_eq (by ring)
  obtain ⟨r, _, h⟩ := exists_le_of_sum_le hr hle
  refine ⟨r, ?_⟩
  exact_mod_cast le_of_mul_le_mul_right h (hpos r)

#print axioms patterns_antichain
#print axioms dense_row
end Comb
