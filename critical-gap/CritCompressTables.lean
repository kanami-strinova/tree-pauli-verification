import CritCompressCost
import Extraction
import Mathlib.Data.Fintype.Powerset

/-!
An arbitrary-degree first moment sufficient for the core-rank hypothesis.
We may set a single rank cutoff D n / K, even for cores of smaller size.
This lets us total the scores over all core sizes before applying Markov.
-/

namespace Comb.Critical
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false

variable {V : Type} [Fintype V] [DecidableEq V] {d D : ℕ}
    {N : V → Finset V} {C : Finset V} {z : C → ZMod 2}
    {W : Submodule (ZMod 2) (C → ZMod 2)}

abbrev CoreBits (V : Type) [Fintype V] := Fin (coreSamples (Fintype.card V)) → ZMod 2

/-- These tables use only the induced graph and the diagonal, without
choosing a kernel subspace or measurement setting. -/
def coreTables (N : V → Finset V) (d : ℕ) (C : Finset V) (z : C → ZMod 2) :
    Finset (C → CoreBits V) :=
  univ.filter fun a =>
    (∀ i : C, ∀ k, (∑ j ∈ (C ∩ N i).subtype (· ∈ C), a j k) = z i * a i k) ∧
    lowCollision (fun p : ports N C => p.val.1) (d * Nat.sqrt (Fintype.card V)) a

/-- Total number of such tables over large induced cores and all diagonals. -/
def coreMass (N : V → Finset V) (d : ℕ) : ℕ :=
  ∑ C : Finset V, if Fintype.card V ^ 3 ≤ C.card ^ 4 ∧
      (∀ i ∈ C, 2 ≤ (C ∩ N i).card) then
    ∑ z : C → ZMod 2, (coreTables N d C z).card
  else 0

theorem coreTables_le_mass (hlarge : Fintype.card V ^ 3 ≤ C.card ^ 4)
    (hmin : ∀ i ∈ C, 2 ≤ (C ∩ N i).card) :
    (coreTables N d C z).card ≤ coreMass N d := by
  unfold coreMass
  apply le_trans _ (single_le_sum (f := fun T : Finset V =>
    if Fintype.card V ^ 3 ≤ T.card ^ 4 ∧ (∀ i ∈ T, 2 ≤ (T ∩ N i).card)
      then ∑ u : T → ZMod 2, (coreTables N d T u).card else 0)
    (fun _ _ => Nat.zero_le _) (mem_univ C))
  simp only [true_and, hlarge, if_pos hmin]
  exact single_le_sum (f := fun u => (coreTables N d C u).card)
    (fun _ _ => Nat.zero_le _) (mem_univ z)

private theorem degree_mult {B : Type} [DecidableEq B] (c : C → B) (M : ℕ)
    (hdeg : ∀ i, (N i).card ≤ d)
    (hm : ∀ b, (univ.filter fun i => c i = b).card ≤ M) (i : ports N C) :
    (univ.filter fun j : ports N C => c j.val.1 = c i.val.1).card ≤ d * M := by
  rw [port_filter_card N C (fun j => c j = c i.val.1)]
  calc
    _ ≤ ∑ _j : C with c _j = c i.val.1, d :=
      sum_le_sum fun j _ => (card_le_card inter_subset_right).trans (hdeg j)
    _ ≤ d * M := by
      rw [sum_const_nat (m := d) (fun _ _ => rfl), mul_comm]
      exact Nat.mul_le_mul_left d (hm _)

/-- At least half of all ordered samples yield different valid tables.
The low-collision condition applies to both shores together. -/
theorem many_coreTables (hdeg : ∀ i, (N i).card ≤ d)
    (hk : ∀ i : C, ∀ x ∈ W, (∑ j ∈ (C ∩ N i).subtype (· ∈ C), x j) = z i * x i)
    (hm : ∀ φ, (univ.filter fun i : C => coord W i = φ).card ^ 2 ≤ Fintype.card V) :
    2 ^ (coreSamples (Fintype.card V) * Module.finrank (ZMod 2) W) ≤
      2 * (coreTables N d C z).card := by
  let K := coreSamples (Fintype.card V)
  let M := d * Nat.sqrt (Fintype.card V)
  letI : Fintype W := Fintype.ofInjective (fun w : W => w.val) Subtype.val_injective
  let c := fun p : ports N C => coord W p.val.1
  let tag := fun x : Fin K → W => fun p : ports N C => sampleLabel W x p.val.1
  have hd (i j : ports N C) (hij : c i ≠ c j) :
      (univ.filter fun x => tag x i = tag x j).card * Fintype.card (CoreBits V) ≤
        Fintype.card (Fin K → W) := by
    apply sample_collision_le W K i.val.1 j.val.1
    by_contra! he
    exact hij (LinearMap.ext he)
  have hhalf := collision_half c tag M
    (degree_mult (coord W) _ hdeg (fun φ => Nat.le_sqrt'.mpr (hm φ))) hd
  rw [← sample_card W]
  refine hhalf.trans (Nat.mul_le_mul_left _ (card_le_card_of_injOn
    (fun x : Fin K → W => sampleLabel W x) ?_ (sampleLabel_injective W K).injOn))
  intro x hx
  exact mem_filter.mpr ⟨mem_univ _, fun i k => hk i _ (x k).property, (mem_filter.mp hx).2⟩

/-- A rank failure costs at least 2^(D n) tables in the total score. The
strict violation of the floored budget pays for the factor two above. -/
theorem coreMass_of_failure (hdeg : ∀ i, (N i).card ≤ d)
    (hk : 0 < coreSamples (Fintype.card V))
    (h : ¬ CoreRank N (coreBudget D (Fintype.card V))) :
    2 ^ (D * Fintype.card V) ≤ coreMass N d := by
  unfold CoreRank at h
  push_neg at h
  obtain ⟨C,z,W,hlarge,hmin,he,_,hm,hhi⟩ := h
  have hlt := (Nat.div_lt_iff_lt_mul hk).mp hhi
  rw [Nat.mul_comm (Module.finrank _ _)] at hlt
  apply Nat.le_of_mul_le_mul_left _ Nat.zero_lt_two
  calc
    2 * 2 ^ (D * Fintype.card V) = 2 ^ (D * Fintype.card V + 1) := by
      rw [Nat.pow_succ, Nat.mul_comm]
    _ ≤ 2 ^ (coreSamples (Fintype.card V) * Module.finrank (ZMod 2) W) :=
      Nat.pow_le_pow_right Nat.zero_lt_two hlt
    _ ≤ 2 * (coreTables N d C z).card := many_coreTables hdeg he hm
    _ ≤ _ := Nat.mul_le_mul_left _ (coreTables_le_mass hlarge hmin)

variable {Ω : Type} [Fintype Ω]

/-- A sufficient finite first moment for any graph distribution represented
by a uniform finite sample. The moment inequality is an explicit premise. -/
theorem core_failure_tail (G : Ω → V → Finset V)
    (hdeg : ∀ a i, (G a i).card ≤ d) (hk : 0 < coreSamples (Fintype.card V))
    (hm : (∑ a, coreMass (G a) d) ≤ Fintype.card Ω * 2 ^ (D * Fintype.card V)) :
    (univ.filter fun a => ¬ CoreRank (G a) (coreBudget (D+1) (Fintype.card V))).card *
      2 ^ Fintype.card V ≤ Fintype.card Ω := by
  let U := univ.filter fun a => ¬ CoreRank (G a) (coreBudget (D+1) (Fintype.card V))
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos Nat.zero_lt_two (n := D * Fintype.card V))
  calc
    _ = ∑ _a ∈ U, 2 ^ ((D + 1) * Fintype.card V) := by
      rw [sum_const_nat (m := 2 ^ ((D + 1) * Fintype.card V)) (fun _ _ => rfl),
        Nat.mul_assoc, ← Nat.pow_add, Nat.add_mul, one_mul, Nat.add_comm (Fintype.card V)]
    _ ≤ ∑ a ∈ U, coreMass (G a) d := sum_le_sum fun a ha =>
      coreMass_of_failure (hdeg a) hk (mem_filter.mp ha).2
    _ ≤ _ := (sum_le_sum_of_subset (subset_univ U)).trans hm

#print axioms many_coreTables
#print axioms coreMass_of_failure
#print axioms core_failure_tail

end
end Comb.Critical
