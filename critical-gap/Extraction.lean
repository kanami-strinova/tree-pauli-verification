import Uniform
import Collision
import Ports
import Sampling
import Mathlib.Data.Nat.Sqrt

/-!
From an exceptional binary kernel to many distinct low-collision label tables.
All thresholds here are exact integers. No logarithmic entropy inequality or
random graph asymptotic is assumed for the extraction.
-/
namespace Comb
open Finset
open scoped Classical
set_option autoImplicit false
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {N : V → Finset V}
    {C : Finset V} {z : C → ZMod 2} {W : Submodule (ZMod 2) (C → ZMod 2)}

def lowCollision {I P Q : Type} [Fintype P] [Fintype Q] [DecidableEq Q]
    (origin : P → I) (M : ℕ) (a : I → Q) : Prop :=
  let q := Fintype.card Q
  let L := Fintype.card P
  q * collision (fun b : I → Q => fun p => b (origin p)) a ≤ L*L + 2*q*M*L

abbrev Bits (V : Type) [Fintype V] := Fin (samples (Fintype.card V)) → ZMod 2

/-- Count a set of complete vertex label tables. Its definition does not mention W. -/
def tables (N : V → Finset V) (C : Finset V) (z : C → ZMod 2) : Finset (C → Bits V) :=
  univ.filter fun a =>
    (∀ i : C, ∀ k, (∑ j ∈ (C ∩ N i).subtype (· ∈ C), a j k) = z i * a i k) ∧
    lowCollision (fun p : ports N C => p.val.1) (4 * Nat.sqrt (Fintype.card V)) a

theorem sampleLabel_injective {I : Type} (W : Submodule (ZMod 2) (I → ZMod 2)) (K : ℕ) :
    Function.Injective (fun x : Fin K → W => sampleLabel W x) := by
  intro x y he
  funext k
  apply Subtype.ext
  funext i
  exact congrFun (congrFun he i) k

/-- A large-rank witness forces exponentially many different tables even for
one fixed choice of C and z. -/
theorem Witness.many_tables (g : FourRegular N) (h : Witness N C z W) :
    2 ^ (12 * C.card) ≤ 2 * (tables N C z).card := by
  let K := samples (Fintype.card V)
  let M := 4 * Nat.sqrt (Fintype.card V)
  letI : Fintype W := Fintype.ofInjective (fun w : W => w.val) Subtype.val_injective
  let c := fun p : ports N C => coord W p.val.1
  let tag := fun x : Fin K → W => fun p : ports N C => sampleLabel W x p.val.1
  have hd (i j : ports N C) (hij : c i ≠ c j) :
      (univ.filter fun x => tag x i = tag x j).card * Fintype.card (Bits V) ≤
        Fintype.card (Fin K → W) := by
    apply sample_collision_le W K i.val.1 j.val.1
    by_contra! he
    exact hij (LinearMap.ext he)
  have hhalf := collision_half c tag M
    (port_mult N C (coord W) _ g.deg (fun φ => Nat.le_sqrt'.mpr (h.mult φ))) hd
  calc
    2 ^ (12 * C.card) ≤ 2 ^ (K * Module.finrank (ZMod 2) W) :=
      Nat.pow_le_pow_right (by decide) h.high
    _ = Fintype.card (Fin K → W) := (sample_card W K).symm
    _ ≤ _ := hhalf.trans (Nat.mul_le_mul_left _ (card_le_card_of_injOn
        (fun x : Fin K → W => sampleLabel W x) ?_ (sampleLabel_injective W K).injOn))
  intro x hx
  refine mem_filter.mpr ⟨mem_univ _, fun i k => h.kernel i _ (x k).property, ?_⟩
  exact (mem_filter.mp hx).2

/-- A deterministic, fully quantitative consequence of too few settings. -/
theorem small_protocol_tables {R : Type} [Fintype R] {𝕜 : Type*}
    [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    {P : R → V → Axis} {w : R → 𝕜} (g : FourRegular N) (h : Optimal N P w)
    (hlt : 2 * Fintype.card R + 14 < iterated (Fintype.card V)) :
    ∃ (C : Finset V) (z : C → ZMod 2), Fintype.card V ^ 3 ≤ C.card ^ 4 ∧
      (∀ i ∈ C, 2 ≤ (C ∩ N i).card) ∧ 2 ^ (12 * C.card) ≤ 2 * (tables N C z).card := by
  obtain ⟨C, z, W, hw⟩ := small_protocol_witness g h hlt
  exact ⟨C, z, hw.large, hw.minDeg, hw.many_tables g⟩

#print axioms Witness.many_tables
#print axioms small_protocol_tables
end
end Comb
