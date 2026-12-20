import Main
import Dual

/-!
The rank hypothesis stated in terms of ordinary subspaces of binary
vertex functions. This file supplies the deterministic link from that
hypothesis. It does not assert any probability for the hypothesis.
-/
namespace Comb
open Finset
open scoped Classical
set_option autoImplicit false

variable {V : Type} [Fintype V] [DecidableEq V] {N : V → Finset V}

/-- An exceptional induced subgraph, with a single diagonal for the entire space W. -/
structure Witness (N : V → Finset V) (C : Finset V) (z : C → ZMod 2)
    (W : Submodule (ZMod 2) (C → ZMod 2)) : Prop where
  large : Fintype.card V ^ 3 ≤ C.card ^ 4
  minDeg : ∀ i ∈ C, 2 ≤ (C ∩ N i).card
  kernel : ∀ i : C, ∀ x ∈ W, (∑ j ∈ (C ∩ N i).subtype (· ∈ C), x j) = z i * x i
  nz : ∀ i : C, coord W i ≠ 0
  mult : ∀ φ, (univ.filter fun i : C => coord W i = φ).card ^ 2 ≤ Fintype.card V
  high : 12 * C.card ≤ samples (Fintype.card V) * Module.finrank (ZMod 2) W

/-- Degree-four instance of the uniform matrix condition in the research note. -/
def UniformBound (N : V → Finset V) : Prop :=
  ∀ (C : Finset V) (z : C → ZMod 2) (W : Submodule (ZMod 2) (C → ZMod 2)),
    ¬ Witness N C z W

theorem LargeCore.witness {X : Type} [Fintype X] {C : Finset V} {A : V → X → ZMod 2}
    (h : LargeCore N C A) : ∃ z, Witness N C z (dualSpace A C) := by
  obtain ⟨z, hz⟩ := dualSpace_diagonal A C N h.eqn
  refine ⟨z, h.large, h.minDeg, hz, ?_, dualSpace_mult A C _ h.mult, ?_⟩
  · exact fun i hi => h.nz i i.property ((dualSpace_coord_zero_iff A C i).mp hi)
  · rw [dualSpace_finrank]
    exact h.high

theorem UniformBound.rank (hb : UniformBound N) : RankBound N := by
  intro X t C A h
  obtain ⟨z, hz⟩ := h.witness
  exact hb C z _ hz

variable {R : Type} [Fintype R] {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] {P : R → V → Axis} {w : R → 𝕜}

theorem four_regular_uniform (g : FourRegular N) (h : Optimal N P w) (hb : UniformBound N) :
    iterated (Fintype.card V) ≤ 2 * Fintype.card R + 14 :=
  four_regular_lower g h hb.rank

/-- A protocol violating the iterated-log bound always yields a matrix witness. -/
theorem small_protocol_witness (g : FourRegular N) (h : Optimal N P w)
    (hlt : 2 * Fintype.card R + 14 < iterated (Fintype.card V)) :
    ∃ (C : Finset V) (z : C → ZMod 2) (W : Submodule (ZMod 2) (C → ZMod 2)),
      Witness N C z W := by
  by_contra! hf
  exact not_lt_of_ge (four_regular_uniform g h hf) hlt

#print axioms four_regular_uniform
#print axioms small_protocol_witness
end Comb
