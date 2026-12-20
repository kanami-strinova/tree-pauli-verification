import CritModel

/-!
# Repairing a strong colouring on a deleted subset

A colour may not occur twice in any neighbourhood. Expansion bounds
the total number of conflicting pairs in every subset of the deleted
vertices. Greedy insertion therefore requires only 2d+1 fresh colours.
-/

namespace Comb.Critical
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false

variable {V : Type} [DecidableEq V] {G : V → Finset V} {T U : Finset V} {d k : ℕ}

/-- Distinct neighbours of any common centre have different colours. -/
def StrongOn (G : V → Finset V) (U : Finset V) (f : V → Fin k) : Prop :=
  ∀ i, ∀ c ∈ U, c ∈ G i → ∀ e ∈ U, e ∈ G i → f c = f e → e = c

def conflicts (G : V → Finset V) (T : Finset V) (c : V) :=
  (G c).biUnion fun i => (T ∩ G i).erase c

private theorem incidences (hs : ∀ i j, j ∈ G i ↔ i ∈ G j) (T : Finset V)
    (f : V → ℕ) :
    (∑ c ∈ T, ∑ i ∈ G c, f i) = ∑ i ∈ T.biUnion G, (T ∩ G i).card * f i := by
  calc
    _ = ∑ c ∈ T, ∑ i ∈ T.biUnion G, if c ∈ G i then f i else 0 := by
      refine sum_congr rfl fun c hc => ?_
      simp_rw [← hs c]
      rw [sum_ite_mem, inter_eq_right.mpr]
      exact fun i hi => mem_biUnion.mpr ⟨c,hc,hi⟩
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_ite_mem, sum_const, smul_eq_mul]

theorem conflict_sum (hs : ∀ i j, j ∈ G i ↔ i ∈ G j)
    (hd : ∀ i, (G i).card = d) (hex : (d-2)*T.card ≤ (T.biUnion G).card) :
    (∑ c ∈ T, (conflicts G T c).card) ≤ T.card * (2*d) := by
  have hi : (∑ i ∈ T.biUnion G, (T ∩ G i).card) = T.card * d := by
    have hh := incidences hs T (fun _ => 1)
    simp only [sum_const, smul_eq_mul, mul_one, hd] at hh
    exact hh.symm
  have hn : ∀ i ∈ T.biUnion G, 1 ≤ (T ∩ G i).card := by
    intro i hi
    obtain ⟨c,hc,hi⟩ := mem_biUnion.mp hi
    exact card_pos.mpr ⟨c,mem_inter.mpr ⟨hc, (hs c i).mp hi⟩⟩
  have he : (∑ i ∈ T.biUnion G, ((T ∩ G i).card - 1)) ≤ 2*T.card := by
    rw [sum_tsub_distrib _ hn, hi, ← card_eq_sum_ones]
    have hl := Nat.mul_le_mul_right T.card (show d ≤ (d-2)+2 by omega)
    rw [Nat.add_mul, Nat.mul_comm d] at hl
    omega
  calc
    _ ≤ ∑ c ∈ T, ∑ i ∈ G c, ((T ∩ G i).card - 1) := by
      refine sum_le_sum fun c hc => le_trans card_biUnion_le ?_
      exact le_of_eq (sum_congr rfl fun i hi =>
        card_erase_of_mem (mem_inter.mpr ⟨hc,(hs c i).mp hi⟩))
    _ = _ := incidences hs T (fun i => (T ∩ G i).card - 1)
    _ ≤ ∑ i ∈ T.biUnion G, d * ((T ∩ G i).card - 1) := by
      exact sum_le_sum fun i _ => Nat.mul_le_mul_right _
        ((card_le_card inter_subset_right).trans_eq (hd i))
    _ ≤ d * (2*T.card) := by rw [← mul_sum]; exact Nat.mul_le_mul_left d he
    _ = _ := by ring

/-- Greedy colouring on a subset with hereditary expansion. -/
theorem repair_deleted (hs : ∀ i j, j ∈ G i ↔ i ∈ G j) (hd : ∀ i, (G i).card = d)
    (hex : ∀ S ⊆ T, (d-2)*S.card ≤ (S.biUnion G).card) :
    ∃ f : V → Fin (2*d+1), StrongOn G T f := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    by_cases he : T.Nonempty
    · have hh : (∑ c ∈ T, (conflicts G T c).card) ≤ ∑ _c ∈ T, 2*d := by
        rw [sum_const, smul_eq_mul]
        exact conflict_sum hs hd (hex _ (Subset.refl _))
      obtain ⟨v,hv,hc⟩ := exists_le_of_sum_le he hh
      obtain ⟨f,hf⟩ := ih (T.erase v) (erase_ssubset hv)
        (fun S hS => hex S (hS.trans (erase_subset _ _)))
      obtain ⟨a,ha⟩ : ∃ a : Fin (2*d+1), a ∉ (conflicts G T v).image f := by
        by_contra! h
        have hle := (card_le_card (show univ ⊆ (conflicts G T v).image f from
          fun i _ => h i)).trans card_image_le
        rw [card_univ, Fintype.card_fin] at hle
        omega
      have hn (i e : V) (hi : v ∈ G i) (he : e ∈ T) (he' : e ∈ G i)
          (hne : e ≠ v) : f e ≠ a := by
        intro heq
        exact ha (mem_image.mpr ⟨e,mem_biUnion.mpr ⟨i, (hs i v).mp hi,
          mem_erase.mpr ⟨hne, mem_inter.mpr ⟨he, he'⟩⟩⟩,heq⟩)
      refine ⟨fun i => if i = v then a else f i, ?_⟩
      intro i c hc hc' e he he' h
      dsimp only at h
      by_cases hcv : c = v
      · subst c
        by_contra hne
        rw [if_pos rfl, if_neg hne] at h
        exact hn i e hc' he he' hne h.symm
      by_cases hev : e = v
      · subst e
        rw [if_neg hcv, if_pos rfl] at h
        exact (hn i c he' hc hc' hcv h).elim
      rw [if_neg hcv, if_neg hev] at h
      exact hf i _ (mem_erase.mpr ⟨hcv,hc⟩) hc' _ (mem_erase.mpr ⟨hev,he⟩) he' h
    · exact ⟨fun _ => 0, fun _ _ hc => (he ⟨_,hc⟩).elim⟩

/-- Retain the given colours outside T, reserving the last 2d+1 for T.
No expansion of the already coloured vertices is required. -/
theorem repair_coloring (hs : ∀ i j, j ∈ G i ↔ i ∈ G j) (hd : ∀ i, (G i).card = d)
    (hex : ∀ S ⊆ T, (d-2)*S.card ≤ (S.biUnion G).card)
    (f : V → Fin k) (hf : StrongOn G (U \ T) f) :
    ∃ g : V → Fin (k + (2*d+1)), StrongOn G U g ∧
      ∀ v ∉ T, g v = finSumFinEquiv (Sum.inl (f v)) := by
  obtain ⟨r,hr⟩ := repair_deleted hs hd hex
  refine ⟨fun v => finSumFinEquiv (if v ∈ T then Sum.inr (r v) else Sum.inl (f v)),
    ?_, fun v hv => by simp only [if_neg hv]⟩
  intro i c hc hc' e he he' h
  have hh := finSumFinEquiv.injective h
  by_cases hct : c ∈ T <;> by_cases het : e ∈ T <;> simp [hct,het] at hh
  · exact hr i c hct hc' e het he' hh
  · exact hf i c (mem_sdiff.mpr ⟨hc,hct⟩) hc' e (mem_sdiff.mpr ⟨he,het⟩) he' hh

#print axioms conflict_sum
#print axioms repair_deleted
#print axioms repair_coloring

end
end Comb.Critical
