import CritRepairWhp
import CritScale

/-!
# From a partial strong colouring to the target palette

The partial colouring may be chosen after seeing the graph and does
not need balanced colour classes. A vanishing deleted fraction suffices.
-/
namespace Comb.Critical
open Finset Filter
open scoped Classical
noncomputable section
set_option autoImplicit false

def AlmostStrong (k K : ℕ) : Event := fun N G =>
  ∃ T : Finset (Sites N), K*T.card ≤ N ∧ ∃ f : Sites N → Fin k, StrongOn G (univ \ T) f

def FullyStrong (k : ℕ) : Event := fun N G => ∃ f : Sites N → Fin k, StrongOn G univ f

variable {d k : ℕ}

theorem repair_almost_strong (hd : 2 ≤ d)
    (h : ∀ K : ℕ, 0 < K → Whp d (AlmostStrong k K)) :
    Whp d (FullyStrong (k+(2*d+1))) := by
  obtain ⟨K,hK,he⟩ := repair_whp d hd
  refine (he.inter (h K hK)).mono ?_
  rintro N G _ ⟨hr,T,hT,f,hf⟩
  obtain ⟨g,hg,_⟩ := hr univ T hT k f hf
  exact ⟨g,hg⟩

theorem repair_palette {η : ℝ} (hd : 2 ≤ d)
    (h : ∀ K : ℕ, 0 < K → Whp d (AlmostStrong ⌈(1+η)/4 / scale d⌉₊ K)) :
    Whp d (FullyStrong (palette η d)) := by
  change Whp d (FullyStrong (⌈(1+η)/4 / scale d⌉₊ + 2*d + 1))
  rw [Nat.add_assoc]
  exact repair_almost_strong hd h

/-- Independent choices of colourings on the two shores give a single
colouring since each neighbourhood is monochromatic in the shore label. -/
def PartialShore (k K : ℕ) (L : ∀ N : ℕ, Fin N → Sites N) : Event := fun N G =>
  ∃ T : Finset (Sites N), K*T.card ≤ N ∧
    ∃ f : Sites N → Fin k, StrongOn G ((univ.image (L N)) \ T) f

theorem combine_shores {K : ℕ} {N : ℕ} {G : Graph N} (hG : Regular d G)
    (hl : PartialShore k (2*K) (fun _ => Sum.inl) N G)
    (hr : PartialShore k (2*K) (fun _ => Sum.inr) N G) :
    AlmostStrong k K N G := by
  obtain ⟨A,hA,f,hf⟩ := hl
  obtain ⟨B,hB,g,hg⟩ := hr
  refine ⟨A ∪ B, ?_, Sum.elim (fun i => f (.inl i)) (fun i => g (.inr i)), ?_⟩
  · refine (Nat.mul_le_mul_left _ (card_union_le _ _)).trans ?_
    linarith
  · rintro (i | i) (c | c) hc hc' (e | e) he he' hh
    all_goals first
      | exact (hG.left _ _ hc').elim
      | exact (hG.left _ _ he').elim
      | exact (hG.right _ _ hc').elim
      | exact (hG.right _ _ he').elim
      | skip
    · exact hg (.inl i) _ (mem_sdiff.mpr ⟨mem_image_of_mem _ (mem_univ c),
        fun h => (mem_sdiff.mp hc).2 (mem_union_right _ h)⟩) hc' _
        (mem_sdiff.mpr ⟨mem_image_of_mem _ (mem_univ e),
        fun h => (mem_sdiff.mp he).2 (mem_union_right _ h)⟩) he' hh
    · exact hf (.inr i) _ (mem_sdiff.mpr ⟨mem_image_of_mem _ (mem_univ c),
        fun h => (mem_sdiff.mp hc).2 (mem_union_left _ h)⟩) hc' _
        (mem_sdiff.mpr ⟨mem_image_of_mem _ (mem_univ e),
        fun h => (mem_sdiff.mp he).2 (mem_union_left _ h)⟩) he' hh

theorem repair_shores (hd : 2 ≤ d)
    (hl : ∀ K : ℕ, 0 < K → Whp d (PartialShore k K (fun _ => Sum.inl)))
    (hr : ∀ K : ℕ, 0 < K → Whp d (PartialShore k K (fun _ => Sum.inr))) :
    Whp d (FullyStrong (k+(2*d+1))) := by
  apply repair_almost_strong hd
  intro K hK
  exact ((hl (2*K) (by positivity)).inter (hr (2*K) (by positivity))).mono
    (fun _ _ hG h => combine_shores hG h.1 h.2)

#print axioms repair_almost_strong
#print axioms repair_palette
#print axioms repair_shores
end
end Comb.Critical
