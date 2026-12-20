import SideClass

namespace Comb

open Finset

noncomputable section

set_option autoImplicit false

private theorem card_le_of_fibers {A B : Type} [DecidableEq B]
    (s : Finset A) (t : Finset B) (f : A → B) (m : ℕ)
    (hm : ∀ a ∈ s, f a ∈ t) (hb : ∀ b ∈ t, #{a ∈ s | f a = b} ≤ m) :
    s.card ≤ t.card * m := by
  rw [card_eq_sum_card_fiberwise (f := f) (t := t) (s := s) (fun a ha => hm a ha)]
  exact (sum_le_sum hb).trans_eq (sum_const_nat (fun _ _ => rfl))

/-- Counting a given matching from the other side transposes its table. -/
theorem joint_matching_swap {L R Q : Type} [Fintype L] [Fintype R] [DecidableEq Q]
    (a : L → Q) (b : R → Q) (σ : L ≃ R) :
    joint b (fun j => a (σ.symm j)) = joint a (fun i => b (σ i)) ∘ Prod.swap := by
  funext t
  rcases t with ⟨u, v⟩
  unfold joint freq
  rw [Function.comp_apply, card_filter, card_filter, ← σ.sum_comp]
  exact sum_congr rfl fun i _ => by simp [and_comm]

variable {V U Q : Type} [Fintype V] [Fintype U] [DecidableEq V] [DecidableEq U]
    [Fintype Q] [AddCommGroup Q] [DecidableEq Q]
    (S : V → Type) (D : U → Type) [∀ i, Fintype (S i)] [∀ j, Fintype (D j)]
    [∀ i, DecidableEq (S i)] [∀ j, DecidableEq (D j)]
    (x g : V → Q) (y h : U → Q)

/-- Bijections of the port sets satisfying the prescribed sums on both sides. -/
def goodPairs : Finset (Sigma S ≃ Sigma D) :=
  univ.filter fun σ =>
    (∀ i, ∑ j, start D y (σ ⟨i, j⟩) = g i) ∧
    (∀ i, ∑ j, start S x (σ.symm ⟨i, j⟩) = h i)

/-- The part of `goodPairs` with a fixed ordered table of endpoint labels. -/
def pairClass (F : Q × Q → ℕ) : Finset (Sigma S ≃ Sigma D) :=
  (goodPairs S D x g y h).filter fun σ =>
    joint (start S x) (fun i => start D y (σ i)) = F

/-- Once both endpoint labelings are known, there are at most `F t` factorial
choices of a bijection in each cell `t` of the joint table. -/
theorem pairClass_count (F : Q × Q → ℕ) :
    (pairClass S D x g y h F).card ≤
      (sideClass S x g F).card * (sideClass D y h (F ∘ Prod.swap)).card *
        ∏ t, (F t).factorial := by
  let labels (σ : Sigma S ≃ Sigma D) :=
    ((fun i => start D y (σ i)), (fun j => start S x (σ.symm j)))
  rw [← card_product]
  apply card_le_of_fibers _ _ labels
  · intro σ hσ
    obtain ⟨hgood, hF⟩ := mem_filter.mp hσ
    obtain ⟨hs, hd⟩ := (mem_filter.mp hgood).2
    refine mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, hs, hF⟩,
      mem_filter.mpr ⟨mem_univ _, hd, ?_⟩⟩
    exact (joint_matching_swap (start S x) (start D y) σ).trans
      (congrArg (fun f => f ∘ Prod.swap) hF)
  · rintro ⟨u, v⟩ huv
    have hF : joint (start S x) u = F := (mem_filter.mp (mem_product.mp huv).1).2.2
    refine le_trans ?_ ((matching_count_le (start S x) (start D y) u v).trans_eq ?_)
    · apply card_le_card
      intro σ hσ
      have he : labels σ = (u, v) := (mem_filter.mp hσ).2
      exact mem_filter.mpr ⟨mem_univ _, fun i => congrFun (congrArg Prod.fst he) i,
        fun j => congrFun (congrArg Prod.snd he) j⟩
    · exact prod_congr rfl fun t _ => congrArg Nat.factorial (congrFun hF t)

/-- The number of possible joint tables is at most `(T + 1)^(q^2)`, since
each cell counts at most all `T` ports. -/
theorem goodPairs_count (T B : ℕ) (ht : Fintype.card (Sigma S) = T)
    (hb : ∀ F, (pairClass S D x g y h F).card ≤ B) :
    (goodPairs S D x g y h).card ≤ (T + 1) ^ (Fintype.card Q ^ 2) * B := by
  let tables := Fintype.piFinset (fun _ : Q × Q => range (T + 1))
  let record (σ : Sigma S ≃ Sigma D) := joint (start S x) (fun i => start D y (σ i))
  have hsize : tables.card = (T + 1) ^ (Fintype.card Q ^ 2) := by
    simp only [tables, Fintype.card_piFinset, card_range, prod_const, card_univ,
      Fintype.card_prod, pow_two]
  rw [← hsize]
  refine card_le_of_fibers _ tables record B ?_ (fun F _ => hb F)
  intro σ _
  refine Fintype.mem_piFinset.mpr (fun t => mem_range.mpr (Nat.lt_succ_of_le ?_))
  exact (card_le_univ _).trans_eq ht

end
end Comb
