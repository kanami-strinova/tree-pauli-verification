import CritRepairSwitch

/-!
# Fixed-size witnesses for two nearby cycles

An induced subgraph with more edges than vertices supplies m+1 distinct
left ports in an m-vertex set whose matched right endpoints all remain
in the set. Switching directly among simple configurations controls
the cost of each witness.
-/

namespace Comb.Critical
open Finset Filter Real
open scoped Classical Topology
noncomputable section
set_option autoImplicit false

def SmallSparse (H : ℕ) : Event := fun N G =>
  ∀ T : Finset (Sites N), T.card ≤ H → (∑ i ∈ T, (T ∩ G i).card) ≤ 2*T.card

namespace Repair
variable {d N m H : ℕ}

def onLeft (T : Finset (Sites N)) : Finset (Fin N) :=
  univ.filter fun i => Sum.inl i ∈ T

def onRight (T : Finset (Sites N)) : Finset (Fin N) :=
  univ.filter fun i => Sum.inr i ∈ T

def leftPorts (d : ℕ) (T : Finset (Sites N)) : Finset (Port d N) :=
  onLeft T ×ˢ univ

private theorem left_bound (T : Finset (Sites N)) : (onLeft T).card ≤ T.card := by
  refine card_le_card_of_injOn Sum.inl ?_ Sum.inl_injective.injOn
  exact fun _ hi => (mem_filter.mp hi).2

private theorem right_bound (T : Finset (Sites N)) : (onRight T).card ≤ T.card := by
  refine card_le_card_of_injOn Sum.inr ?_ Sum.inr_injective.injOn
  exact fun _ hi => (mem_filter.mp hi).2

def inside (σ : ForestPair d N) (T : Finset (Sites N)) : Finset (Port d N) :=
  (leftPorts d T).filter fun p => (σ p).1 ∈ onRight T

theorem mem_inside (σ : ForestPair d N) (T : Finset (Sites N)) (p : Port d N) :
    p ∈ inside σ T ↔ Sum.inl p.1 ∈ T ∧ Sum.inr (σ p).1 ∈ T := by
  simp [inside, leftPorts, onLeft, onRight]

private theorem degree_slots (σ : Pair.Cfg (Fin N) d) (T : Finset (Sites N)) (v : Sites N) :
    (T ∩ Pair.cfgGraph σ v).card =
      ∑ j : Fin d, if Pair.nbr σ v j ∈ T then 1 else 0 := by
  rw [inter_comm, ← filter_mem_eq_inter, Pair.cfgGraph, filter_image,
    card_image_of_injective _ (Pair.nbr_injective σ v), card_filter]

/-- Counting internal ports at the two shores gives exactly twice
the number of left ports matched inside the set. -/
theorem degree_inside (σ : Pair.Cfg (Fin N) d) (T : Finset (Sites N)) :
    (∑ v ∈ T, (T ∩ Pair.cfgGraph σ v).card) = 2 * (inside σ.val T).card := by
  let f := fun p : Port d N => if p ∈ inside σ.val T then 1 else (0 : ℕ)
  have hh : (∑ p, f p) = (inside σ.val T).card := by
    unfold f
    rw [← sum_filter, filter_mem_eq_inter, univ_inter, ← card_eq_sum_ones]
  have hh' : (∑ p, f (σ.val.symm p)) = (inside σ.val T).card :=
    (σ.val.symm.sum_comp f).trans hh
  calc
    _ = ∑ v : Sites N, if v ∈ T then (T ∩ Pair.cfgGraph σ v).card else 0 := by
      rw [sum_ite_mem,univ_inter]
    _ = (∑ p, f p) + (∑ p, f (σ.val.symm p)) := by
      rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
      congr 1
      · refine sum_congr rfl fun i _ => ?_
        rw [degree_slots]
        by_cases hi : Sum.inl i ∈ T <;> simp [f,hi,mem_inside,Pair.nbr]
      · refine sum_congr rfl fun i _ => ?_
        rw [degree_slots]
        by_cases hi : Sum.inr i ∈ T <;> simp [f,hi,mem_inside,Pair.nbr]
    _ = _ := by rw [hh,hh',two_mul]

def overfull (d : ℕ) (T : Finset (Sites N)) : Finset (ForestPair d N) :=
  (powersetCard (T.card+1) (leftPorts d T)).biUnion fun I => lands I (onRight T)

def overfullAt (d N m : ℕ) : Finset (ForestPair d N) :=
  (powersetCard m (univ : Finset (Sites N))).biUnion (overfull d)

def overfullUpTo (d N H : ℕ) : Finset (ForestPair d N) :=
  (range (H+1)).biUnion (overfullAt d N)

theorem excess_witness (σ : Pair.Cfg (Fin N) d) (T : Finset (Sites N))
    (ht : T.card ≤ H)
    (he : 2*T.card < ∑ v ∈ T, (T ∩ Pair.cfgGraph σ v).card) :
    σ.val ∈ overfullUpTo d N H := by
  rw [degree_inside] at he
  have hh : T.card + 1 ≤ (inside σ.val T).card := by omega
  obtain ⟨I,_,hi,hi'⟩ := exists_subsuperset_card_eq (empty_subset _) (by simp) hh
  refine mem_biUnion.mpr ⟨T.card,mem_range.mpr (Nat.lt_succ_of_le ht),
    mem_biUnion.mpr ⟨T,mem_powersetCard.mpr ⟨subset_univ _,rfl⟩,
      mem_biUnion.mpr ⟨I,mem_powersetCard.mpr ⟨hi.trans (filter_subset _ _),hi'⟩,
        mem_filter.mpr ⟨mem_univ _,σ.property,?_⟩⟩⟩⟩
  exact fun i h => (mem_filter.mp (hi h)).2

private theorem bound_union {α β : Type} [DecidableEq β] (S : Finset α) (f : α → Finset β)
    (A b : ℝ) (hb : 0 ≤ b) (hA : (S.card : ℝ) ≤ A)
    (h : ∀ i ∈ S, ((f i).card : ℝ) ≤ b) :
    ((S.biUnion f).card : ℝ) ≤ A * b := by
  refine (Nat.cast_le (α := ℝ) |>.mpr card_biUnion_le).trans ?_
  rw [Nat.cast_sum]
  refine (sum_le_sum h).trans ?_
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hA hb

theorem overfull_bound (hd : 2 ≤ d) (hN : 0 < N)
    (hs : 2*(H+1+2*(d*d)) ≤ N*d) (T : Finset (Sites N)) (ht : T.card ≤ H) :
    ((overfull d T).card : ℝ) ≤ (2:ℝ)^(H*d) *
      (Fintype.card (Pair.Cfg (Fin N) d) * (2*(H : ℝ)/N)^(T.card+1)) := by
  apply bound_union _ _ _ _ (by positivity)
  · have hc : (leftPorts d T).card ≤ H*d := by
      rw [leftPorts, card_product, card_univ, Fintype.card_fin]
      exact Nat.mul_le_mul_right d ((left_bound T).trans ht)
    have hsub : powersetCard (T.card+1) (leftPorts d T) ⊆ (leftPorts d T).powerset :=
      fun _ h => mem_powerset.mpr (mem_powersetCard.mp h).1
    have hh := card_le_card hsub
    rw [card_powerset] at hh
    exact_mod_cast hh.trans (Nat.pow_le_pow_right Nat.zero_lt_two hc)
  · intro I hi
    have hc := (mem_powersetCard.mp hi).2
    have hb := lands_bound I (onRight T) (by omega) hN (by omega)
    rw [hc] at hb
    refine hb.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ _)
      (Nat.cast_nonneg _))
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr ((right_bound T).trans ht)) (by norm_num)) (Nat.cast_nonneg _)

def localCost (d H : ℕ) : ℝ :=
  (2:ℝ)^H * 2^(H*d) * (2*H+1 : ℝ)^(H+1)

private theorem localCost_nonneg (d H : ℕ) : 0 ≤ localCost d H := by
  unfold localCost
  positivity

theorem overfullAt_bound (hd : 2 ≤ d) (hN : 0 < N)
    (hs : 2*(H+1+2*(d*d)) ≤ N*d) (hm : m ≤ H) :
    ((overfullAt d N m).card : ℝ) ≤
      Fintype.card (Pair.Cfg (Fin N) d) * (localCost d H / N) := by
  let a : ℝ := Fintype.card (Pair.Cfg (Fin N) d)
  have ha : 0 ≤ a := Nat.cast_nonneg _
  calc
    _ ≤ (2*N : ℝ)^m * (2^(H*d) * (a * (2*(H : ℝ)/N)^(m+1))) := by
      apply bound_union _ _ _ _ (by positivity)
      · rw [card_powersetCard, card_univ, Fintype.card_sum, Fintype.card_fin, ← two_mul]
        exact_mod_cast Nat.choose_le_pow (2*N) m
      · intro T hT
        have he := (mem_powersetCard.mp hT).2
        have hh := overfull_bound hd hN hs T (he.le.trans hm)
        rw [he] at hh
        exact hh
    _ = a * (2^m * 2^(H*d) * (2*(H : ℝ))^(m+1) / N) := by
      rw [div_pow, pow_succ (N : ℝ), mul_pow]
      have hn : 0 < (N : ℝ) := by positivity
      field_simp
      ring
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)) ha
      unfold localCost
      exact mul_le_mul
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hm) (by positivity))
        ((pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_right zero_le_one) _).trans
          (pow_le_pow_right₀ (by simp) (Nat.succ_le_succ hm))) (by positivity) (by positivity)

theorem overfull_total (hd : 2 ≤ d) (hN : 0 < N)
    (hs : 2*(H+1+2*(d*d)) ≤ N*d) :
    ((overfullUpTo d N H).card : ℝ) ≤ Fintype.card (Pair.Cfg (Fin N) d) *
      (((H : ℝ)+1)*localCost d H / N) := by
  have hp := localCost_nonneg d H
  calc
    _ ≤ ((H : ℝ)+1) * (Fintype.card (Pair.Cfg (Fin N) d) * (localCost d H / N)) := by
      apply bound_union _ _ _ _ (by positivity)
      · rw [card_range, Nat.cast_add, Nat.cast_one]
      · exact fun _ hm => overfullAt_bound hd hN hs (Nat.le_of_lt_succ (mem_range.mp hm))
    _ = _ := by ring

/-- Any fixed size threshold has a failure probability bounded by an
explicit constant divided by N. -/
theorem small_sparse_tail (hd : 2 ≤ d) (hN : 0 < N)
    (hs : 2*(H+1+2*(d*d)) ≤ N*d) :
    (((sample d N).filter fun G => ¬ SmallSparse H N G).card : ℝ) ≤
      (sample d N).card * (((H : ℝ)+1)*localCost d H / N) := by
  let bad (G : Graph N) := ¬ SmallSparse H N G
  let E := univ.filter fun σ : Pair.Cfg (Fin N) d => bad (Pair.cfgGraph σ)
  have he : E.card ≤ (overfullUpTo d N H).card := by
    refine card_le_card_of_injOn Subtype.val ?_ Subtype.val_injective.injOn
    intro σ hσ
    have hh := (mem_filter.mp hσ).2
    unfold bad SmallSparse at hh
    push_neg at hh
    obtain ⟨T,ht,h⟩ := hh
    exact excess_witness σ T ht h
  have hb := (Nat.cast_le (α := ℝ) |>.mpr he).trans (overfull_total hd hN hs)
  unfold E at hb
  rw [Pair.cfg_sample_filter d bad, Pair.cfg_sample_card, Nat.cast_mul, Nat.cast_mul,
    mul_assoc] at hb
  exact le_of_mul_le_mul_left hb (Nat.cast_pos (α := ℝ) |>.mpr
    (Nat.pow_pos (n := size N) (Nat.factorial_pos d)))

end Repair

/-- Uniform local sparsity for every bounded vertex set, in the
simple labelled model with no connectivity conditioning. -/
theorem small_sparse_whp (d H : ℕ) (hd : 2 ≤ d) :
    Whp d (fun N G => ∀ T : Finset (Sites N), T.card ≤ H →
      (∑ i ∈ T, (T ∩ G i).card) ≤ 2*T.card) := by
  change Whp d (SmallSparse H)
  intro δ hδ
  have ht : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop d, eventually_ge_atTop (2*(H+1+2*(d*d))),
    ht.eventually_ge_atTop (((H : ℝ)+1)*Repair.localCost d H/δ)] with N hn hs h
  have hp : 0 < N := by omega
  have hsmall : ((H : ℝ)+1)*Repair.localCost d H / N ≤ δ := by
    rw [div_le_iff₀ (by positivity : 0 < (N : ℝ))]
    linarith only [(div_le_iff₀ hδ).mp h]
  refine ⟨cyclic_sample_nonempty hp hn.le,?_⟩
  have hbad := Repair.small_sparse_tail hd hp (hs.trans (Nat.le_mul_of_pos_right N (by omega)))
  have he := filter_card_add_filter_neg_card_eq_card (s := sample d N)
    (SmallSparse H N)
  have hh := congrArg (Nat.cast (R := ℝ)) he
  rw [Nat.cast_add] at hh
  have recover (a b c : ℝ) (he : a+b = c) (hb : b ≤ c*δ) : (1-δ)*c ≤ a := by
    linarith only [he,hb]
  exact recover _ _ _ hh (hbad.trans (mul_le_mul_of_nonneg_left hsmall
    (Nat.cast_nonneg (α := ℝ) (sample d N).card)))

#print axioms Repair.degree_inside
#print axioms Repair.excess_witness
#print axioms Repair.small_sparse_tail
#print axioms small_sparse_whp

end
end Comb.Critical
