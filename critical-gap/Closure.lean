import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Choose.Basic

/-!
# Closure and internal restrictions of a bipartite matching

A full matching is a bijection between the two sets of ports. A matching
which closes two designated subsets is determined by its restriction to
them and a freely chosen matching of the complements. The probability
statements below use cross-multiplied natural numbers.
-/

namespace Comb

open Finset
set_option autoImplicit false
noncomputable section

variable {L R : Type*} [DecidableEq L] [DecidableEq R] (I : Finset L) (J : Finset R)

private def gluePorts (e : I ≃ J) (f : {i : L // i ∉ I} ≃ {j : R // j ∉ J}) : L ≃ R :=
  (Equiv.sumCompl (· ∈ I)).symm.trans ((Equiv.sumCongr e f).trans (Equiv.sumCompl (· ∈ J)))

private theorem gluePorts_in (e : I ≃ J) (f : {i : L // i ∉ I} ≃ {j : R // j ∉ J})
    (i : I) : gluePorts I J e f i = e i := by
  simp only [gluePorts, Equiv.trans_apply, Equiv.sumCompl_apply_symm_of_pos _ _ i.property,
    Equiv.sumCongr_apply, Sum.map_inl, Equiv.sumCompl_apply_inl]

private theorem gluePorts_out (e : I ≃ J) (f : {i : L // i ∉ I} ≃ {j : R // j ∉ J})
    (i : {i : L // i ∉ I}) : gluePorts I J e f i = f i := by
  simp only [gluePorts, Equiv.trans_apply, Equiv.sumCompl_apply_symm_of_neg _ _ i.property,
    Equiv.sumCongr_apply, Sum.map_inr, Equiv.sumCompl_apply_inr]

omit [DecidableEq L] [DecidableEq R] in
private theorem maps_ports (σ : L ≃ R) (e : I ≃ J) (h : ∀ i : I, σ i = (e i : R))
    (x : L) : x ∈ I ↔ σ x ∈ J := by
  constructor
  · intro hx
    rw [show σ x = (e ⟨x, hx⟩ : R) from h ⟨x, hx⟩]
    exact Subtype.property _
  · intro hx
    let i := e.symm ⟨σ x, hx⟩
    have hi : σ i = σ x := (h i).trans (congrArg Subtype.val (e.apply_symm_apply ⟨σ x, hx⟩))
    exact σ.injective hi ▸ i.property

/-- The internal and complementary matchings parameterize all extensions. -/
def closureEquiv (good : Finset (I ≃ J)) :
    (good × ({i : L // i ∉ I} ≃ {j : R // j ∉ J})) ≃
    {σ : L ≃ R // ∃ e ∈ good, ∀ i : I, σ i = (e i : R)} := by
  let f : (good × ({i : L // i ∉ I} ≃ {j : R // j ∉ J})) →
      {σ : L ≃ R // ∃ e ∈ good, ∀ i : I, σ i = (e i : R)} :=
    fun a => ⟨gluePorts I J a.1 a.2, a.1, a.1.property, gluePorts_in I J a.1 a.2⟩
  apply Equiv.ofBijective f
  constructor
  · intro a b h
    have he : gluePorts I J a.1 a.2 = gluePorts I J b.1 b.2 := congrArg Subtype.val h
    apply Prod.ext
    · apply Subtype.ext
      apply Equiv.ext
      intro i
      apply Subtype.ext
      rw [← gluePorts_in I J a.1 a.2 i, ← gluePorts_in I J b.1 b.2 i, he]
    · apply Equiv.ext
      intro i
      apply Subtype.ext
      rw [← gluePorts_out I J a.1 a.2 i, ← gluePorts_out I J b.1 b.2 i, he]
  · rintro ⟨σ, e, he, hm⟩
    let g : {i : L // i ∉ I} ≃ {j : R // j ∉ J} :=
      σ.subtypeEquiv fun i => not_congr (maps_ports I J σ e hm i)
    refine ⟨(⟨e, he⟩, g), Subtype.ext ?_⟩
    change gluePorts I J e g = σ
    apply Equiv.ext
    intro i
    by_cases hi : i ∈ I
    · exact (gluePorts_in I J e g ⟨i, hi⟩).trans (hm ⟨i, hi⟩).symm
    · exact gluePorts_out I J e g ⟨i, hi⟩

variable [Fintype L] [Fintype R]

/-- Every admissible restriction has exactly (d-T)! completions. -/
theorem closure_count (good : Finset (I ≃ J)) (hd : Fintype.card L = Fintype.card R)
    (ht : I.card = J.card) :
    #{σ : L ≃ R | ∃ e ∈ good, ∀ i : I, σ i = (e i : R)} =
      good.card * (Fintype.card L - I.card).factorial := by
  have hc : Fintype.card {i : L // i ∉ I} = Fintype.card {j : R // j ∉ J} := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, hd]
    rw [Fintype.card_coe, Fintype.card_coe, ht]
  rw [← Fintype.card_subtype, ← Fintype.card_congr (closureEquiv I J good),
    Fintype.card_prod, Fintype.card_coe, Fintype.card_equiv (Fintype.equivOfCardEq hc),
    Fintype.card_subtype_compl]
  rw [show Fintype.card {i : L // i ∈ I} = I.card from Fintype.card_coe I]

/-- Under a uniform full matching, the probability of closure together
with an admissible restriction is 1 / choose(d,T) times |good| / T!. -/
theorem closure_good_fraction (good : Finset (I ≃ J)) (hd : Fintype.card L = Fintype.card R)
    (ht : I.card = J.card) :
    #{σ : L ≃ R | ∃ e ∈ good, ∀ i : I, σ i = (e i : R)} *
        (Fintype.card L).choose I.card * I.card.factorial =
      good.card * Fintype.card (L ≃ R) := by
  rw [closure_count I J good hd ht, Fintype.card_equiv (Fintype.equivOfCardEq hd),
    ← Nat.choose_mul_factorial_mul_factorial (card_le_univ I)]
  ac_rfl

/-- The closure probability alone is exactly 1 / choose(d,T). -/
theorem closure_fraction (hd : Fintype.card L = Fintype.card R) (ht : I.card = J.card) :
    #{σ : L ≃ R | ∀ i, i ∈ I ↔ σ i ∈ J} * (Fintype.card L).choose I.card =
      Fintype.card (L ≃ R) := by
  have hiff (σ : L ≃ R) :
      (∃ e ∈ (univ : Finset (I ≃ J)), ∀ i : I, σ i = (e i : R)) ↔
        ∀ i, i ∈ I ↔ σ i ∈ J := by
    constructor
    · rintro ⟨e, _, he⟩
      exact maps_ports I J σ e he
    · intro h
      exact ⟨σ.subtypeEquiv h, mem_univ _, fun _ => rfl⟩
  have hIJ : Fintype.card I = Fintype.card J := by simpa using ht
  have h := closure_good_fraction I J univ hd ht
  simp_rw [hiff, card_univ, Fintype.card_equiv (Fintype.equivOfCardEq hIJ), Fintype.card_coe] at h
  rw [Nat.mul_comm I.card.factorial] at h
  exact Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos _) h

/-- A binomial lower bound with a rational base, stated without division. -/
theorem choose_ratio_le {d t a b : ℕ} (ht : t ≤ d) (hr : a * t ≤ b * d) :
    a ^ t ≤ b ^ t * d.choose t := by
  induction t generalizing d with
  | zero => simp
  | succ t ih =>
    cases d with
    | zero => exact False.elim (Nat.not_succ_le_zero _ ht)
    | succ d =>
      have htd := Nat.le_of_succ_le_succ ht
      have hratio : a * t ≤ b * d := by
        rcases le_total a b with hab | hba
        · exact Nat.mul_le_mul hab htd
        · rw [Nat.mul_succ, Nat.mul_succ] at hr
          omega
      apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos t)
      calc
        _ = a ^ t * (a * (t + 1)) := by rw [Nat.pow_succ, Nat.mul_assoc]
        _ ≤ b ^ t * d.choose t * (b * (d + 1)) := Nat.mul_le_mul (ih htd hratio) hr
        _ = b ^ (t + 1) * ((d + 1) * d.choose t) := by rw [Nat.pow_succ]; ac_rfl
        _ = _ := by rw [Nat.succ_mul_choose_eq, Nat.mul_assoc]

/-- Consequently the closure probability is at most (T/d)^T. -/
theorem closure_le (hd : Fintype.card L = Fintype.card R) (ht : I.card = J.card) :
    #{σ : L ≃ R | ∀ i, i ∈ I ↔ σ i ∈ J} * Fintype.card L ^ I.card ≤
      Fintype.card (L ≃ R) * I.card ^ I.card := by
  rw [← closure_fraction I J hd ht, Nat.mul_assoc, Nat.mul_comm ((Fintype.card L).choose _)]
  exact Nat.mul_le_mul_left _ (choose_ratio_le (card_le_univ I) (Nat.mul_comm _ _).le)

#print axioms closure_count
#print axioms closure_good_fraction
#print axioms closure_fraction
#print axioms closure_le

end
end Comb
