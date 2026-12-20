import CritKLSecond
import Mathlib.Data.Fintype.CardEmbedding

/-!
# Lower bounds from equal-size classes

Uniform records under permutation give a polynomial lower bound on the
number of exactly balanced assignments. Conversely all assignments with a
given histogram have identical numbers of preimages under the record map.
-/
namespace Comb.CritKL
open Finset Real Filter
open scoped Classical Topology
set_option autoImplicit false
noncomputable section

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq B]

def Flat (x : A → B) : Prop := ∀ b c, freq x b = freq x c

def flatWords (A B : Type) [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] :=
  univ.filter fun x : A → B => Flat x

theorem exists_flat (hd : Fintype.card B ∣ Fintype.card A) :
    ∃ x : A → B, Flat x := by
  obtain ⟨m,hm⟩ := hd
  let e := Fintype.equivOfCardEq
    (show Fintype.card A = Fintype.card (B × Fin m) by simpa using hm)
  let x : A → B := fun i => (e i).1
  have h (b : B) : freq x b = m := by
    rw [freq,card_filter]
    change (∑ i, if (e i).1 = b then 1 else 0) = _
    rw [Equiv.sum_comp e (fun z => if z.1 = b then 1 else 0), Fintype.sum_prod_type, sum_comm]
    simp
  exact ⟨x, fun b c => (h b).trans (h c).symm⟩

theorem flat_freq {x : A → B} (hx : Flat x) (b : B) :
    Fintype.card B * freq x b = Fintype.card A := by
  calc
    _ = ∑ _c : B, freq x b := by simp
    _ = ∑ c, freq x c := sum_congr rfl fun c _ => hx b c
    _ = _ := sum_freq x

theorem flat_same {x y : A → B} (hx : Flat x) (hy : Flat y) : freq x = freq y := by
  funext b
  exact Nat.eq_of_mul_eq_mul_left (Fintype.card_pos_iff.mpr ⟨b⟩)
    ((flat_freq hx b).trans (flat_freq hy b).symm)

theorem flat_empirical {x : A → B} (hx : Flat x) (hn : 0 < Fintype.card A) (b : B) :
    empirical x b = 1 / (Fintype.card B : ℝ) := by
  have hp : 0 < (Fintype.card B : ℝ) := by
    exact_mod_cast (Fintype.card_pos_iff.mpr ⟨b⟩)
  rw [empirical, div_eq_div_iff (by positivity) hp.ne', mul_comm, one_mul]
  exact_mod_cast flat_freq hx b

omit [Fintype B] in
theorem record_freq (x : A → B) (σ : Equiv.Perm A) :
    freq (record x σ) = freq x := by
  funext b
  rw [freq,freq,card_filter,card_filter, ← Equiv.sum_comp σ (fun a => if x a = b then (1:ℕ) else 0)]
  rfl

def wordCost (n b : ℕ) : ℝ := (4 * ((n:ℝ)+1)) ^ b

theorem flat_many (A B : Type) [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (hn : 0 < Fintype.card A) (hb : 0 < Fintype.card B) (hd : Fintype.card B ∣ Fintype.card A) :
    (Fintype.card B : ℝ)^Fintype.card A ≤
      wordCost (Fintype.card A) (Fintype.card B) * ((flatWords A B).card : ℝ) := by
  obtain ⟨x,hx⟩ := exists_flat hd
  have h := record_event_bound x hn (flatWords A B)
  have hw : (univ.filter fun σ : Equiv.Perm A => record x σ ∈ flatWords A B) = univ := by
    refine filter_true_of_mem fun σ _ => mem_filter.mpr ⟨mem_univ _, ?_⟩
    intro b c
    rw [record_freq]
    exact hx b c
  rw [hw, card_univ, Fintype.card_perm] at h
  simp_rw [flat_empirical hx hn] at h
  rw [prod_const, card_univ, sum_const, nsmul_eq_mul, mul_assoc, one_div, inv_pow,
    ← div_eq_mul_inv ((flatWords A B).card : ℝ), ← mul_div_assoc] at h
  have hf : 0 < ((Fintype.card A).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  unfold wordCost
  apply le_of_mul_le_mul_left _ hf
  rw [← mul_assoc]
  rw [← mul_div_assoc, ← mul_assoc] at h
  exact (le_div_iff₀ (by positivity)).mp h

theorem perm_class_size [DecidableEq A] {x y : A → B} (h : freq x = freq y) :
    #{σ : Equiv.Perm A | record x σ = y} = ∏ b, (freq x b).factorial := by
  have he : (univ.filter fun σ : Equiv.Perm A => record x σ = y) =
      (univ.filter fun σ : A ≃ A => ∀ i, x (σ i) = y i) := by
    ext σ
    simp only [mem_filter,record,funext_iff]
  rw [he, h]
  exact color_matching_count_eq y x ((color_matching_iff y x).mpr (congrFun h.symm))

theorem perm_class_total [DecidableEq A] (x : A → B) :
    Fintype.card (Equiv.Perm A) ≤
      Fintype.card B ^ Fintype.card A * ∏ b, (freq x b).factorial := by
  rw [← card_univ, card_eq_sum_card_fiberwise (f := record x) (t := univ)
    (fun _ _ => mem_univ _)]
  have h (y : A → B) : #{σ : Equiv.Perm A | record x σ = y} ≤
      ∏ b, (freq x b).factorial := by
    by_cases h : freq x = freq y
    · exact (perm_class_size h).le
    · have he : (univ.filter fun σ : Equiv.Perm A => record x σ = y) = ∅ := by
        refine filter_eq_empty_iff.mpr fun σ _ hh => h ?_
        rw [← hh, record_freq]
      rw [he, card_empty]
      exact Nat.zero_le _
  refine (sum_le_sum fun y _ => h y).trans_eq ?_
  rw [sum_const, smul_eq_mul, card_univ, Fintype.card_fun]

theorem perm_class_lower [DecidableEq A] (x : A → B) (S : Finset (A → B))
    (hs : ∀ y ∈ S, freq x = freq y) :
    S.card * Fintype.card (Equiv.Perm A) ≤
      Fintype.card B ^ Fintype.card A * #{σ : Equiv.Perm A | record x σ ∈ S} := by
  have he : #{σ : Equiv.Perm A | record x σ ∈ S} = S.card * ∏ b, (freq x b).factorial := by
    rw [card_eq_sum_card_fiberwise (s := univ.filter fun σ => record x σ ∈ S)
      (f := record x) (t := S) (fun _ h => (mem_filter.mp h).2)]
    refine sum_const_nat fun y hy => ?_
    rw [← perm_class_size (hs y hy)]
    congr 1
    ext σ
    simp only [mem_filter, mem_univ,true_and]
    exact and_iff_right_of_imp (fun h => h.symm ▸ hy)
  rw [he, mul_left_comm (Fintype.card B ^ _)]
  exact Nat.mul_le_mul_left _ (perm_class_total x)

end
end Comb.CritKL
