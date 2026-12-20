import CritKLFlat

/-!
# Exactly balanced colourings and allowed tuple records

Assume that N is a multiple of both k and the number of ordered injections.
The same exact balancing lemma applies first to the colours, then to the
alphabet of ordered injections.
-/
namespace Comb.CritKL
open Finset Real Filter
open scoped Classical Topology
set_option autoImplicit false
noncomputable section

abbrev Tuple (k d : ℕ) := Fin d ↪ Fin k
variable {N k d : ℕ}

def flatten (f : Fin N → Tuple k d) : Slot N d → Fin k := fun a => f a.1 a.2

theorem flatten_injective : Function.Injective (flatten (k := k) (d := d) (N := N)) := by
  intro f g h
  funext i
  exact DFunLike.ext _ _ (fun j => congrFun h (i,j))

private theorem flat_composed {A B : Type} [Fintype A] [Fintype B] [DecidableEq B]
    {f : A → B} (hf : Flat f) (e : B ≃ B) (g : B → ℕ) :
    (∑ i, g (f i)) = ∑ i, g (e (f i)) := by
  have h (w : B → ℕ) : ∑ i, w (f i) = ∑ b, freq f b * w b := by
    rw [← sum_fiberwise univ f]
    refine sum_congr rfl fun b _ => ?_
    calc
      _ = ∑ _i ∈ univ.filter (fun i => f i = b), w b :=
        sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]
      _ = _ := by rw [sum_const,smul_eq_mul]; rfl
  rw [h g, h (fun b => g (e b)), ← e.sum_comp (fun b => freq f b * g b)]
  exact sum_congr rfl fun b _ => by rw [hf (e b) b]

theorem flat_flatten {f : Fin N → Tuple k d} (hf : Flat f) : Flat (flatten f) := by
  intro b c
  rw [freq, freq, card_filter,card_filter,Fintype.sum_prod_type,Fintype.sum_prod_type,
    sum_comm, sum_comm (s := (univ : Finset (Fin N)))]
  refine sum_congr rfl fun j _ => ?_
  let e := Equiv.embeddingCongr (Equiv.refl (Fin d)) (Equiv.swap b c)
  have h := flat_composed hf e (fun z => if z j = b then (1:ℕ) else 0)
  refine h.trans (sum_congr rfl fun i _ => ?_)
  have he : e (f i) j = b ↔ f i j = c := by
    change Equiv.swap b c (f i j) = b ↔ _
    rw [← Equiv.eq_symm_apply]
    simp
  exact if_congr he rfl rfl

theorem flat_lift {x : Coloring N k} (hx : Flat x) (d : ℕ) : Flat (liftLabel d x) := by
  intro b c
  rw [freq_lift, freq_lift, hx b c]

theorem flat_proper_many {x : Coloring N k} (hx : Flat x) (d : ℕ) :
    (flatWords (Fin N) (Tuple k d)).card * Fintype.card (Perm N d) ≤
      k ^ (N*d) * #{σ : Perm N d | Proper x σ} := by
  let S := (flatWords (Fin N) (Tuple k d)).image flatten
  have hs (y : Slot N d → Fin k) (hy : y ∈ S) : freq (liftLabel d x) = freq y := by
    obtain ⟨f,hf,rfl⟩ := mem_image.mp hy
    exact flat_same (flat_lift hx d) (flat_flatten (mem_filter.mp hf).2)
  have h := perm_class_lower (liftLabel d x) S hs
  rw [show S.card = (flatWords (Fin N) (Tuple k d)).card from
    card_image_of_injective _ flatten_injective, Fintype.card_fin, slot_card] at h
  refine h.trans (Nat.mul_le_mul_left _ (card_le_card ?_))
  intro σ hσ
  obtain ⟨f,_,he⟩ := mem_image.mp (mem_filter.mp hσ).2
  refine mem_filter.mpr ⟨mem_univ _, fun i => ?_⟩
  have hh : (fun j => x (σ (i,j)).1) = (f i : Fin d → Fin k) :=
    funext fun j => (congrFun he (i,j)).symm
  rw [hh]
  exact (f i).injective

theorem flat_even {x : Coloring N k} (hx : Flat x) (hn : 0 < N) : EvenCounts x := by
  intro b
  rw [flat_empirical hx (by simpa using hn), Fintype.card_fin, sub_self, abs_zero]
  positivity

theorem flat_first_many (hn : 0 < N) (k d : ℕ) :
    ((flatWords (Fin N) (Fin k)).card : ℝ) *
      (flatWords (Fin N) (Tuple k d)).card * Fintype.card (Perm N d) ≤
      (k:ℝ)^(N*d) * ∑ σ : Perm N d, Z k σ := by
  have hσ (σ : Perm N d) : Z k σ = ∑ x : Coloring N k,
      if EvenCounts x ∧ Proper x σ then (1:ℝ) else 0 := by
    rw [Z, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  simp_rw [hσ]
  rw [sum_comm, mul_sum, mul_assoc, ← nsmul_eq_mul, ← sum_const]
  have hs : flatWords (Fin N) (Fin k) ⊆ univ := subset_univ _
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs (fun x _ _ =>
    mul_nonneg (by positivity) (sum_nonneg fun _ _ => by split <;> norm_num)))
  refine sum_le_sum fun x hx => ?_
  have hh : Flat x := (mem_filter.mp hx).2
  simp only [flat_even hh hn,true_and,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast flat_proper_many hh d

theorem tuple_card (k d : ℕ) : Fintype.card (Tuple k d) = k.descFactorial d := by
  simp [Tuple]

theorem tuple_pos (hd : d ≤ k) : 0 < k.descFactorial d :=
  Nat.pos_of_ne_zero (mt Nat.descFactorial_eq_zero_iff_lt.mp (not_lt.mpr hd))

def firstPenalty (N k d : ℕ) : ℝ := wordCost N k * wordCost N (k.descFactorial d)

theorem words_many {B : Type} [Fintype B] [DecidableEq B] {b : ℕ}
    (hb : Fintype.card B = b) (hn : 0 < N) (hp : 0 < b) (hd : b ∣ N) :
    (b:ℝ)^N ≤ wordCost N b * (flatWords (Fin N) B).card := by
  subst b
  simpa only [Fintype.card_fin] using flat_many (Fin N) B (by simpa using hn) hp (by simpa using hd)

theorem first_moment_finite (hn : 0 < N) (hk : 0 < k) (hd : d ≤ k)
    (hN : k * k.descFactorial d ∣ N) :
    (Fintype.card (Perm N d) : ℝ) * exp (N * firstRate k d) ≤
      firstPenalty N k d * ∑ σ : Perm N d, Z k σ := by
  have hu := words_many (Fintype.card_fin _) hn hk ((dvd_mul_right _ _).trans hN)
  have hv := words_many (tuple_card k d) hn (tuple_pos hd) ((dvd_mul_left _ _).trans hN)
  have h := mul_le_mul_of_nonneg_right
    (mul_le_mul hu hv (by positivity) (by unfold wordCost; positivity))
    (Nat.cast_nonneg (α := ℝ) (Fintype.card (Perm N d)))
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  have hp : 0 < (k.descFactorial d:ℝ) := by exact_mod_cast tuple_pos hd
  have hr : 0 < singleRate k d := by unfold singleRate; positivity
  rw [exp_nat_mul, firstRate, exp_add, exp_log hk',exp_log hr, mul_pow, singleRate, div_pow,
    ← pow_mul, Nat.mul_comm d N, ← mul_div_assoc, ← mul_div_assoc, div_le_iff₀ (by positivity)]
  refine le_trans (le_of_eq ?_) (h.trans ?_)
  · ring
  · have hh := mul_le_mul_of_nonneg_left (flat_first_many hn k d)
      (show 0 ≤ firstPenalty N k d by unfold firstPenalty wordCost; positivity)
    unfold firstPenalty at hh ⊢
    linarith only [hh]

#print axioms first_moment_finite
end
end Comb.CritKL
