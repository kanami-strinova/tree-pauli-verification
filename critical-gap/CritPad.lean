import CritKLSecond
import CritModel
namespace Comb.Critical
open Finset Filter CritKL
open scoped Classical Topology
noncomputable section
set_option autoImplicit false
variable {M N d k K L : ℕ}


def bad (x : Coloring N k) (σ : Perm N d) :=
  univ.filter fun i => ¬ Function.Injective (fun j => x (σ (i,j)).1)

def best (k : ℕ) [NeZero k] (σ : Perm N d) : ℕ :=
  univ.inf' univ_nonempty (fun x : Coloring N k => (bad x σ).card)

variable [NeZero k]

theorem best_le (x : Coloring N k) (σ : Perm N d) : best k σ ≤ (bad x σ).card :=
  inf'_le _ (mem_univ x)

theorem best_attained (k : ℕ) [NeZero k] (σ : Perm N d) :
    ∃ x : Coloring N k, (bad x σ).card = best k σ := by
  obtain ⟨x,_,hx⟩ := exists_min_image univ (fun x : Coloring N k => (bad x σ).card) univ_nonempty
  exact ⟨x, le_antisymm (le_inf' _ _ hx) (best_le _ _)⟩

theorem best_change (σ τ : Perm N d) (a b : Slot N d)
    (he : ∀ x, x ≠ a → x ≠ b → σ x = τ x) :
    best k σ ≤ best k τ + 2 := by
  obtain ⟨x,hx⟩ := best_attained k τ
  have hs : bad x σ ⊆ insert a.1 (insert b.1 (bad x τ)) := by
    intro i hi
    by_cases ha : i = a.1
    · exact mem_insert.mpr (Or.inl ha)
    by_cases hb : i = b.1
    · exact mem_insert_of_mem (mem_insert.mpr (Or.inl hb))
    have he' : (fun j => x (σ (i,j)).1) = fun j => x (τ (i,j)).1 := by
      funext j
      rw [he _ (fun h => ha (congrArg Prod.fst h)) (fun h => hb (congrArg Prod.fst h))]
    refine mem_insert_of_mem (mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _, ?_⟩))
    rw [← he']
    exact (mem_filter.mp hi).2
  exact (best_le x σ).trans ((card_le_card hs).trans ((card_insert_le _ _).trans (by
    have := card_insert_le b.1 (bad x τ)
    omega)))

theorem best_lip (σ : Perm N d) (a b : Slot N d) :
    |(best k (σ * Equiv.swap a b) : ℝ) - best k σ| ≤ 2 := by
  have he (x : Slot N d) (ha : x ≠ a) (hb : x ≠ b) : (σ * Equiv.swap a b) x = σ x := by
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne ha hb]
  rw [abs_sub_le_iff]
  constructor
  · rw [sub_le_iff_le_add']
    exact_mod_cast best_change (k := k) _ _ _ _ he
  · rw [sub_le_iff_le_add']
    exact_mod_cast best_change (k := k) σ _ a b (fun x hx hy => (he x hx hy).symm)

def embedSlot (d : ℕ) (h : M ≤ N) : Slot M d → Slot N d :=
  fun x => (Fin.castLE h x.1,x.2)

theorem embedSlot_inj (h : M ≤ N) : Function.Injective (embedSlot d h) :=
  fun _ _ he => Prod.ext (Fin.castLE_injective h (congrArg Prod.fst he)) (congrArg (@Prod.snd (Fin N) (Fin d)) he)

def pad (h : M ≤ N) (σ : Perm M d) : Perm N d :=
  σ.extendDomain (Equiv.ofInjective (embedSlot d h) (embedSlot_inj h))

theorem pad_at (h : M ≤ N) (σ : Perm M d) (x : Slot M d) :
    pad h σ (embedSlot d h x) = embedSlot d h (σ x) :=
  Equiv.Perm.extendDomain_apply_image _ (Equiv.ofInjective _ (embedSlot_inj h)) x

theorem pad_injective (h : M ≤ N) : Function.Injective (pad (d := d) h) := by
  intro σ τ he
  ext x : 1
  apply embedSlot_inj h
  rw [← pad_at, ← pad_at, he]

theorem pad_cost (h : M ≤ N) {σ : Perm M d} {x : Coloring M k} (hp : Proper x σ) :
    best k (pad h σ) ≤ N-M := by
  let y := Function.extend (Fin.castLE h) x (fun _ => 0)
  have he (i : Fin M) (j : Fin d) :
      y (pad h σ (Fin.castLE h i,j)).1 = x (σ (i,j)).1 := by
    change y (pad h σ (embedSlot d h (i,j))).1 = _
    rw [pad_at]
    exact (Fin.castLE_injective h).extend_apply _ _ _
  let U := univ.image (Fin.castLE h)
  have hs : bad y (pad h σ) ⊆ Uᶜ := by
    intro i hi
    apply mem_compl.mpr
    intro hh
    obtain ⟨i,_,rfl⟩ := mem_image.mp hh
    apply (mem_filter.mp hi).2
    intro j l he'
    exact hp i (by simpa only [he] using he')
  refine (best_le y _).trans ((card_le_card hs).trans ?_)
  rw [card_compl, Fintype.card_fin, show U.card = M by
    unfold U
    rw [card_image_of_injective _ (Fin.castLE_injective h),card_univ,
      Fintype.card_fin]]

def witnessed (k : ℕ) (d N : ℕ) := univ.filter fun σ : Perm N d =>
  ∃ x : Coloring N k, Proper x σ

def feasible (k : ℕ) [NeZero k] (d N L : ℕ) :=
  univ.filter fun σ : Perm N d => best k σ ≤ L

theorem count_pad (h : M ≤ N) (hL : N-M ≤ L) :
    (witnessed k d M).card ≤ (feasible k d N L).card := by
  refine card_le_card_of_injOn (pad h) ?_ (pad_injective h).injOn
  intro σ hσ
  obtain ⟨x,hp⟩ := (mem_filter.mp hσ).2
  exact mem_filter.mpr ⟨mem_univ _,(pad_cost h hp).trans hL⟩

theorem count_perm (h : M ≤ N) (hL : N-M ≤ L) (hn : 0 < N) (hd : 0 < d) :
    Fintype.card (Perm N d) ≤ Fintype.card (Perm M d) * (N*d) ^ (L*d) := by
  simp only [Perm, Slot, Fintype.card_perm, Fintype.card_prod, Fintype.card_fin]
  have he : M*d+(N-M)*d = N*d := by rw [← Nat.add_mul,Nat.add_sub_of_le h]
  have ht := Nat.factorial_mul_ascFactorial (M*d) ((N-M)*d)
  have ha := Nat.ascFactorial_le_pow_add (M*d) ((N-M)*d)
  rw [he] at ht ha
  rw [← ht]
  exact Nat.mul_le_mul_left _ (ha.trans (Nat.pow_le_pow_right (by positivity)
    (Nat.mul_le_mul_right _ hL)))

open Real

theorem padding_negligible (hd : 0 < d) (L : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ((N:ℝ) * d)^(L*d) ≤ exp (N*ε) := by
  have ht : Tendsto (fun N : ℕ => log N / N) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have hh : Tendsto (fun N : ℕ => log d / N) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun N : ℕ => ↑(L*d) * (log N / N + log d / N)) atTop (𝓝 0) := by
    simpa using (ht.add hh).const_mul ((L*d:ℕ):ℝ)
  filter_upwards [eventually_gt_atTop 0, hlim.eventually_lt_const hε] with N hn hh
  rw [← log_le_iff_le_exp (by positivity), log_pow, log_mul (by positivity) (by positivity)]
  rw [← add_div, ← mul_div_assoc, div_lt_iff₀ (by positivity)] at hh
  exact hh.le.trans_eq (mul_comm _ _)

def OnMultiples (d k L : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, L ∣ N →
    (Fintype.card (Perm N d) : ℝ) ≤ exp (N*ε) * (witnessed k d N).card

theorem padding_success (hd : 0 < d) (hL : 0 < L) (h : OnMultiples d k L)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, (Fintype.card (Perm N d) : ℝ) ≤
      exp (N*ε) * (feasible k d N L).card := by
  obtain ⟨B,hB⟩ := eventually_atTop.1 (h (ε/2) (half_pos hε))
  filter_upwards [eventually_gt_atTop (B+L), padding_negligible hd L (half_pos hε)]
    with N hn he
  let M := N-N%L
  have hm : M ≤ N := Nat.sub_le _ _
  have hmod := Nat.mod_lt N hL
  have hsmall : N-M ≤ L := by unfold M; omega
  have hdiv : L ∣ M := by
    unfold M
    exact ⟨N/L, by have := Nat.mod_add_div N L; omega⟩
  have hw := hB M (by omega) hdiv
  have ht : exp (M*(ε/2)) ≤ exp (N*(ε/2)) :=
    exp_le_exp.mpr (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm) (by positivity))
  have h₁ := (Nat.cast_le (α := ℝ)).mpr (count_perm hm hsmall (by omega) hd)
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_mul] at h₁
  refine h₁.trans ((mul_le_mul (hw.trans (mul_le_mul ht
    (Nat.cast_le.mpr (count_pad hm hsmall)) (by positivity) (by positivity))) he
    (by positivity) (by positivity)).trans_eq ?_)
  rw [mul_right_comm,← exp_add, show N*(ε/2)+N*(ε/2)=N*ε by ring]

#print axioms padding_success

end
end Comb.Critical

