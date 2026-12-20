import CritStars
import CritCompress

/-!
Balanced patches at gap two thirds. Add a leaf inside an ambient graph,
so no condition is imposed on edges leaving the patch.
-/
namespace Comb.Critical.Inner
open Finset Quantum
open scoped Classical
noncomputable section
set_option autoImplicit false

variable {V : Type} [DecidableEq V] {G : V → Finset V} {A M : Finset V}
    {u v : V} {p : V → Axis}

/-- A third of the weight measures Z at each vertex. -/
def Balanced (a : Patch G A (2/3)) : Prop :=
  ∀ i ∈ A, ∑ r with a.P r i = .Z, a.w r = 1/3

omit [DecidableEq V] in
theorem Balanced.live {a : Patch G A (2/3)} (h : Balanced a) (hu : u ∈ A)
    {r : a.R} (hr : a.P r u ≠ .Z) : ∃ x, Compatible G (a.P r) x ∧ x u ≠ 0 := by
  by_contra! hn
  let Z := univ.filter fun s => a.P s u = .Z
  have hsub : insert r Z ⊆ passingRows G a.P {u} := by
    intro s hs
    refine mem_passingRows.mpr fun x hx => ?_
    rw [sum_singleton]
    rcases mem_insert.mp hs with rfl | hz
    · exact hn _ hx
    · exact hx.zero_of_z (mem_filter.mp hz).2
  have hh := (sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => (a.pos i).le)).trans
    (a.bound _ (singleton_nonempty _) (singleton_subset_iff.mpr hu))
  rw [sum_insert (show r ∉ Z from fun h => hr (mem_filter.mp h).2),
    show ∑ s ∈ Z, a.w s = 1/3 from h _ hu] at hh
  linarith [a.pos r]

def toggle : Axis → Axis
  | .X => .Y
  | .Y => .X
  | .Z => .Z

def branch (u v : V) (p : V → Axis) (b : Bool) (i : V) : Axis :=
  if i = v then
    if p u = .Z then .X else if b then .Y else .Z
  else if i = u ∧ b then toggle (p i) else p i

def lifted (u v : V) (b : Bool) (x : V → Bit) (i : V) : Bit :=
  if i = v ∧ b then x u else x i

private theorem off_sum {x : V → Bit} (hx : Compatible G p x)
    (ho : ∀ i, i ∉ A → p i = .Z) (hs : A ∩ G v = {u}) :
    ∑ i ∈ G v, x i = x u := by
  have ht : ∑ i ∈ A ∩ G v, x i = ∑ i ∈ G v, x i := by
    refine sum_subset inter_subset_right (fun i hi hn => hx.zero_of_z (ho i ?_))
    exact fun h => hn (mem_inter.mpr ⟨h,hi⟩)
  rw [← ht, hs, sum_singleton]

structure Leaf (G : V → Finset V) (A : Finset V) (u v : V) : Prop where
  symm : ∀ i j, j ∈ G i ↔ i ∈ G j
  loop : v ∉ G v
  fresh : v ∉ A
  parent : A ∩ G v = {u}

variable (h : Leaf G A u v)

theorem Leaf.mem (h : Leaf G A u v) : u ∈ A :=
  (mem_inter.mp (show u ∈ A ∩ G v by rw [h.parent]; simp)).1

theorem Leaf.ne (h : Leaf G A u v) : u ≠ v := fun e => h.fresh (e ▸ h.mem)

theorem Leaf.edge (h : Leaf G A u v) : v ∈ G u :=
  (h.symm _ _).mp (mem_inter.mp (show u ∈ A ∩ G v by rw [h.parent]; simp)).2

theorem Leaf.only (h : Leaf G A u v) {i : V} (hi : i ∈ A) (hne : i ≠ u) : v ∉ G i := by
  intro hm
  exact hne (mem_singleton.mp (show i ∈ ({u} : Finset V) by
    rw [← h.parent]; exact mem_inter.mpr ⟨hi,(h.symm _ _).mp hm⟩))

private theorem lift_sum (u v : V) (b : Bool) (x : V → Bit) (M : Finset V) (hm : v ∉ M) :
    ∑ i ∈ M, lifted u v b x i = ∑ i ∈ M, x i :=
  sum_congr rfl fun i hi => by
    simp [lifted, show i ≠ v from fun e => hm (e ▸ hi)]

include h in
theorem compatible_lift (ho : ∀ i, i ∉ A → p i = .Z) (b : Bool)
    {x : V → Bit} (hx : Compatible G p x) : Compatible G (branch u v p b) (lifted u v b x) := by
  intro i
  have hzero : x v = 0 := hx.zero_of_z (ho v h.fresh)
  by_cases hiv : i = v
  · subst i
    rw [lift_sum _ _ _ _ _ h.loop, off_sum hx ho h.parent]
    by_cases hz : p u = .Z
    · simp [branch, hz, hx.zero_of_z hz]
    cases b <;> simp [branch, hz, lifted, hzero]
  by_cases hiu : i = u
  · subst i
    have ht : ∑ j ∈ G u, lifted u v b x j =
        (∑ j ∈ G u, x j) + (if b then x u else 0) := by
      rw [← sum_erase_add _ _ h.edge, ← sum_erase_add _ x h.edge,
        lift_sum _ _ _ _ _ (not_mem_erase _ _)]
      cases b <;> simp [lifted, hzero]
    rw [ht]
    have hu := hx u
    cases hp : p u <;> cases b <;> simp [hp, branch, lifted, h.ne] at hu ⊢ <;>
      simp [hu, add_self_binary, toggle]
  rw [branch, if_neg hiv, if_neg (fun he => hiu he.1)]
  by_cases hi : i ∈ A
  · rw [lift_sum _ _ _ _ _ (h.only hi hiu)]
    have he : lifted u v b x i = x i := if_neg (fun hh => hiv hh.1)
    rw [he]
    exact hx i
  · rw [ho _ hi]
    exact (show lifted u v b x i = x i from if_neg (fun hh => hiv hh.1)).trans
      (hx.zero_of_z (ho _ hi))

include h in
theorem compatible_leaf (ho : ∀ i, i ∉ A → p i = .Z) (hz : p u = .Z) (b : Bool) :
    Compatible G (branch u v p b) (ind {v}) := by
  intro i
  by_cases hiv : i = v
  · subst i
    simp only [branch, if_pos rfl, if_pos hz]
    exact sum_eq_zero fun j hj => if_neg (fun (he : j ∈ ({v} : Finset V)) => h.loop ((mem_singleton.mp he) ▸ hj))
  have hi0 : ind {v} i = 0 := if_neg (fun he => hiv (mem_singleton.mp he))
  by_cases hiu : i = u
  · subst i; cases b <;> simp [branch, h.ne, hz, toggle, hi0]
  rw [branch, if_neg hiv, if_neg (fun he => hiu he.1)]
  by_cases hi : i ∈ A
  · have he : ∑ j ∈ G i, ind {v} j = 0 :=
      sum_eq_zero fun j hj => if_neg (fun (he : j ∈ ({v} : Finset V)) => h.only hi hiu ((mem_singleton.mp he) ▸ hj))
    cases hp : p i <;> simp [hi0, he]
  · rw [ho _ hi]
    exact hi0

variable (a : Patch G A (2/3))

def rows (a : Patch G A (2/3)) (u v : V) (r : a.R × Bool) :=
  branch u v (a.P r.1) r.2

omit [DecidableEq V] in
def weight (a : Patch G A (2/3)) (r : a.R × Bool) := a.w r.1 / 2

include h in
private theorem marked (ha : Balanced a) (hv : v ∈ M) (r : a.R) :
    (if Passes G (branch u v (a.P r) true) M then a.w r / 2 else 0) +
    (if Passes G (branch u v (a.P r) false) M then a.w r / 2 else 0) ≤
    if a.P r u = .Z then 0 else a.w r / 2 := by
  by_cases hz : a.P r u = .Z
  · have hn (b : Bool) : ¬ Passes G (branch u v (a.P r) b) M := by
      intro hp
      have he := hp _ (compatible_leaf h (a.off r) hz b)
      rw [sum_eq_single_of_mem v hv (fun i _ hi => by simp [ind,hi])] at he
      simp [ind] at he
    simp [hn, hz]
  have hn : Passes G (branch u v (a.P r) true) M →
      ¬ Passes G (branch u v (a.P r) false) M := by
    intro h1 h2
    obtain ⟨x,hx,hne⟩ := ha.live h.mem hz
    have ht := h1 _ (compatible_lift h (a.off r) true hx)
    have hf := h2 _ (compatible_lift h (a.off r) false hx)
    rw [← sum_erase_add _ _ hv, lift_sum _ _ _ _ _ (not_mem_erase _ _)] at ht hf
    simp [lifted, hx.zero_of_z (a.off r v h.fresh)] at hf
    simp [lifted, hf, hne] at ht
  rw [if_neg hz]
  split
  · rename_i ht
    rw [if_neg (hn ht), add_zero]
  · split <;> linarith [a.pos r]

include h in
theorem leaf_bound (ha : Balanced a) (M : Finset V) (hm : M.Nonempty)
    (hs : M ⊆ insert v A) :
    ∑ r ∈ passingRows G (rows a u v) M, weight a r ≤ 1 - 2/3 := by
  rw [passingRows, sum_filter, Fintype.sum_prod_type]
  simp only [weight, rows, Fintype.sum_bool]
  by_cases hv : v ∈ M
  · refine (sum_le_sum (s := univ) (fun r _ => marked h a ha hv r)).trans ?_
    have hz : (∑ r with ¬a.P r u = .Z, a.w r) = 2/3 := by
      have hh := sum_filter_add_sum_filter_not univ (fun r => a.P r u = .Z) a.w
      rw [ha _ h.mem, a.total] at hh
      linarith
    simp only [← ite_not (a.P _ u = .Z) (a.w _ / 2) 0, ← sum_filter, ← sum_div, hz]
    norm_num
  have hu : M ⊆ A := fun i hi => (mem_insert.mp (hs hi)).resolve_left (fun e => hv (e ▸ hi))
  refine le_trans ?_ (a.bound _ hm hu)
  rw [passingRows, sum_filter]
  refine sum_le_sum fun r _ => ?_
  have hn (b : Bool) (hh : Passes G (branch u v (a.P r) b) M) : Passes G (a.P r) M := by
    intro x hx
    rw [← lift_sum u v b x M hv]
    exact hh _ (compatible_lift h (a.off r) b hx)
  by_cases hp : Passes G (a.P r) M
  · rw [if_pos hp]
    split_ifs <;> linarith [a.pos r]
  · simp [hp, fun b => mt (hn b) hp]

def extend (h : Leaf G A u v) (ha : Balanced a) : Patch G (insert v A) (2/3) where
  R := a.R × Bool
  P := rows a u v
  w := weight a
  pos := fun _ => half_pos (a.pos _)
  total := by
    rw [Fintype.sum_prod_type]
    simp only [weight, Fintype.sum_bool, add_halves, a.total]
  off := by
    intro r i hi
    simp [rows, branch, show i ≠ v from fun e => hi (e ▸ mem_insert_self _ _),
      a.off _ _ (show i ∉ A from fun m => hi (mem_insert_of_mem m)),toggle]
  bound := leaf_bound h a ha

theorem extend_balanced (h : Leaf G A u v) (ha : Balanced a) : Balanced (extend a h ha) := by
  intro i hi
  change (∑ r with rows a u v r i = .Z, weight a r) = 1/3
  rw [sum_filter, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, rows, weight]
  rcases mem_insert.mp hi with rfl | hi
  · have hz := sum_filter_add_sum_filter_not univ (fun r => a.P r u = .Z) a.w
    rw [ha _ h.mem, a.total] at hz
    have he : (∑ r with ¬a.P r u = .Z, a.w r) / 2 = 1/3 := by linarith
    rw [← he, sum_filter, sum_div]
    refine sum_congr rfl fun r _ => ?_
    by_cases hZ : a.P r u = .Z <;> simp [branch, hZ]
  · have hiv : i ≠ v := fun e => h.fresh (e ▸ hi)
    rw [← ha _ hi, sum_filter]
    refine sum_congr rfl fun r _ => ?_
    simp only [branch, if_neg hiv]
    cases he : a.P r i <;> by_cases hiu : i = u <;> simp [toggle, hiu]

#print axioms extend
#print axioms extend_balanced

end
end Comb.Critical.Inner
