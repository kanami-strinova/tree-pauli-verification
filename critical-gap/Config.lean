import SimpleConfig
import PairClass
import Extraction

namespace Comb
open Finset
noncomputable section
set_option autoImplicit false
variable {A : Type} [Fintype A] [DecidableEq A]

abbrev Cfg (A : Type) := {σ : Pin A ≃ Pin A // SimpleConfig σ}

def nbr (σ : Cfg A) : A ⊕ A → Fin 4 → A ⊕ A
  | .inl i, k => .inr (σ.val (i,k)).1
  | .inr j, k => .inl (σ.val.symm (j,k)).1

def cfgGraph (σ : Cfg A) (i : A ⊕ A) := univ.image (nbr σ i)

variable (C : Finset (A ⊕ A))

def cfgMask (σ : Cfg A) (i : C) := univ.filter fun k => nbr σ i k ∈ C

abbrev CL := {i : A // Sum.inl i ∈ C}
abbrev CR := {i : A // Sum.inr i ∈ C}

def leftC (i : CL C) : C := ⟨.inl i.val,i.property⟩
def rightC (i : CR C) : C := ⟨.inr i.val,i.property⟩

variable (s : C → Finset (Fin 4))

abbrev LS (i : CL C) := ↥(s (leftC C i))
abbrev RS (i : CR C) := ↥(s (rightC C i))
def lp (p : Sigma (LS C s)) : Pin A := (p.1.val,p.2.val)
def rp (p : Sigma (RS C s)) : Pin A := (p.1.val,p.2.val)
def extendsCfg (σ : Cfg A) (e : Sigma (LS C s) ≃ Sigma (RS C s)) :=
  ∀ p, σ.val (lp C s p) = rp C s (e p)

variable (z : C → ZMod 2) (a : C → Bits (A ⊕ A))

def restrictedPairs := goodPairs (LS C s) (RS C s)
  (a ∘ leftC C) (fun i k => z (leftC C i) * a (leftC C i) k)
  (a ∘ rightC C) (fun i k => z (rightC C i) * a (rightC C i) k)

def sparseLabel : Prop :=
  lowCollision (id : Sigma (LS C s) ⊕ Sigma (RS C s) → _)
    (4 * Nat.sqrt (Fintype.card (A ⊕ A)))
    (Sum.elim (start (LS C s) (a ∘ leftC C)) (start (RS C s) (a ∘ rightC C)))

end
end Comb
