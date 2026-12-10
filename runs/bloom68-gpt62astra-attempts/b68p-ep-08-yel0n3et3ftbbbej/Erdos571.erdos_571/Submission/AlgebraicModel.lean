import Submission.Template
import Submission.BukhConlonCore

noncomputable section
open scoped Classical
namespace Erdos571.Model

abbrev Point (b : ℕ) (K : Type) := Fin b → K
abbrev Vars (b : ℕ) := Fin b ⊕ Fin b
abbrev Mono (b d : ℕ) := {s : Vars b →₀ ℕ // ∀ i, s i ≤ d}
instance (b d : ℕ) : Finite (Mono b d) :=
  Finite.of_injective (fun s i => (⟨s.1 i, Nat.lt_succ_of_le (s.2 i)⟩ : Fin (d+1)) : Mono b d → Vars b → Fin (d+1))
    (by intro s t h; ext i; exact congrArg Fin.val (congrFun h i))
noncomputable instance (b d : ℕ) : Fintype (Mono b d) := Fintype.ofFinite _
abbrev Coeff (a b d : ℕ) := Fin a × Mono b d
abbrev Ncoeff (a b d : ℕ) := Fintype.card (Coeff a b d)
def expand {a b d : ℕ} {K : Type} (c : Fin (Ncoeff a b d) → K) : Coeff a b d → K :=
  c ∘ Fintype.equivFin _

def row {b d : ℕ} {K : Type} [Field K] (x y : Point b K) (m : Mono b d) : K :=
  MvPolynomial.eval (Sum.elim x y) (MvPolynomial.monomial m.val (1 : K))

def zeroAt {a b d : ℕ} {K : Type} [Field K] (c : Fin (Ncoeff a b d) → K) (x y : Point b K) : Prop :=
  ∀ i : Fin a, ∑ m : Mono b d, row x y m * expand c (i,m) = 0

def graph {a b d : ℕ} {K : Type} [Field K] (c : Fin (Ncoeff a b d) → K) : SimpleGraph (Point b K ⊕ Point b K) where
  Adj
    | .inl x, .inr y | .inr y, .inl x => zeroAt c x y
    | _, _ => False
  symm := ⟨by rintro (x | x) (y | y) h <;> exact h⟩
  loopless := ⟨by rintro (x | x) <;> exact id⟩

end Erdos571.Model
