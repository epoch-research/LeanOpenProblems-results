import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FinCases

/-! # Counting the fibre capacity of a square book in an ordinary C₄-free blow-up -/

namespace Erdos713.Wire
open SimpleGraph Function

variable {U V Q I J : Type*} {H : SimpleGraph U} {G : SimpleGraph V} {P : SimpleGraph Q}
variable {r n : ℕ}

/-- Replace each vertex by an independent `Fin r`, each edge by a full rectangle. -/
def blowUp (G : SimpleGraph V) (r : ℕ) : SimpleGraph (V × Fin r) := G.comap Prod.fst

/-- A closed walk of length four in a simple C₄-free graph folds on a diagonal. -/
theorem square_fold (hG : (cycleGraph 4).Free G) {a b c d : V}
    (ab : G.Adj a b) (bc : G.Adj b c) (cd : G.Adj c d) (da : G.Adj d a) :
    a = c ∨ b = d := by
  by_contra! h
  apply hG
  refine ⟨⟨⟨![a,b,c,d], ?_⟩, ?_⟩⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;>
      first | exact ab | exact bc | exact cd | exact da | exact ab.symm | exact bc.symm |
              exact cd.symm | exact da.symm | exact False.elim ((by decide : ¬_) hij)
  · intro i j hij
    fin_cases i <;> fin_cases j <;>
      first | rfl | exact (ab.ne hij).elim | exact (bc.ne hij).elim | exact (cd.ne hij).elim |
              exact (da.ne hij).elim | exact (ab.ne' hij).elim | exact (bc.ne' hij).elim |
              exact (cd.ne' hij).elim | exact (da.ne' hij).elim | exact (h.1 hij).elim |
              exact (h.1 hij.symm).elim | exact (h.2 hij).elim | exact (h.2 hij.symm).elim

/-- An injection into two fibres has at most `2*r` arguments. -/
theorem two_fibre_cap [Fintype I] (f : I ↪ V × Fin r) (a b : V)
    (h : ∀ i, (f i).1 = a ∨ (f i).1 = b) : Fintype.card I ≤ 2*r := by
  classical
  let tag (i : I) : Fin r ⊕ Fin r :=
    if (f i).1 = a then Sum.inl (f i).2 else Sum.inr (f i).2
  let read : Fin r ⊕ Fin r → V × Fin r := Sum.elim (a, ·) (b, ·)
  have unpack (i : I) : read (tag i) = f i := by
    dsimp [tag]; split_ifs with hi
    · exact Prod.ext hi.symm rfl
    · exact Prod.ext ((h i).resolve_left hi).symm rfl
  have ht : Injective tag := fun {i j} eq => f.injective <|
    (unpack i).symm.trans ((congrArg read eq).trans (unpack j))
  simpa [two_mul] using Fintype.card_le_of_injective tag ht

/-- A spinal edge `a b` and disjoint page interiors `left i, right i`. -/
inductive BookV (I : Type*)
  | a | b | left (i : I) | right (i : I)
  deriving DecidableEq, Fintype

/-- The oriented generators of a square book. -/
def bookArc : BookV I → BookV I → Prop
  | .a, .b | .a, .left _ | .right _, .b => True
  | .left i, .right j => i = j
  | _, _ => False

/-- One edge and one length-three detour per page. -/
def book (I : Type*) : SimpleGraph (BookV I) := fromRel bookArc

private def forgetPage : BookV I → Option (Option I)
  | .a => none | .b => some none | .left i | .right i => some (some i)

/-- Inject the two endpoints and one selected interior vertex per page. -/
def bookWitness (takeRight : I → Bool) : Option (Option I) ↪ BookV I where
  toFun
    | none => .a
    | some none => .b
    | some (some i) => if takeRight i then .right i else .left i
  inj' := by
    apply LeftInverse.injective (g := forgetPage)
    rintro (_ | (_ | i))
    · rfl
    · rfl
    · dsimp; split <;> rfl

/-- **Book/fibre budget**, including any injective family of extra, non-book
vertices already known to project into one of the two endpoint fibres. -/
theorem book_capacity [Fintype I] [Fintype J] (hG : (cycleGraph 4).Free G)
    (e : H.Copy (blowUp G r)) (B : (book I).Copy H) (extra : J ↪ U)
    (hout : ∀ j v, extra j ≠ B v)
    (hin : ∀ j, (e (extra j)).1 = (e (B .a)).1 ∨ (e (extra j)).1 = (e (B .b)).1) :
    Fintype.card I + 2 + Fintype.card J ≤ 2*r := by
  classical
  let p (v : BookV I) := (e (B v)).1
  have edge {x y} (h : (book I).Adj x y) : G.Adj (p x) (p y) :=
    e.toHom.map_adj (B.toHom.map_adj h)
  have fold (i : I) : p (.right i) = p .a ∨ p (.left i) = p .b := by
    apply square_fold hG (b := p (.left i)) (d := p .b) <;>
      apply edge <;> simp [book, bookArc]
  let w := bookWitness (fun i => decide (p (.right i) = p .a))
  let s : (Option (Option I) ⊕ J) ↪ U :=
    ⟨Sum.elim (fun i => B (w i)) extra, (B.injective.comp w.injective).sumElim extra.injective
      (fun i j => (hout j (w i)).symm)⟩
  have hc := two_fibre_cap (s.trans e.toEmbedding) (p .a) (p .b) (by
    rintro (i | j)
    · change p (w i) = p .a ∨ p (w i) = p .b
      rcases i with _ | (_ | i)
      · exact Or.inl rfl
      · exact Or.inr rfl
      · by_cases hi : p (.right i) = p .a
        · exact Or.inl (by simp [w, bookWitness, hi])
        · exact Or.inr (by simpa [w, bookWitness, hi] using (fold i).resolve_left hi)
    · exact hin j)
  simpa [Nat.add_assoc] using hc

end Erdos713.Wire
