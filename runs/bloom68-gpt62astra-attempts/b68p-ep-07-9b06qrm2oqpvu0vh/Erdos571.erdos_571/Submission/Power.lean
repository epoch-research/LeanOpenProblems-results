import Submission.TransferHost
import Submission.LowerPolynomial

/-! Pattern coordinates for tree powers and their polynomial hosts. -/
namespace Power571
open Function SimpleGraph
open scoped Sym2

abbrev BaseV (r a : ℕ) := Fin r ⊕ Fin a
abbrev PowerV (r a t : ℕ) := Fin r ⊕ (Fin t × Fin a)

/-- Edge list with no loops, repeated unordered edges or root--root edges. -/
structure Pattern (r a b : ℕ) where
  u : Fin b → BaseV r a
  v : Fin b → BaseV r a
  ne : ∀ i, u i ≠ v i
  uniqueEdge : Injective fun i => s(u i, v i)
  nonroot : ∀ i, (u i).isRight ∨ (v i).isRight

def liftV {r a t : ℕ} (j : Fin t) : BaseV r a → PowerV r a t :=
  Sum.map id (fun x => (j,x))

lemma liftV_inj {r a t : ℕ} (j : Fin t) : Injective (@liftV r a t j) :=
  Sum.map_injective.mpr ⟨injective_id, fun _ _ e => congrArg Prod.snd e⟩

def Pattern.power {r a b : ℕ} (P : Pattern r a b) (t : ℕ) : SimpleGraph (PowerV r a t) where
  Adj x y := ∃ (j : Fin t) (i : Fin b), s(x,y) = s(liftV j (P.u i), liftV j (P.v i))
  symm.symm x y := by rw [Sym2.eq_swap (a := y) (b := x)]; exact id
  loopless.irrefl x := by
    rintro ⟨j, i, h⟩
    rcases Sym2.eq_iff.mp h with h | h
    · exact P.ne i (liftV_inj j (h.1.symm.trans h.2))
    · exact P.ne i (liftV_inj j (h.2.symm.trans h.1))

lemma Pattern.power_adj {r a b t : ℕ} (P : Pattern r a b) (j : Fin t) (i : Fin b) :
    (P.power t).Adj (liftV j (P.u i)) (liftV j (P.v i)) := ⟨j,i,rfl⟩

abbrev XVar (b : ℕ) := Fin b ⊕ Fin b
abbrev CoeffIdx (a b d : ℕ) := Fin a × AlgebraicLower571.Monom (XVar b) d

/-- `a` independent bounded-degree polynomial tests on an ordered pair of labels in `K^b`. -/
noncomputable def tests {a b d : ℕ} {K : Type} [Field K] (c : CoeffIdx a b d → K)
    (x y : Fin b → K) : Prop :=
  ∀ i : Fin a, ∑ m : AlgebraicLower571.Monom (XVar b) d,
      AlgebraicLower571.monValue m (Sum.elim x y) * c (i,m) = 0

end Power571
