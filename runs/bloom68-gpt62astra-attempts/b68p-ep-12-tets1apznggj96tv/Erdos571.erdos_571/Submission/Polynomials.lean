import Submission.Objects
/-! A bounded polynomial system used for the lower bound. -/
namespace E571

abbrev Word (I : Type) (d : ℕ) := Fin d → Option I
noncomputable def score {K I : Type} [Field K] [Fintype I] {d : ℕ}
    (c : Word I d → K) (z : I → K) : K :=
  ∑ m, c m * ∏ i, (m i).elim 1 z

abbrev Vec (e : ℕ) (K : Type) := Fin e → K
abbrev Input (e : ℕ) := Fin e ⊕ Fin e
abbrev Param (a e d : ℕ) := Fin a × Word (Input e) d

noncomputable def algGraph {a e d : ℕ} {K : Type} [Field K]
    (c : Param a e d → K) (b : Fin a → K) : SimpleGraph (Vec e K ⊕ Vec e K) :=
  SimpleGraph.fromRel fun x y => match x,y with
    | .inl s, .inr t => ∀ i : Fin a, score (fun m => c (i,m)) (Sum.elim s t) = b i
    | _, _ => False

/-- More pages than the number of root coordinates and adjustable constants. -/
def Rooted.testPages (P : Rooted) : ℕ :=
  Fintype.card P.E * Fintype.card P.R + Fintype.card P.F + 1

def Rooted.testDegree (P : Rooted) : ℕ := P.testPages * Fintype.card P.E

abbrev Rooted.Params (P : Rooted) := Param (Fintype.card P.F) (Fintype.card P.E) P.testDegree
end E571
