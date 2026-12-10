import Submission.Erdos571.Algebra

/-! Definitions for clean-power algebraic graphs. The vector coordinate set `Coord a c`
contains the `a` forced coordinates and the `c` free coordinates of a right vertex. -/

namespace E571Work

abbrev Coord (a c : ℕ) := Fin a ⊕ Fin c
abbrev Input (a c : ℕ) := Coord a c ⊕ Fin c
abbrev Coeff (a c n : ℕ) := Fin a × CleanPowerAudit.Box (Input a c) n

noncomputable instance boxFintype (a c n : ℕ) : Fintype (CleanPowerAudit.Box (Input a c) n) :=
  Fintype.ofFinite _

noncomputable def polynomialValue {K : Type} [Field K] {a c n : ℕ}
    (v : Coeff a c n → K) (z : Input a c → K) (l : Fin a) : K :=
  ∑ m : CleanPowerAudit.Box (Input a c) n, v (l,m) * MvPolynomial.eval z (MvPolynomial.monomial m.val (1:K))

def inputOf {K : Type} {a c : ℕ} (x y : Coord a c → K) : Input a c → K :=
  Sum.elim x (fun j ↦ y (.inr j))

abbrev HostVertex (K : Type) (a c : ℕ) := Bool × (Coord a c → K)

noncomputable def algHost {K : Type} [Field K] {a c n : ℕ} (v : Coeff a c n → K) :
    SimpleGraph (HostVertex K a c) :=
  SimpleGraph.fromRel fun x y ↦ x.1 = false ∧ y.1 = true ∧
    ∀ l : Fin a, y.2 (.inl l) = polynomialValue v (inputOf x.2 y.2) l

end E571Work
