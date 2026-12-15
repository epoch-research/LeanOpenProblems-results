import Submission.LowerCertificateGeneric

/-!
# Explicit multi-copy systems

The variables consist of shared root coordinates, all role coordinates for
each copy, and auxiliary linear-functional coefficients.  The latter turn
both kinds of vector disequality into polynomial equations.  Different
copies may have different colorings, and same-side coincidences between
vertices of *different* copies are allowed.
-/

open Set Finset MvPolynomial
open scoped BigOperators
open E571LowerTrdeg

namespace E571LowerCertificate

/-- All coefficients of the bounded-degree generic edge polynomials. -/
abbrev CoeffIndex {W : Type*} [DecidableEq W] (U : Finset W) (b d : ℕ) :=
  ↥U × Monomial (Fin b ⊕ Fin b) d

/-- A coloring of the shared roots together with a coloring of each copy.
The first coloring is defined on all roles for notational convenience. -/
abbrev FamilyColor (W : Type*) (P : ℕ) := (W → Bool) × (Fin P → W → Bool)

/-- An assignment is admissible if every copy coloring is proper and all
copies agree with the given shared-root colors. -/
def FamilyColor.Admissible {W : Type*} [DecidableEq W] (G : SimpleGraph W)
    (U : Finset W) {P : ℕ} (colors : FamilyColor W P) : Prop :=
  (∀ i a b, G.Adj a b → colors.2 i a ≠ colors.2 i b) ∧
  (∀ i w, w ∉ U → colors.2 i w = colors.1 w)

/-- Distinct-copy constraints are needed only for pairs with the same entire
role coloring; copies with different colorings are already distinct. -/
abbrev SameColorCopyPair {W : Type*} {P : ℕ} (colors : FamilyColor W P) :=
  {ij : Fin P × Fin P // ij.1 ≠ ij.2 ∧ colors.2 ij.1 = colors.2 ij.2}

/-- Index of an internal, same-side noncollision condition. -/
abbrev InternalPair {W : Type*} {P : ℕ} (colors : FamilyColor W P) :=
  Σ i : Fin P, SameSidePair (colors.2 i)

/-- Scalar witness variables: common root parameters, role coordinates for
each copy, and auxiliary coefficients for every vector noncollision. -/
abbrev WitnessVar (W : Type*) (b P : ℕ) (colors : FamilyColor W P) :=
  (RoleCoordinate W b ⊕ (Fin P × RoleCoordinate W b)) ⊕
    ((InternalPair colors × Fin b) ⊕ (SameColorCopyPair colors × RoleCoordinate W b))

/-- Indices of all the witness equations. -/
abbrev WitnessEq {W : Type*} [DecidableEq W] (G : SimpleGraph W) (U : Finset W)
    (b P : ℕ) (colors : FamilyColor W P) :=
  (Fin P × (RootConstraint W U b ⊕ EdgeConstraint G U)) ⊕
    (InternalPair colors ⊕ SameColorCopyPair colors)

/-- Root and copy coordinate variables, respectively. -/
def rootVar {W : Type*} {b P : ℕ} {colors : FamilyColor W P}
    (wk : RoleCoordinate W b) : WitnessVar W b P colors := .inl (.inl wk)

def copyVar {W : Type*} {b P : ℕ} {colors : FamilyColor W P}
    (i : Fin P) (wk : RoleCoordinate W b) : WitnessVar W b P colors := .inl (.inr (i, wk))

def internalAuxVar {W : Type*} {b P : ℕ} {colors : FamilyColor W P}
    (q : InternalPair colors) (k : Fin b) : WitnessVar W b P colors := .inr (.inl (q, k))

def distinctAuxVar {W : Type*} {b P : ℕ} {colors : FamilyColor W P}
    (q : SameColorCopyPair colors) (wk : RoleCoordinate W b) : WitnessVar W b P colors :=
  .inr (.inr (q, wk))

/-- Rename the two blocks in the existing one-copy system into the shared
root block and the chosen copy block. -/
def copyVarRename {W : Type*} {b P : ℕ} {colors : FamilyColor W P}
    (i : Fin P) : (RoleCoordinate W b ⊕ RoleCoordinate W b) → WitnessVar W b P colors
  | .inl wk => rootVar wk
  | .inr wk => copyVar i wk

/-- The generic polynomial with *integer polynomial* coefficients. -/
noncomputable def universalGenericPolynomial {W : Type*} [DecidableEq W]
    (U : Finset W) (b d : ℕ) (j : ↥U) :
    MvPolynomial (Fin b ⊕ Fin b) (MvPolynomial (CoeffIndex U b d) ℤ) :=
  ∑ m : Monomial (Fin b ⊕ Fin b) d,
    MvPolynomial.monomial m.val (MvPolynomial.X (j, m))

/-- The existing one-copy equations, now over `ℤ[coefficients]` rather than
having already fixed the coefficients in a field. -/
noncomputable def universalCopyEqs {W : Type*} [DecidableEq W]
    (G : SimpleGraph W) (U : Finset W) (b d : ℕ) (color : W → Bool) :
    (RootConstraint W U b ⊕ EdgeConstraint G U) →
      MvPolynomial (RoleCoordinate W b ⊕ RoleCoordinate W b)
        (MvPolynomial (CoeffIndex U b d) ℤ)
  | .inl (w, k) => MvPolynomial.X (.inr (w, k)) - MvPolynomial.X (.inl (w, k))
  | .inr (uv, j) => MvPolynomial.rename (Sum.inr ∘ edgeIndex color uv.1.1 uv.1.2)
      (universalGenericPolynomial U b d j)

/-- Simultaneous rooted-copy equations, internal role noncollisions, and
pairwise distinct-copy noncollisions.  Each vector noncollision is expressed
by the existence of auxiliary weights whose dot product with the vector is
one. -/
noncomputable def witnessEqs {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) (U : Finset W) (b d P : ℕ) (colors : FamilyColor W P) :
    WitnessEq G U b P colors → MvPolynomial (WitnessVar W b P colors)
      (MvPolynomial (CoeffIndex U b d) ℤ)
  | .inl (i, e) => MvPolynomial.rename (copyVarRename i)
      (universalCopyEqs G U b d (colors.2 i) e)
  | .inr (.inl q) =>
      (∑ k : Fin b, MvPolynomial.X (internalAuxVar q k) *
        (MvPolynomial.X (copyVar q.1 (q.2.1.1, k)) -
         MvPolynomial.X (copyVar q.1 (q.2.1.2, k)))) - 1
  | .inr (.inr q) =>
      (∑ wk : RoleCoordinate W b, MvPolynomial.X (distinctAuxVar q wk) *
        (MvPolynomial.X (copyVar q.1.1 wk) - MvPolynomial.X (copyVar q.1.2 wk))) - 1

/-- Read root coordinates from a witness assignment. -/
def witnessRoot {W K : Type*} {b P : ℕ} {colors : FamilyColor W P}
    (x : WitnessVar W b P colors → K) : RoleCoordinate W b → K := fun wk => x (rootVar wk)

/-- Read the coordinates of one copy from a witness assignment. -/
def witnessCopy {W K : Type*} {b P : ℕ} {colors : FamilyColor W P}
    (x : WitnessVar W b P colors → K) (i : Fin P) : RoleCoordinate W b → K :=
  fun wk => x (copyVar i wk)

/-- Specializing the universal generic polynomial gives the existing generic
polynomial with exactly the assigned coefficients. -/
theorem map_universalGenericPolynomial {W K : Type*} [DecidableEq W] [Field K]
    (U : Finset W) (b d : ℕ) (c : CoeffIndex U b d → K) (j : ↥U) :
    MvPolynomial.map (MvPolynomial.aeval c).toRingHom (universalGenericPolynomial U b d j) =
      genericPolynomial d c j := by
  classical
  simp [universalGenericPolynomial, genericPolynomial, MvPolynomial.map_monomial]

/-- Specialization recovers `copySystemEqs` literally. -/
theorem map_universalCopyEqs {W K : Type*} [DecidableEq W] [Field K]
    (G : SimpleGraph W) (U : Finset W) (b d : ℕ) (c : CoeffIndex U b d → K)
    (color : W → Bool) (e : RootConstraint W U b ⊕ EdgeConstraint G U) :
    MvPolynomial.map (MvPolynomial.aeval c).toRingHom (universalCopyEqs G U b d color e) =
      copySystemEqs G U b d c color e := by
  cases e with
  | inl r =>
    rcases r with ⟨w, k⟩
    simp [universalCopyEqs, copySystemEqs]
  | inr edge =>
    rcases edge with ⟨uv, j⟩
    simp only [universalCopyEqs, copySystemEqs, MvPolynomial.map_rename]
    rw [map_universalGenericPolynomial U b d c j]

/-- Evaluating a nested polynomial is the same as first specializing its
coefficient polynomials and then evaluating the witness variables. -/
theorem systemEval_eq_eval_map {R K C V : Type*} [CommRing R] [CommRing K] [Algebra R K]
    (c : C → K) (x : V → K) (p : MvPolynomial V (MvPolynomial C R)) :
    systemEval c x p = MvPolynomial.eval x (MvPolynomial.map (MvPolynomial.aeval c).toRingHom p) := by
  exact (MvPolynomial.eval_map _ _ _).symm

@[simp] theorem systemEval_X {R K C V : Type*} [CommRing R] [CommRing K] [Algebra R K]
    (c : C → K) (x : V → K) (v : V) :
    systemEval c x (MvPolynomial.X v : MvPolynomial V (MvPolynomial C R)) = x v := by
  simp [systemEval]

/-- The copy equations in the witness system evaluate to the pre-existing
one-copy equations. -/
theorem witnessEqs_copy_eval {W K : Type*} [Fintype W] [DecidableEq W] [Field K]
    (G : SimpleGraph W) (U : Finset W) (b d P : ℕ) (colors : FamilyColor W P)
    (c : CoeffIndex U b d → K) (x : WitnessVar W b P colors → K)
    (i : Fin P) (e : RootConstraint W U b ⊕ EdgeConstraint G U) :
    systemEval c x (witnessEqs G U b d P colors (.inl (i, e))) =
      MvPolynomial.eval (Sum.elim (witnessRoot x) (witnessCopy x i))
        (copySystemEqs G U b d c (colors.2 i) e) := by
  rw [systemEval_eq_eval_map, witnessEqs, MvPolynomial.map_rename,
    map_universalCopyEqs, MvPolynomial.eval_rename]
  have hh : x ∘ copyVarRename i = Sum.elim (witnessRoot x) (witnessCopy x i) := by
    funext z
    cases z <;> rfl
  rw [hh]

/-- Evaluation of an internal noncollision equation. -/
theorem witnessEqs_internal_eval {W K : Type*} [Fintype W] [DecidableEq W] [Field K]
    (G : SimpleGraph W) (U : Finset W) (b d P : ℕ) (colors : FamilyColor W P)
    (c : CoeffIndex U b d → K) (x : WitnessVar W b P colors → K)
    (q : InternalPair colors) :
    systemEval c x (witnessEqs G U b d P colors (.inr (.inl q))) =
      (∑ k : Fin b, x (internalAuxVar q k) *
        (witnessCopy x q.1 (q.2.1.1, k) - witnessCopy x q.1 (q.2.1.2, k))) - 1 := by
  classical
  simp [witnessEqs, witnessCopy]

/-- Evaluation of a distinct-copy noncollision equation. -/
theorem witnessEqs_distinct_eval {W K : Type*} [Fintype W] [DecidableEq W] [Field K]
    (G : SimpleGraph W) (U : Finset W) (b d P : ℕ) (colors : FamilyColor W P)
    (c : CoeffIndex U b d → K) (x : WitnessVar W b P colors → K)
    (q : SameColorCopyPair colors) :
    systemEval c x (witnessEqs G U b d P colors (.inr (.inr q))) =
      (∑ wk : RoleCoordinate W b, x (distinctAuxVar q wk) *
        (witnessCopy x q.1.1 wk - witnessCopy x q.1.2 wk)) - 1 := by
  classical
  simp [witnessEqs, witnessCopy]

#print axioms map_universalCopyEqs
#print axioms witnessEqs_copy_eval
#print axioms witnessEqs_internal_eval
#print axioms witnessEqs_distinct_eval

end E571LowerCertificate
