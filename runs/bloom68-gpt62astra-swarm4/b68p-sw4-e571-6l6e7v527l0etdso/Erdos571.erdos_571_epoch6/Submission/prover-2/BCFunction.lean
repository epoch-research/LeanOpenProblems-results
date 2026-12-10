import Submission.BCGrid
import Submission.BCHost

/-! # Polynomial-evaluation host graphs -/

namespace Erdos571.Lower

open Finset

/-- Indices for the polynomial coefficients (output component, projection, power). -/
abbrev CoeffIdx (A K : Type*) (m : ℕ) := A × K × Fin m

/-- The vertex-coordinate indices and the indices used as input to the polynomial. -/
abbrev VecIdx (A J : Type*) := J ⊕ A
abbrev InputIdx (A J : Type*) := VecIdx A J ⊕ J
abbrev inputDim (A J : Type*) [Fintype A] [Fintype J] := Fintype.card (InputIdx A J)

abbrev HostVert (A J L : Type*) := ((VecIdx A J → L) ⊕ ((J → L) × (A → L)))

/-- Record the coordinates of a vertex, forgetting which part it belongs to. -/
def flat {A J L : Type*} : HostVert A J L → VecIdx A J → L
  | .inl x => x
  | .inr z => Sum.elim z.1 z.2

/-- Concatenate the coordinates specifying an edge in the function graph. -/
noncomputable def edgeInput {A J L : Type*} [Fintype A] [Fintype J]
    (x : VecIdx A J → L) (t : J → L) : Fin (inputDim A J) → L :=
  Sum.elim x t ∘ (Fintype.equivFin (InputIdx A J)).symm

theorem edgeInput_inj {A J L : Type*} [Fintype A] [Fintype J]
    {x x' : VecIdx A J → L} {t t' : J → L} (h : edgeInput x t = edgeInput x' t') :
    x = x' ∧ t = t' := by
  let e := Fintype.equivFin (InputIdx A J)
  have he (i : InputIdx A J) : Sum.elim x t i = Sum.elim x' t' i := by
    simpa [edgeInput, e] using congrFun h (e i)
  exact ⟨funext fun i => he (.inl i), funext fun i => he (.inr i)⟩

noncomputable def polyOut {K L A : Type*} [Field K] [Fintype K] [Field L] [Algebra K L]
    {d m : ℕ} (c : CoeffIdx A K m → L) (x : Fin d → L) (a : A) : L :=
  ∑ t : K, ∑ j : Fin m, c (a, t, j) * (code t x) ^ (j : ℕ)

noncomputable def polyHost {K L A J : Type*} [Fintype A] [Fintype J]
    [Field K] [Fintype K] [Field L] [Algebra K L] {m : ℕ} (c : CoeffIdx A K m → L) :
    SimpleGraph (HostVert A J L) :=
  funGraph (fun x t => polyOut c (edgeInput x t))

end Erdos571.Lower
