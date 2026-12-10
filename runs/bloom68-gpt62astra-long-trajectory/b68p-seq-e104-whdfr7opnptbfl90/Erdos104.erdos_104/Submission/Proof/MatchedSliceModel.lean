import Submission.Proof.MatchedSliceConstants
import Submission.Proof.MatchedSliceResidue
import Submission.Proof.MatchedSliceChart
import Submission.Proof.SliceLine

/-! The two-step model, with a *single* output function field over ℂ(T).
The line-place readout is intermediate: its numbers are not passed off as
the physical placement. `mark` composes the two specializations on a subring. -/
namespace Audit104.MatchedSlice
noncomputable section
open JetDeform SliceLine Audit104.Height LayerWall LocalDeriv MvPolynomial
open scoped Audit104.JetDeform Audit104.SliceLine Cardinal IntermediateField

variable {k : Type} [Field k] [Algebra k ℂ] {b : ℕ} {ι : Type*}

/-- The physical coefficient copy inside the auxiliary lift. -/
def physicalMap {s : Fin b → ℂ} {D : Derivation k ℂ ℂ} {P : Ideal (Row b k)}
    (J : Lift (Large ℂ) s D P) : ℂ →ₐ[k] J.field := by
  let : IsScalarTower k (Large ℂ) J.field := .of_algebraMap_eq fun _ ↦ rfl
  exact (IsScalarTower.toAlgHom k (Large ℂ) J.field).comp (IsScalarTower.toAlgHom k ℂ (Large ℂ))

/-- Retain the minimal component, the two places and the actual embedding
on coefficients. Neither the function field nor either place is an input. -/
structure Model (s : Fin b → ℂ) (D : Derivation k ℂ ℂ) (f : ι → Row b k) where
  prime : Ideal (Row b k)
  minimal : (Ideal.span (Set.range f)).IsMinimalPrime prime
  lift : Lift (Large ℂ) s D prime
  embed : lift.field →ₐ[k] ℂ
  oriented : ∀ c : k⟮Complex.I⟯, embed (physicalMap lift c) = (c : ℂ)
  line : LineSlice lift.point embed lift.deriv

/-- Use the original list even at a nongeneric or singular physical point. -/
theorem exists_model [CharZero k] (hk : Cardinal.mk k ≤ Cardinal.aleph0) (s : Fin b → ℂ)
    (D : Derivation k ℂ ℂ) (f : ι → Row b k) (hf : ∀ r, aeval s (f r) = 0) {n : ℕ}
    (hd : ∀ r, (f r).totalDegree ≤ n) : Nonempty (Model s D f) := by
  obtain ⟨P,hP,⟨J⟩⟩ := exists_minimal_lift s D f hf
  obtain ⟨j,hj⟩ := oriented_embedding k J.field (physicalMap J) hk (cover_cardinal J.field)
  obtain ⟨S,_⟩ := slice_generic_component (AlgebraicClosure (RatFunc ℂ)) J.point f (J.minimal hP) hd j J.deriv
  exact ⟨⟨P,hP,J,j,hj,S⟩⟩

/-- The physical front door: an ordinary ℚ-derivation, unchanged on all
observations, including when the row field is ℚ(i). -/
theorem exists_matchedSlice [CharZero k] [Algebra.IsSeparable ℚ k] (s : Fin b → ℂ)
    (δ : Derivation ℚ ℂ ℂ) (f : ι → Row b k) (hf : ∀ r, aeval s (f r) = 0) {n : ℕ}
    (hd : ∀ r, (f r).totalDegree ≤ n) : Nonempty (Model s (overAlgebraicConstants k δ) f) := by
  apply exists_model _ s _ f hf hd
  exact (Algebra.IsAlgebraic.cardinalMk_le_max ℚ k).trans (max_le Cardinal.mk_le_aleph0 le_rfl)

namespace Model
variable {s : Fin b → ℂ} {D : Derivation k ℂ ℂ} {f : ι → Row b k} (M : Model s D f)

abbrev field := M.line.field
abbrev seed := M.line.seed
abbrev dt := clockDeriv ℂ M.field

/-- The coefficient map and the seeds used in *all* rational readouts. -/
def evalHom : Row b k →+* M.field := (aeval M.seed).toRingHom.comp (map (LineSlice.coeffMap k ℂ))

def val (r : Fraction b k) : M.field := r.value M.evalHom

theorem den_ne {r : Fraction b k} (hr : r.regular s) : M.evalHom r.den ≠ 0 :=
  (M.line.value_ne_zero_iff _).mpr (M.lift.regular_denominator _ hr).1

/-- Every row has its original meaning as a polynomial in the sliced seeds. -/
theorem solves (l : ι) : M.evalHom (f l) = 0 := M.line.solves f (M.lift.minimal M.minimal) (.inl l)

theorem solves_radical {p : Row b k} (hp : p ∈ (Ideal.span (Set.range f)).radical) : M.evalHom p = 0 :=
  show p ∈ RingHom.ker M.evalHom from ((RingHom.ker_isPrime M.evalHom).radical_le_iff.mpr
    (Ideal.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact M.solves i))) hp

/-- Pull back the physical copy of ℂ under the last residue. -/
def lastMark : Mark M.lift.field ℂ := (Mark.ofPlace M.lift.place).pull
  (algebraMap ℂ (Large ℂ)) (algebraMap ℂ (Large ℂ)).injective

/-- Pull back the domain of the last mark at `T=0`, then read at that mark. -/
def mark : Mark M.field ℂ := (Mark.ofPlace M.line.place).chain M.lastMark M.embed.toRingHom M.embed.injective

theorem match_two {x : M.field} {y : M.lift.field} {a : ℂ} (h : Reads M.line.place x (M.embed y))
    (h' : Reads M.lift.place y (algebraMap ℂ (Large ℂ) a)) : M.mark.Matches x a :=
  Mark.matches_chain _ _ _ _ (Mark.of_reads _ h) (Mark.matches_pull _ _ _ (Mark.of_reads _ h'))

/-- Both entries are in the *same* physical subring, with the indicated
values there. No common rescaling of the derivative is necessary. -/
theorem jet (r : Fraction b k) (hr : r.regular s) :
    M.mark.Matches (M.val r) (r.atSeed s) ∧ M.mark.Matches (M.dt (M.val r)) (D (r.atSeed s)) := by
  have h := M.line.reads_fraction r.num r.den
  have h' := M.lift.reads_fraction r.num r.den hr
  exact ⟨M.match_two h.1 h'.1,M.match_two h.2 h'.2⟩

/-- In particular a physically regular denominator has a regular *inverse*
at the ordinary mark. -/
theorem denominator (r : Fraction b k) (hr : r.regular s) : M.evalHom r.den ≠ 0 ∧
    M.mark.Matches (M.evalHom r.den)⁻¹ (aeval s r.den)⁻¹ := by
  let t : Fraction b k := ⟨1,r.den⟩
  have h := (M.jet t hr).1
  change M.mark.Matches (M.evalHom 1 / M.evalHom r.den) (aeval s (1 : Row b k) / aeval s r.den) at h
  simpa only [map_one,one_div] using And.intro (M.den_ne hr) h

theorem moves (r : Fraction b k) (hr : r.regular s) (h : D (r.atSeed s) ≠ 0) : M.dt (M.val r) ≠ 0 :=
  (M.jet r hr).2.ne_zero h

end Model
end
end Audit104.MatchedSlice
