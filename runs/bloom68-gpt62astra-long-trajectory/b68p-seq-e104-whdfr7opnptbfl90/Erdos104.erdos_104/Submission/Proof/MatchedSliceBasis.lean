import Submission.Proof.MatchedSliceModel

/-! Geometry and common pole prices in precisely the field carrying the
matched jet. Neither isolation nor the existence of a basis is a chart input. -/
namespace Audit104.MatchedSlice.Model
noncomputable section
open MvPolynomial SeedSeparator Audit104.Height SpanWall Module
open scoped Audit104.JetDeform Audit104.SliceLine
variable {k : Type} [Field k] [Algebra k ℂ] {b : ℕ} {ι : Type*} {s : Fin b → ℂ}
  {δ : Derivation k ℂ ℂ} {f : ι → Row b k} (M : Model s δ f)

abbrev system := M.line.system f

theorem finite : FiniteDimensional (RatFunc ℂ) M.field := M.line.functionField

theorem generate : IntermediateField.adjoin (RatFunc ℂ) (Set.range M.seed) = ⊤ := M.line.generate

theorem generate_of_motion [CharZero k] (r : Fraction b k) (h : r.regular s) (moves : δ (r.atSeed s) ≠ 0) :
    IntermediateField.adjoin ℂ (Set.range M.seed) = ⊤ :=
  M.line.generate_of_moving_fraction (M.lift.moves_fraction _ _ h moves)

theorem solves_system (l : ι ⊕ Fin M.line.d) : aeval M.seed (M.system l) = 0 :=
  M.line.solves f (M.lift.minimal M.minimal) l

theorem system_degree {n : ℕ} (hd : ∀ i, (f i).totalDegree ≤ n) (l) : (M.system l).totalDegree ≤ max n 1 :=
  M.line.degree_system f hd l

theorem isolated {Ω : Type*} [Field Ω] [Algebra (RatFunc ℂ) Ω] (e : M.field →ₐ[RatFunc ℂ] Ω) :
    IsIsolatedRoot (fun l ↦ map (algebraMap (RatFunc ℂ) Ω) (M.system l)) (fun i ↦ e (M.seed i)) :=
  M.line.isolated f (M.lift.minimal M.minimal) e

theorem realized (Ω : Type*) [Field Ω] [Algebra (RatFunc ℂ) Ω] [IsAlgClosed Ω] :
    ∃ e : M.field →ₐ[RatFunc ℂ] Ω, IsIsolatedRoot (fun l ↦ map (algebraMap (RatFunc ℂ) Ω) (M.system l))
      (fun i ↦ e (M.seed i)) := M.line.exists_isolated f (M.lift.minimal M.minimal)

/-- `b*(n-1)` is seed-variable degree, not clock degree. Even when `n=0`
the affine line rows add no cost to the monomial envelope. -/
theorem pole_basis [Finite ι] {n : ℕ} (hd : ∀ i, (f i).totalDegree ≤ n) :
    ∃ B : Basis (Fin (finrank (RatFunc ℂ) M.field)) (RatFunc ℂ) M.field,
      (∀ i, B i ∈ boundedValues M.seed (b*(n-1))) ∧
      basisDiv B ≤ (b*(n-1)) • seedDiv ℂ M.seed ∧
      (basisDiv B).degree ≤ (b*(n-1)) * ∑ i, height ℂ (M.seed i) := by
  let := Fintype.ofFinite ι
  have h := exists_pole_basis (Ω := AlgebraicClosure (RatFunc ℂ)) M.system (M.system_degree hd)
    M.seed M.generate M.isolated
  simpa only [show max n 1 - 1 = n-1 by omega] using h

end
end Audit104.MatchedSlice.Model
