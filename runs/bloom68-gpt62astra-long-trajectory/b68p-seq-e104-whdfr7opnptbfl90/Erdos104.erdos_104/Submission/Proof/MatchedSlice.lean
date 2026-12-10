import Submission.Proof.MatchedSliceWall
import Submission.Proof.MatchedSliceOrdinary
import Submission.Proof.MatchedSliceBasis
import Submission.Proof.MatchedSliceEquations
import Submission.Proof.MatchedSliceFull

/-! # A finite isolated complex slice with the given physical first jet

`exists_bridge` collects the main guarantees. More economical clients can
just obtain `⟨M⟩ := exists_matchedSlice s δ f hf hd` and use its methods,
including `M.specialize_wall`, `M.specialize_first_jet`, `M.reading_wall`,
`M.pin_velocity`, `M.site_velocity`, `M.good`, and `M.pole_basis`. The model
can be reused at any number of charts for the same rows. For real-derived
complex jets see `Research104.MatchedSliceNonstationary`.
-/
namespace Audit104.MatchedSlice
noncomputable section
open JetDeform MvPolynomial HeightCalibrate SeedSeparator Audit104.Height SpanWall Module
open scoped Audit104.JetDeform Audit104.SliceLine

/-- All data here refer to one slice, one clock and one physical reading.
`A` gives rational formulas, their ordinary matches and cleared bar rows.
Neither a slice nor a specialization of the whole slice field is supplied. -/
theorem exists_bridge {k : Type} [Field k] [CharZero k] [Algebra k ℂ] [Algebra.IsSeparable ℚ k]
    {b : ℕ} {ι I E : Type*} [Finite ι] (s : Fin b → ℂ) (δ : Derivation ℚ ℂ ℂ) (f : ι → Row b k)
    (hf : ∀ l, aeval s (f l) = 0) {n : ℕ} (hd : ∀ l, (f l).totalDegree ≤ n)
    {pos : I → ℂ} {center : E → ℂ} {edge : I → E → Prop} (A : Chart s f pos center edge) :
    ∃ M : Model s (overAlgebraicConstants k δ) f,
      let G := M.reading A
      FiniteDimensional (RatFunc ℂ) M.field ∧
      G.pos = pos ∧ G.center = center ∧ (∀ i e, edge i e → HeightCalibrate.D (G.pin i) (G.site e) = 1) ∧
      (∀ r : Fraction b k, r.regular s → M.mark.Matches (M.val r) (r.atSeed s) ∧
        M.mark.Matches (M.dt (M.val r)) (δ (r.atSeed s))) ∧
      (∀ H : MvPolynomial (Fin 2) M.field, H ≠ 0 → ∃ h : MvPolynomial (Fin 2) ℂ,
        h ≠ 0 ∧ h.totalDegree ≤ H.totalDegree ∧
        (∀ i, let x := (G.pin i).x; eval ![x,M.dt x] H = 0 → eval ![pos i,δ (pos i)] h = 0) ∧
         ∀ e, let x := (G.site e).x; eval ![x,M.dt x] H = 0 → eval ![center e,δ (center e)] h = 0) ∧
      (∀ e : M.field →ₐ[RatFunc ℂ] AlgebraicClosure (RatFunc ℂ), IsIsolatedRoot
        (fun l ↦ map (algebraMap (RatFunc ℂ) _) (M.system l)) (fun i ↦ e (M.seed i))) ∧
      ∃ B : Basis (Fin (finrank (RatFunc ℂ) M.field)) (RatFunc ℂ) M.field,
        (∀ i, B i ∈ boundedValues M.seed (b*(n-1))) ∧ basisDiv B ≤ (b*(n-1)) • seedDiv ℂ M.seed ∧
        (basisDiv B).degree ≤ (b*(n-1)) * ∑ i, height ℂ (M.seed i) := by
  obtain ⟨M⟩ := exists_matchedSlice s δ f hf hd
  exact ⟨M,M.finite,funext (M.pos_eq A),funext (M.center_eq A),fun _ _ he ↦ M.bar A he,
    M.jet,fun _ hn ↦ M.reading_wall A hn,M.isolated,M.pole_basis hd⟩

end
end Audit104.MatchedSlice
