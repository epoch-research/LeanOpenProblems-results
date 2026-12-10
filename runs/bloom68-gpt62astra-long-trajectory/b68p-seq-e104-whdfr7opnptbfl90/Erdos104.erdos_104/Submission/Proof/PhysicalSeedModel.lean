import Submission.Proof.PhysicalSeedRows
import Submission.Proof.MatchedSliceReal

/-! The MatchedSlice client on the compressed system. In particular generic
seed equality and the anchor are field identities, not consequences inferred
backwards from ordinary evaluations. -/
namespace Audit104.PhysicalSeed.Programs
noncomputable section
open Finset HeightCalibrate Physical Reading MatchedSlice MvPolynomial Nonstationary
open scoped Classical ComplexConjugate Audit104.MatchedSlice Audit104.JetDeform Audit104.SliceLine
variable {U : MesoPack.Table} {A : Slotted U} {C : Finset U.sites} {S : Finset ℂ} {o : U.sites} {B : ℕ}
variable (P : Programs A C o S B)

abbrev Slice (δ : Derivation ℚ ℂ ℂ) := Model (tuple (S := S) (A := A) (o := o)) (JetDeform.overAlgebraicConstants Gaussian δ) P.rows

theorem exists_slice (δ : Derivation ℚ ℂ ℂ) : Nonempty (P.Slice δ) := exists_matchedSlice _ δ _ P.solves P.degree

variable {δ : Derivation ℚ ℂ ℂ} (M : P.Slice δ)
abbrev reading := M.reading P.chart

theorem good : (P.reading M).Good A.slots C := by
  apply M.good P.chart
  · intro i hi j hj eq; change i ∈ used A.slots C at hi; change j ∈ used A.slots C at hj; exact (pose A o).injective (by simpa only [placedPin,if_pos hi,if_pos hj] using eq)
  · intro i hi j hj eq; change i ∈ C at hi; change j ∈ C at hj; exact Subtype.ext ((pose A o).injective (by simpa only [placedSite,if_pos hi,if_pos hj] using eq))
  · intro e he a; exact nominated he a

theorem anchored : Anchored (P.reading M) A.slots C := by
  refine ⟨o,P.origin,0,?_⟩
  change ((split (P.site o)).point M.evalHom).x = 0 ∧ ((split (P.site o)).point M.evalHom).y = 0 ∧
    ((split (P.pin (anchor A o))).point M.evalHom).x = 1 ∧ ((split (P.pin (anchor A o))).point M.evalHom).y = 1
  rw [P.fixedSite,P.fixedPin]; simp [Split.point,Fraction.value,split,mix,extendFrac,zeroCart,oneCart,Fraction.poly]

/-- The physical derivation sees the reframed coordinates, not the old
velocity times a fitted constant rotation. Only the squared distances are
unchanged by the pose. -/
theorem moves {D : Derivation ℚ ℝ ℝ} (extD : ∀ z, δ z = complexVelocity D z) {e f : U.sites}
    (he : e ∈ C) (hf : f ∈ C) (moves : D (dist (e:ℂ) (f:ℂ)^2) ≠ 0) :
    M.dt (HeightCalibrate.D ((P.reading M).site e) ((P.reading M).site f)) ≠ 0 := by
  apply (M.distance_jet (P.chart.site_fits e) (P.chart.site_fits f)).2.ne_zero
  rw [Full.split_dist,placedSite,placedSite,if_pos he,if_pos hf,(pose A o).dist_eq,JetDeform.overAlgebraicConstants_apply,extD]
  intro h; exact moves (by simpa only [complexVelocity,Complex.ofReal_re,Complex.zero_re] using congrArg Complex.re h)

theorem seed_eq (j : Fin (arity S)) :
    M.seed j = cart ((P.reading M).pin (labels S j).1) (labels S j).2 := by
  have eq := M.eq_of_row (P.projection j) (variableFrac j) (P.projection_fits j).1
    (by simp [variableFrac,Fraction.poly,Fraction.regular]) (Chart.row_mem P.rows ⟨.inr j,rfl⟩)
  have proj : M.val (P.projection j) = M.seed j := by simpa [Model.val,Fraction.value,variableFrac,Fraction.poly] using eq
  rw [← proj]; symm
  apply cart_point
  · exact M.eval_C ii
  · intro a; apply M.den_ne (r := extendFrac (P.pin (labels S j).1 a))
    change aeval _ (extend _) ≠ 0; rw [read_extend]; exact (P.pin_fit _ a).1

theorem cheap_seeds {K : ℕ} (O : Calibrated K A.slots C (P.reading M)) (j : Fin (arity S)) :
    (Height.height ℂ (M.seed j) : ℝ) ≤ heightCost K * O.J := by
  rw [P.seed_eq M]; exact O.seed_entries _ (P.survive (labels S j).1.property) _

theorem cheap_polar {K : ℕ} (O : Calibrated K A.slots C (P.reading M)) :
    (polar M.seed : ℝ) ≤ arity S * (heightCost K * O.J) := by
  have eq := funext (P.seed_eq M)
  rw [eq]; exact O.seed_polar _ _ (fun i => P.survive (labels S i).1.property)

/-- One and the same specialized first-jet wall on every surviving pin and
site, at their new positions with the global real-derived velocity there. -/
theorem first_jet_wall {D : Derivation ℚ ℝ ℝ} (extD : ∀ z, δ z = complexVelocity D z)
    {H : MvPolynomial (Fin 2) M.field} (hn : H ≠ 0) :
    ∃ h : MvPolynomial (Fin 2) ℂ, h ≠ 0 ∧ h.totalDegree ≤ H.totalDegree ∧
      (∀ p ∈ used A.slots C, let x := ((P.reading M).pin p).x; let z := pose A o p
        eval ![x,M.dt x] H = 0 → eval ![z,complexVelocity D z] h = 0) ∧
       ∀ e ∈ C, let x := ((P.reading M).site e).x; let z := pose A o e
        eval ![x,M.dt x] H = 0 → eval ![z,complexVelocity D z] h = 0 := by
  obtain ⟨h,ne,d,pins,sites⟩ := M.reading_wall P.chart hn
  exact ⟨h,ne,d,fun p hp => by simpa only [placedPin,if_pos hp,JetDeform.overAlgebraicConstants_apply,extD] using pins p,
    fun e he => by simpa only [placedSite,if_pos he,JetDeform.overAlgebraicConstants_apply,extD] using sites e⟩

end
end Audit104.PhysicalSeed.Programs
