import Submission.E773.GramEnd4
import Submission.E773.GramLift3

/-! # Two physical-normalization errors suffice for the selected-model Gram law

Both errors are unweighted averages of norms. The ordered-pair normalization is by
`I.card²`, not by `I.offDiag.card`. No comparison estimate is asserted here.
-/

namespace E773
noncomputable section
open GramEnd4 GramExpansion8 GramFinish GramLift3 GramPositive
open scoped ComplexConjugate

namespace GramSelected25

/-- The singleton and mixed-pair estimates in physical `1/N²` units. The left
row is unconjugated; its raw orientation is `signedAngle p.swap`. -/
abbrev PhysicalL1 (N : ℕ) (I : Finset Ang) (G : ScalarModel) (err : ℝ) : Prop :=
  (∀ α c β γ, meanOn I (fun i => ‖modelSum N (G α c β γ i) -
    atomMean N (atom N α c β γ)‖) ≤ err) ∧
  (∀ α c β γ α' c' β' γ', offAvg I (fun p =>
    ‖raw N (signedAngle p.swap) (atom N α c β γ) (atom N α' c' β' γ') -
      modelSum N (fun z => G α c β γ p.1 z * conj (G α' c' β' γ' p.2 z))‖) ≤ err)

/-- For a fixed unit-bounded family, pass the two scalar estimates directly to
`of_physicalL1` and the resulting atom law to `gramLaw_of_atomLaw`. -/
theorem gramLaw_of_physicalL1 {G : ℕ → ScalarModel}
    (hG : ∀ (l : ℕ) (B : PrimeBand l) α c β γ i, i ∈ B.reps →
      ∀ z ∈ modelBox (bigN l), ‖G l α c β γ i z‖ ≤ 1)
    (errors : ∃ S A : ℕ, ∀ (l K : ℕ) (B : PrimeBand l),
      Budget l K → B.enough K → K^S ≤ l → PhysicalL1 (bigN l) B.reps (G l) ((K : ℝ)^A/l)) :
    GramLaw := by
  obtain ⟨S, A, h⟩ := errors
  apply gramLaw_of_atomLaw (M := G)
  refine ⟨S, A, ?_⟩
  intro l K B hb hen hroom
  have hl : 0 < l := (pow_pos (lt_of_lt_of_le (by decide : 0 < 2) hb.1) S).trans_le hroom
  have hM : 0 < short l := pow_pos hl 2
  have hI : B.reps.Nonempty := Finset.card_pos.mp (Nat.pos_of_mul_pos_left (hM.trans_le hen))
  obtain ⟨hm, hp⟩ := h l K B hb hen hroom
  exact AtomComparison.of_physicalL1 (pow_pos hl _) hI (hG l B) hm hp

/-- f417 in the coefficient order of f486, fixed before either atom or row is chosen. -/
abbrev selectedAt : ℕ → ScalarModel :=
  fun l α c β γ => selectedModel (short l) (bigN l) ⟨α,c,β,γ⟩

theorem modelBox_eq_iSquare (N : ℕ) : modelBox N = Grid1.iSquare (2*N) := rfl

/-- No eligibility, coprimality, box membership, or lower bound on the scale is needed. -/
theorem norm_selectedModel_le_one (M N : ℕ) (p : GramElim.PlanarAtom) (i z : Ang) :
    ‖selectedModel M N p i z‖ ≤ 1 := by
  by_cases h : EligibleAt M N p
  · rw [selectedModel_of_eligible h]
    unfold Grid1.model
    split
    · exact (Circle.norm_coe _).le
    · simp
  · simp [selectedModel_of_ineligible h]

end GramSelected25

open GramSelected25 in
/-- The selected family's only inputs are the two averaged scalar inequalities in
`PhysicalL1`. The endpoint uses `max S (A+14)` and `1/25`, without changing the inputs. -/
theorem gramLaw_of_selected_physicalL1
    (errors : ∃ S A : ℕ, ∀ (l K : ℕ) (B : PrimeBand l), Budget l K → B.enough K → K^S ≤ l →
      PhysicalL1 (bigN l) B.reps (selectedAt l) ((K : ℝ)^A/l)) : GramLaw :=
  gramLaw_of_physicalL1 (G := selectedAt)
    (fun l _ α c β γ i _ z _ => norm_selectedModel_le_one (short l) (bigN l) ⟨α,c,β,γ⟩ i z) errors

end
end E773
