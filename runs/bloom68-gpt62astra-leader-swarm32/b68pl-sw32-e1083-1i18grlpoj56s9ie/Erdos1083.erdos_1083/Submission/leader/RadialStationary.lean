import Submission.PrimeCurveCones
import Submission.RadialIdeals
import Submission.PairSheets

/-! # Binding the common-vertex budget to radial-curve aggregation -/
namespace Erdos1083.RadialStationary
open MvPolynomial RadialIdeals RadialLine StationarySecant CurveCones NormField
variable {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]

/-- Two-apex covering degree inequality for the fixed chart at the generic
point. Only the cones on the *second* curve enter this inequality. -/
def PairDegree (k : Type*) [Field k] : Prop :=
  ∀ (J : Ideal (P k)) [J.IsPrime], Affine.dim k J=1 → 1 < Affine.degree J →
    ∀ (A : Finset (V k)) {h : ℕ},
      (∀ a∈A, ∃ f : P k, Irreducible f ∧ f.IsHomogeneous f.totalDegree ∧
        1 < f.totalDegree ∧ f.totalDegree ≤ h ∧ centered a f∈J) →
      ∀ a∈A, ∀ b∈A, a≠b → Affine.degree J ≤ h*(sheets (fracCoord k J) a + sheets (fracCoord k J) b)

/-- One numerical constant fits both clauses of `StationaryBound`,
including vacuous zero-degree queries. -/
theorem bounds_of_pairDegree (hD : PairDegree k) {C : ℕ} (hC : 8 ≤ C) : StationaryBound k C := by
  classical
  have main (B : Finset (Vec k)) (q : Vec k → Form k) (h : ℕ) (hquery : Queries B q h)
      (i j : Curve k) (hi : 1 < curveDegree i) (hj : 1 < curveDegree j)
      (hsep : i.val ≠ j.val ∨ 4*h ≤ curveDegree j) (hB : ∀ a ∈ B, onCone a (q a) i ∧ onCone a (q a) j) :
      B.card ≤ C*h^2 := by
    by_cases hn : B.Nonempty
    swap
    · simp [Finset.not_nonempty_iff_eq_empty.mp hn]
    have : i.val.IsPrime := i.property.1
    have : j.val.IsPrime := j.property.1
    have hpair := hD j.val j.property.2 hj B (h:=h) (fun a ha => ⟨q a,
      (hquery a ha).1.1,(hquery a ha).1.2.1, (hquery a ha).1.2.2,(hquery a ha).2,(hB a ha).2⟩)
    have hm := PrimeCurveCones.card_common_of_pair i.val j.val i.property.2 j.property.2 hi hj B
      (fun a ha => ⟨q a,(hquery a ha).1.1,(hquery a ha).1.2.1,(hquery a ha).1.2.2,(hquery a ha).2,
        (hB a ha).1,(hB a ha).2⟩) hpair hsep
    obtain ⟨a,ha⟩ := hn
    have hh : 1 < h := lt_of_lt_of_le (hquery a ha).1.2.2 (hquery a ha).2
    calc
      _ ≤ _ := hm
      _ ≤ 8*h^2 := by
        have e : 2*h-1+1=2*h := by omega
        have he := congrArg (4*h * ·) e
        nlinarith
      _ ≤ _ := Nat.mul_le_mul_right _ hC
  exact {
    high := fun B q h hq i hi hh hBi => main B q h hq i i hi hi (Or.inr hh.le) (fun a ha => ⟨hBi a ha, hBi a ha⟩)
    pair := fun B q h hq i j hi hj hij => main B q h hq i j hi hj (Or.inl (fun he => hij (Subtype.ext he))) }

/-- Uniform quadratic stationary-secant cap for finite apex sets on actual
prime curves. All geometric and field-theoretic hypotheses needed by the
finite radial aggregation are now built into this theorem. -/
theorem stationary_bound (C : ℕ) (hC : 8 ≤ C) : StationaryBound k C := by
  apply bounds_of_pairDegree _ hC
  intro J hJ hdim hdeg A h H
  exact PencilDegree.pair_sheet_degree_of_mem J hdim hdeg A H

open Classical in
/-- For spatial point sets, only the physical degree-linear curve occupancy
remains as the input to build the six finite radial incidence fields. -/
theorem curve_data [DecidableEq k] (S : Finset (Vec k)) (r C : ℕ) (hC : 8≤C)
    (hmass : ∀ i : Curve k, (S.filter (onCurve i)).card ≤ C*r^2 * curveDegree i) :
    CurveData S r C curveDegree onCurve onCone (fun i => curveDegree i ≤ 1) :=
  curveData S r C (fun I hI => @Affine.exists_hasDegree_of_prime _ _ _ _ _ I hI) hmass (stationary_bound C hC)

end Erdos1083.RadialStationary

#print axioms Erdos1083.RadialStationary.stationary_bound
#print axioms Erdos1083.RadialStationary.curve_data
