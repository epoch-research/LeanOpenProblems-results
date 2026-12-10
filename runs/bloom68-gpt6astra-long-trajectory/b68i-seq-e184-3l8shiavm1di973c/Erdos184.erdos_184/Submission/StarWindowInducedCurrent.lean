import Submission.StarWindowInducedRows

/-!
# Actual-current graph adapters for corrected local S*

Reference-mask and committed-energy inequalities give access in R\\J into
the CURRENT bulk, including at terminals outside that bulk. The gap is
transported to the genuine induced subtype, never to an ambient graph with
isolates. No ambient edge execution occurs here.
-/

set_option linter.unusedSectionVars false
open scoped BigOperators Classical
noncomputable section
namespace StarWindowInduced
open StarWindow StarWindowPuncture
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (R : SimpleGraph V) [DecidableRel R.Adj]

lemma maskDegree_eq_degreeWithin (U : Finset V) (v : V) :
    maskDegree R U v = (degreeWithin R U v : ℝ) := by
  rw [maskDegree_eq_card]
  congr 1
  unfold degreeWithin
  congr 1
  ext w
  simp only [Finset.mem_filter, Finset.mem_inter, SimpleGraph.mem_neighborFinset]
  exact and_comm

lemma degreeWithin_sum (U : Finset V) (v : V) :
    (degreeWithin R U v : ℝ) = ∑ w, if w ∈ U then (if R.Adj v w then 1 else 0) else 0 := by
  rw [← maskDegree_eq_degreeWithin]
  simp only [maskDegree, Finset.sum_ite_mem, Finset.univ_inter]

/-- Exact complement-row identity, at EVERY original label (including masked terminals). -/
lemma degreeWithin_compl (Z : Finset V) (v : V) :
    (degreeWithin R (Finset.univ \ Z) v : ℝ) = (R.degree v : ℝ) - maskDegree R Z v := by
  rw [degreeWithin_sum, R.degree_eq_sum_if_adj (R := ℝ)]
  have hm : maskDegree R Z v = ∑ w, if w ∈ Z then (if R.Adj v w then (1 : ℝ) else 0) else 0 := by
    simp only [maskDegree, Finset.sum_ite_mem, Finset.univ_inter]
  rw [hm, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro w _
  by_cases hw : w ∈ Z <;> simp [hw]

variable (J : SimpleGraph V) [DecidableRel J.Adj]

/-- Coordinate-level current access, with only actual removed incidences charged. -/
lemma current_access_lower (Z : Finset V) (v : V) :
    (R.degree v : ℝ) - maskDegree R Z v - (J.degree v : ℝ) ≤
      (degreeWithin (R \ J) (Finset.univ \ Z) v : ℝ) := by
  have hrow : ∀ w : V,
      (if R.Adj v w then (1 : ℝ) else 0) ≤
        (if w ∈ Finset.univ \ Z then (if (R \ J).Adj v w then 1 else 0) else 0) +
          (if w ∈ Z then (if R.Adj v w then 1 else 0) else 0) +
            (if J.Adj v w then 1 else 0) := by
    intro w
    by_cases hw : w ∈ Z <;> by_cases hr : R.Adj v w <;> by_cases hj : J.Adj v w <;>
      simp [hw, hr, hj, SimpleGraph.sdiff_adj]
  have hh := Finset.sum_le_sum (fun w (_ : w ∈ (Finset.univ : Finset V)) => hrow w)
  simp only [Finset.sum_add_distrib, ← R.degree_eq_sum_if_adj (R := ℝ),
    ← J.degree_eq_sum_if_adj (R := ℝ), Finset.sum_ite_mem,
    Finset.univ_inter] at hh
  change (R.degree v : ℝ) ≤ maskDegree (R \ J) (Finset.univ \ Z) v +
    maskDegree R Z v + (J.degree v : ℝ) at hh
  rw [maskDegree_eq_degreeWithin (R \ J)] at hh
  linarith

/-- Exact old-reference coefficient 55/64, still an ACTUAL CURRENT access bound. -/
lemma current_access_55_64 (Z : Finset V)
    (hrow : ∀ v, maskDegree R Z v ≤ (1 / 64 : ℝ) * (R.degree v : ℝ))
    (hcommitted : ∀ f, energy J f ≤ (1 / 8 : ℝ) * energy R f) (v : V) :
    (55 / 64 : ℝ) * (R.degree v : ℝ) ≤ (degreeWithin (R \ J) (Finset.univ \ Z) v : ℝ) := by
  have hc := degree_le_of_energy_le R J hcommitted v
  have hh := current_access_lower R J Z v
  have hm := hrow v
  linarith

lemma current_access_half (Z : Finset V)
    (hrow : ∀ v, maskDegree R Z v ≤ (1 / 64 : ℝ) * (R.degree v : ℝ))
    (hcommitted : ∀ f, energy J f ≤ (1 / 8 : ℝ) * energy R f) (v : V) :
    (R.degree v : ℝ) / 2 ≤ (degreeWithin (R \ J) (Finset.univ \ Z) v : ℝ) := by
  have hh := current_access_55_64 R J Z hrow hcommitted v
  have hp : (0 : ℝ) ≤ R.degree v := Nat.cast_nonneg _
  linarith

/-- Survivor-set notation and finite-complement notation have the same original labels. -/
def complementIso (Z : Finset V) :
    survivorGraph R Z ≃g graph R (Finset.univ \ Z) where
  toEquiv :=
    { toFun := fun v => ⟨v.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, v.2⟩⟩
      invFun := fun v => ⟨v.1, (Finset.mem_sdiff.mp v.2).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  map_rel_iff' := by intro v w; rfl

/-- The harmonic comparison yields an absolute gap on the ACTUAL current bulk subtype. -/
theorem current_bulk_gap (hconn : R.Connected) (Z : Finset V)
    (hsurvive : ∃ v, v ∉ Z) (hpositive : ∀ v ∈ Z, R.degree v ≠ 0)
    {gamma : ℝ} (hgamma : 0 ≤ gamma) (hgap : HasGap R gamma)
    (hrow : ∀ v, maskDegree R Z v ≤ (1 / 64 : ℝ) * (R.degree v : ℝ))
    (hmask : ∀ f, smoothedMask R Z f ≤ (1 / 64 : ℝ) * energy R f)
    (hcommitted : ∀ f, energy J f ≤ (1 / 8 : ℝ) * energy R f) :
    HasGap (graph (R \ J) (Finset.univ \ Z)) (gamma / 2) := by
  apply gap_iso (complementIso (R \ J) Z)
  intro f
  let F := survivorExtend Z f
  have hh := current_gap_half R hconn J Z hsurvive hpositive hgamma hgap hrow hmask hcommitted F
  have he : energy (puncture (R \ J) Z) F = energy (survivorGraph (R \ J) Z) f := by
    rw [← survivor_energy]
    congr 1
    funext v
    exact survivorExtend_coe Z f v
  have hv : variance (Finset.univ \ Z) F = variance Finset.univ f := by
    rw [← survivor_variance]
    congr 1
    funext v
    exact survivorExtend_coe Z f v
  rwa [he, hv] at hh

end StarWindowInduced
