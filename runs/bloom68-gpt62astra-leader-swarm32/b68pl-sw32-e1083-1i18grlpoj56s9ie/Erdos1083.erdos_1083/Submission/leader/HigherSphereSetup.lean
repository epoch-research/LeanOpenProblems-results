import Submission.PreparedDirectionTests
import Submission.SampleRegular
import Submission.HouseholderRows

/-! # Physical data on one retained high-dimensional spherical cloud

In the small-palette alternative, retain an antipode-free half of the cloud and one
dense directed edge set before any pairs of pinned rows are queried.  The point degree
and both ray marginal degrees are bounded by the same ceiling at the *original*
cardinality.  In intrinsic dimension at least four the angular clipping budget contains
all sites; thus there is no rich-motion deletion in this step. -/

namespace Erdos1083.HigherSphereSetup
open Filter Finset HouseholderScale SphericalCoordinates PhysicalRows
open scoped BigOperators Matrix RealInnerProductSpace

/-- Everything here refers to the same retained sites, chosen frame, and directed rows.
Endpoint families in the marginal property may have repetitions. -/
structure Data {m : ℕ} (Q : Finset (E ((m+1)+1))) (S : Finset (HouseholderRows.Label (E ((m+1)+1))))
    (R : Frame (m+1)) (D : ℕ) : Prop where
  unit : UnitCloud Q
  noAnti : NoAntipodes Q
  good : Good R Q
  edge : S ⊆ Q.offDiag
  dense : Q.card^2 ≤ 4 * S.card
  pal : distinctDistances Q ≤ D
  pointBudget : Q.card ≤ D^m
  rayBudget : Q.card ≤ (2*D+1)^((m+1)-2)
  fibers : ∀ p u, PhysicalRows.fiber Q S p (radial p) u ≤ 100000000
  tests : ∀ {ι : Type} (p : E ((m+1)+1)), p ∈ Q → ∀ x : ι → E ((m+1)+1),
    (∀ i, (p,x i) ∈ S) → AngularFieldRank.Marginal (fun i => (radial p (x i)).ofLp) D

/-- Reindex the degree-preserving tangent query by an arbitrary endpoint family. -/
private theorem radial_test {d D : ℕ} {p : E (d+1)} {Q : Finset (E (d+1))}
    {S : Finset (E (d+1) × E (d+1))} (hu : ‖p‖=1) (hS : S ⊆ Q.offDiag)
    (h : PreparedDirectionTests.Tests.{0} (row Q S p) (PinDimension.tangentProjection p) D)
    {ι : Type} (x : ι → E (d+1)) (hx : ∀ i, (p,x i) ∈ S) :
    AngularFieldRank.Marginal (fun i => (radial p (x i)).ofLp) D := by
  classical
  let W := (ℝ ∙ p)ᗮ
  let b := stdOrthonormalBasis ℝ W
  let v := fun x : E (d+1) => unitVec (PinDimension.tangentProjection p x)
  have memRow (i : ι) : x i ∈ row Q S p := by
    simp only [row, mem_filter]
    exact ⟨(mem_offDiag.mp (hS (hx i))).2.1, hx i⟩
  have H := SampleRegular.marginal_tangent W b ((row Q S p).image v) (fun i => v (x i))
    (fun i => mem_image_of_mem _ (memRow i)) (h.unit b)
  have eq (y : E (d+1)) : (v y : E (d+1)) = radial p y :=
    PreparedDirectionTests.coe_unit_tangent hu y
  simpa only [eq] using H

/-- Produce the physical data uniformly in arbitrary input clouds at their original scale.
The small-palette exponent and the testing-degree slack are chosen independently. -/
theorem eventual_data {m : ℕ} (hm : 3 ≤ m)
    (ih : ∀ j, 2 ≤ j → j < m+1 → DimensionCap.Spherical j)
    {δ ξ : ℝ} (hδ : 0 < δ) (hξ : 0 < ξ) : ∀ᶠ n : ℕ in atTop,
    ∀ P : Finset (E ((m+1)+1)), P.card = n → UnitCloud P →
      (distinctDistances P:ℝ) < (n:ℝ)^(alpha m - δ) →
      ∃ Q ⊆ P, n ≤ 2*Q.card ∧ Q.card ≤ n ∧
        ∃ (S : Finset (HouseholderRows.Label (E ((m+1)+1)))) (R : Frame (m+1)),
          Data Q S R (degree m n ξ) := by
  have hd : 4 ≤ m+1 := by omega
  filter_upwards [PreparedDirectionTests.spherical.{0} hd ih hδ 2 (by norm_num),
    eventually_ge_atTop (1:ℕ)] with n hrow hn
  intro P hP hu hpal
  obtain ⟨Q,hQP,hQ,hanti⟩ := antipodal_slice hu
  have hden : n ≤ 2*Q.card := hP ▸ hQ
  have hi : Q.card ≤ n := hP ▸ card_le_card hQP
  have huu : UnitCloud Q := fun x hx => hu x (hQP hx)
  obtain ⟨R,hR⟩ := exists_good Q huu hanti
  have hpalQ : (distinctDistances Q:ℝ) < (n:ℝ)^(alpha m - δ) :=
    lt_of_le_of_lt (Nat.cast_le.mpr (DistanceSlice.subset_palette hQP)) hpal
  have ha : 2/((m+1:ℕ):ℝ) = alpha m := by simp [alpha]
  obtain ⟨S,hS,hdense,hfib,htest⟩ := hrow Q huu hanti hi (by exact_mod_cast hden) (ha.symm ▸ hpalQ)
  have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hD := (degree_bounds (m:=m) hn hξ.le).2.1
  have hpD : distinctDistances Q ≤ degree m n ξ := Nat.cast_le.mp <| hpalQ.le.trans <|
    (Real.rpow_le_rpow_of_exponent_le hn1 (show alpha m-δ ≤ alpha m+ξ by linarith)).trans hD
  have hid : ⌊(n:ℝ)^((2:ℝ)/(m+1:ℕ))⌋₊ ≤ degree m n ξ := by
    rw [ha]
    exact (Nat.floor_le_ceil _).trans (Nat.ceil_mono (Real.rpow_le_rpow_of_exponent_le hn1 (le_add_of_nonneg_right hξ.le)))
  let D := degree m n ξ
  have hray : Q.card ≤ (2*D+1)^((m+1)-2) := by
    rw [show m+1-2=m-1 by omega]
    exact (hi.trans (all_sites_le_angular_power hm hn hξ.le)).trans (Nat.pow_le_pow_left (by omega : D ≤ 2*D+1) _)
  refine ⟨Q,hQP,hden,hi,S,R,huu,hanti,hR,hS,hdense,hpD,hi.trans (size_le_degree (m:=m) (by omega) hn hξ.le).2,hray,hfib,?_⟩
  intro ι p hp x hx i
  obtain ⟨f,hf,hv,hz⟩ := radial_test (huu p hp) hS (htest p hp) x hx i
  exact ⟨f,hf.trans hid,hv,hz⟩

end Erdos1083.HigherSphereSetup
