import Submission.EuclideanThreeScopedRows
import Submission.EuclideanThreeUnitSignature

/-! # From the native radial and interpolation theorems to one clipped Euclidean graph

The first argument of `eventually_native` is supplied by `Radial3Space.euclidean` at
`A=2,T=16`; its independent interpolation argument is supplied by
`PhysicalRadialMarginal.euclidean_row (RingHom.id ℝ)`. Neither input assumes a retained graph,
a fiber cap, an angular rank statement or motion control. Both come with separate signature
modules so their producers do not depend on the rest of the physical row construction.
-/

noncomputable section
namespace Erdos1083.EuclideanThreeRows
open Finset Filter
attribute [local instance low] Classical.propDecidable

private theorem mem_native_row {X : Type*} {Q : Finset X} {S : Finset (X × X)} {p x : X} :
    x ∈ PhysicalRows.row Q S p ↔ x ∈ Q ∧ (p,x) ∈ S := by simp [PhysicalRows.row]

/-- Build from the native pin certificate and endpoint-count interpolation theorem directly.
No estimate on multiplicities is spent to pass to direction sites. -/
theorem rows_of_typical {Q G : Finset Point} {B D : ℕ}
    (h : RadialScope.Typical Q (fun p ↦ p.ofLp) G B) (hn : 256*(distinctDistances Q+1) ≤ Q.card)
    (hD : 16*(B+1)+1 ≤ D) (ci : UnitRowInterpolation) : Rows Q (segments Q G) D := by
  have g := goodPins_of_typical h
  refine ⟨PhysicalRows.kept_subset ..,
    PhysicalRows.affine_dense Q G (excluded Q) g.subset g.dense le_rfl hn g.pivot,
    PhysicalRows.affine_fibers Q G (excluded Q) cutoff, ?_⟩
  intro p
  let R := PhysicalRows.row Q (segments Q G) p
  have hm (i : R) := PhysicalRows.mem_kept.mp (mem_native_row.mp i.2).2
  intro i
  have hc := ci p (B := B) (Q := Q) (h.zeros p (hm i).2.1) (fun j : R ↦ (j : Point))
    (fun j ↦ (hm j).1.2.1) (fun j he ↦ (hm j).2.2.2 (mem_filter.mpr ⟨(hm j).1.2.1,he⟩))
  obtain ⟨f,hf,h1,h0⟩ := hc i
  exact ⟨f,hf.trans hD,h1,h0⟩

/-- Keep the native good pins and their exact budget in the conclusion, on the very same
half-retained cloud as the line cap, dense edge bound and both physical angular marginals. -/
theorem eventually_native {δ η : ℝ} (hδ : 0 < δ) (hs : Scope η) (ci : UnitRowInterpolation) :
    ∀ᶠ n : ℕ in atTop, ∀ P : Finset Point, P.card = n →
      (distinctDistances P : ℝ) < (n:ℝ)^((2:ℝ)/3-δ) →
      ∃ (Q G : Finset Point) (S : Finset (Point × Point)), Prepared n δ P Q ∧
        RadialScope.Typical Q (fun p ↦ p.ofLp) G (RadialScope.budget η n) ∧ S = segments Q G ∧
        Rows Q S (degreeLimit n η) ∧ n^2 ≤ 16*S.card := by
  filter_upwards [eventually_prepared hδ, hs] with n hprep hscope P hP hsmall
  obtain ⟨Q,hQ⟩ := hprep P hP hsmall
  obtain ⟨⟨G,hG⟩,hD⟩ := hscope Q hQ.upper hQ.half hQ.original_palette
  have hrows := rows_of_typical (D := degreeLimit n η) hG hQ.linear (by unfold degreeLimit; omega) ci
  exact ⟨Q,G,segments Q G,hQ,hG,rfl,hrows,hrows.original_mass hQ.half⟩

end Erdos1083.EuclideanThreeRows
