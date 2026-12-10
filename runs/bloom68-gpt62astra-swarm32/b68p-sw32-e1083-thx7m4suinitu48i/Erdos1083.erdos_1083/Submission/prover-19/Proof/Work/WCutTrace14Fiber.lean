import Submission.Proof.Work.WCutTrace14
import Submission.Proof.Work.WCutGate14
import Submission.Proof.Work.BareRankGlue

/-!
# Endpoint fibers in arbitrary active coordinates

Use a coordinate embedding `e : Fin z ↪ σ` (in particular `Gate.slots J`) to
project actual endpoint fibers into the cut. `BareRankGlue` already transports a
single common relation along an enumeration of the image slots, maps coefficients
into `ℝ`, and restricts along `f.trans e` for any `f : Fin (j+1) ↪ Fin z`.
Here we connect those set-level results to **the finite sample actually passed to
`cut_at`**, including further masks, arbitrary witnesses, and coincident positions.
-/

namespace Erdos1083.WitnessCut14

universe u v w

open Finset MvPolynomial HamCut.Partition

noncomputable section

variable {σ ι α : Type*} {z j D : ℕ}

/-- A specialized `RQE.Semialgebraic.allCoordinateRelations` certificate: the polynomial is over
`K` and on the actual image of the whole ambient fiber. The same degree bound is
used for every set of coordinates. No countability assumption on `K` is needed. -/
abbrev FiberRelations (K : Subfield ℝ) (S : Set (σ → ℝ)) (D : ℕ) : Prop :=
  ∀ I : Finset σ, interior (RealRank.project ((↑) : I → σ) S) = ∅ →
    ∃ p : MvPolynomial I K, p ≠ 0 ∧ p.totalDegree ≤ D ∧
      ∀ u ∈ RealRank.project ((↑) : I → σ) S, eval₂ K.subtype u p = 0

/-- The finite-sample version of the original projected-set certificate. The sample
need not be the whole projection. -/
theorem wallDep_of_subset_project {S : Set (σ → ℝ)} {P : Finset (Point z)}
    (e : Fin z ↪ σ) (h : BareRankGlue.WallDep S j D) (hP : ↑P ⊆ RealRank.project e S) :
    Trace.WallDep P j D := h.of_subset_project e hP

/-- Convert an actual bounded relation over each inactive coordinate subset into a
real vanisher in the requested `j+1` slots. The degree budget is unchanged.
`hlow` is definitionally `¬ RQE.RankGE Q (j+1) a` when `S = RQE.fiberSet Q a`. -/
theorem wallDep_of_relations {K : Subfield ℝ} {S : Set (σ → ℝ)} {P : Finset (Point z)}
    (e : Fin z ↪ σ) (hlow : ¬ BareRankGlue.HasOpen S (j+1)) (hr : FiberRelations K S D)
    (hP : ↑P ⊆ RealRank.project e S) : Trace.WallDep P j D :=
  wallDep_of_subset_project e (BareRankGlue.wallDep_of_not_hasOpen hlow le_rfl
    (BareRankGlue.relations_of_finsets (F := K) hr)) hP

open Classical in
/-- Only membership of assigned points in the appropriate projected fiber is used.
For `e = Gate.slots J`, `p = Gate.π J ∘ w`, the lift is `⟨w i, hw i hi, rfl⟩`. -/
theorem endpoint_subset_project {S : α → Set (σ → ℝ)} {E : Finset ι} {v : ι → α}
    {p : ι → Point z} (e : Fin z ↪ σ) (hw : ∀ i ∈ E, p i ∈ RealRank.project e (S (v i)))
    (a : α) : ↑((E.filter fun i ↦ v i = a).image p) ⊆ RealRank.project e (S a) := by
  intro y hy
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hy
  exact (mem_filter.mp hi).2 ▸ hw i (mem_filter.mp hi).1

open Classical in
/-- Active-coordinate form for a fixed endpoint and the actual ambient witness `w i`.
The bound on the dimension of the *fiber*, not of the finite sample, rules out an
open `j+1`-slot image. This also works if the ambient support has several maximal
active projections, and no condition on the witnesses over any other label is needed. -/
theorem Gate.endpoint_wallDep [Fintype σ] {K : Subfield ℝ} {S : Set (σ → ℝ)}
    (J : Finset σ) {E : Finset ι} {w : ι → σ → ℝ} {v : ι → α} {a : α}
    (hd : RealRank.dim S ≤ j) (hr : FiberRelations K S D)
    (hw : ∀ i ∈ E, v i = a → w i ∈ S) :
    Trace.WallDep ((E.filter fun i ↦ v i = a).image (Gate.π J ∘ w)) j D := by
  apply wallDep_of_relations (Gate.slots J) (fun ho ↦ (Nat.not_succ_le_self j) (ho.le_dim.trans hd)) hr
  intro x hx
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
  exact ⟨w i, hw i (mem_filter.mp hi).1 (mem_filter.mp hi).2, rfl⟩

open Classical in
/-- One constant before *all* endpoint data, including coefficient subfields which
may depend on each label. Gives the entire `hTx` or `hTy` input to `cut_at`. -/
theorem exists_endpoint_tracePower (z j D : ℕ) :
    ∃ C : ℕ, ∀ {σ : Type u} {ι : Type v} {α : Type w} (e : Fin z ↪ σ) (A : Finset α) (S : α → Set (σ → ℝ))
      (K : α → Subfield ℝ) (E : Finset ι) (v : ι → α) (p : ι → Point z),
      (∀ a ∈ A, ¬ BareRankGlue.HasOpen (S a) (j+1)) →
      (∀ a ∈ A, FiberRelations (K a) (S a) D) →
      (∀ i ∈ E, p i ∈ RealRank.project e (S (v i))) →
      ∀ a ∈ A, TracePower ((E.filter fun i ↦ v i = a).image p) j C := by
  obtain ⟨C, hC⟩ := exists_tracePower z j D
  exact ⟨C, fun {_} {_} {_} e _ _ _ _ _ _ hl hr hw a ha ↦ hC _ <|
    wallDep_of_relations e (hl a ha) (hr a ha) (endpoint_subset_project e hw a)⟩

end
end Erdos1083.WitnessCut14
