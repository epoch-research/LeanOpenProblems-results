import Submission.Proof.Work.BareNormalize
import Submission.Proof.Work.BareRankGlue

/-! # The signed-swap chart in real rank-trace coordinates

`BareRankGlue.Trace` takes matrix entries indexed by pairs. `BareNormalize.Fiber` takes a
curried matrix. Only currying is needed: the witness vector is unchanged, and the wall
condition stays on the original uncurried point. No hypotheses on the wall are required.
-/

namespace Erdos1083.BareTraceAdapter
open BareNormalize
open scoped Matrix

variable {ι : Type*}

/-- Both wedges take the displacement first. In the second monomial only the two scalar
factors change order; no transpose or minus sign is needed. -/
theorem uncurry_wedge (l t : ι → ℝ) :
    Function.uncurry (BareWitness.wedge l t) = SkewWall.wedge l t := by
  funext ⟨i, j⟩
  change l i * t j - t i * l j = l i * t j - l j * t i
  rw [mul_comm (t i) (l j)]

theorem curry_eq_wedge_iff (m : ι × ι → ℝ) (l t : ι → ℝ) :
    (fun i j => m (i, j)) = BareWitness.wedge l t ↔ m = SkewWall.wedge l t := by
  rw [← uncurry_wedge]
  exact ⟨fun h => congrArg Function.uncurry h, fun h => congrArg Function.curry h⟩

theorem mem_simpleCone_iff (m : ι × ι → ℝ) :
    m ∈ BareRankGlue.simpleCone ι ↔ BareWitness.Simple (fun i j => m (i, j)) := by
  constructor
  · rintro ⟨a, b, h⟩
    exact ⟨a, b, (curry_eq_wedge_iff m a b).mpr h⟩
  · rintro ⟨a, b, h⟩
    exact ⟨a, b, (curry_eq_wedge_iff m a b).mp h⟩

variable [Fintype ι]

/-- Exact trace membership at *any* label, live or not. -/
theorem mem_trace_iff (W : Set (ι × ι → ℝ)) (q : ι ⊕ ι → ℝ) (m : ι × ι → ℝ) :
    m ∈ BareRankGlue.Trace W (q ∘ Sum.inl) (q ∘ Sum.inr) ↔
      m ∈ W ∧ Fiber q (fun i j => m (i, j)) := by
  constructor
  · rintro ⟨hm, t, ht, h⟩
    exact ⟨hm, t, ht, (curry_eq_wedge_iff m _ t).mpr h⟩
  · rintro ⟨hm, t, ht, h⟩
    exact ⟨hm, t, ht, (curry_eq_wedge_iff m _ t).mp h⟩

theorem trace_eq (W : Set (ι × ι → ℝ)) (q : ι ⊕ ι → ℝ) :
    BareRankGlue.Trace W (q ∘ Sum.inl) (q ∘ Sum.inr) =
      W ∩ {m | Fiber q (fun i j => m (i, j))} := Set.ext (mem_trace_iff W q)

/-- Every fiber witness is already in the simple cone, including at the root wall. -/
theorem fiber_iff_mem_root_trace (q : ι ⊕ ι → ℝ) (m : ι × ι → ℝ) :
    Fiber q (fun i j => m (i, j)) ↔
      m ∈ BareRankGlue.Trace (BareRankGlue.simpleCone ι) (q ∘ Sum.inl) (q ∘ Sum.inr) := by
  rw [mem_trace_iff, mem_simpleCone_iff]
  refine ⟨fun h => ⟨?_, h⟩, And.right⟩
  obtain ⟨t, _, ht⟩ := h
  exact ⟨_, t, ht⟩

variable [DecidableEq ι] {v w : ι → ℝ}

/-- A live null endpoint satisfies the rank certificate's own normalization predicate,
using its left unit-coordinate alternative. -/
theorem marker_normalized (c : Chart ι) (hn : v ⬝ᵥ v = w ⬝ᵥ w) (hd : diff c v w ≠ 0) :
    BareRankGlue.Normalized (marker c v w ∘ Sum.inl) (marker c v w ∘ Sum.inr) := by
  obtain ⟨hl, ho, i, hi⟩ := normalized c hn hd
  exact ⟨hl, ho, i, Or.inl hi⟩

theorem marker_normalized_iff (c : Chart ι) (hn : v ⬝ᵥ v = w ⬝ᵥ w) :
    BareRankGlue.Normalized (marker c v w ∘ Sum.inl) (marker c v w ∘ Sum.inr) ↔
      diff c v w ≠ 0 := by
  refine ⟨fun h e => h.1 ?_, marker_normalized c hn⟩
  change scale (diff c v w) • diff c v w = 0
  rw [e, smul_zero]

/-- The uncurried rank trace at a live marker is exactly the simple-matrix test on the wall. -/
theorem mem_trace_marker_iff (W : Set (ι × ι → ℝ)) (c : Chart ι)
    (hn : v ⬝ᵥ v = w ⬝ᵥ w) (hd : diff c v w ≠ 0) (m : ι × ι → ℝ) :
    m ∈ BareRankGlue.Trace W (leftVec c v w) (sumVec c v w) ↔
      m ∈ W ∧ BareWitness.Simple (fun i j => m (i, j)) ∧
        BareWitness.Test (fun i j => m (i, j)) v (twisted c w) :=
  (mem_trace_iff W (marker c v w) m).trans (and_congr_right fun _ => fiber_iff c hn hd _)

/-- Apply the peer's open-projection test to the actual chart fiber without an image or
closure operation; also valid for threshold zero and for the empty wall. -/
theorem marker_mem_highLabelsAt_iff (W : Set (ι × ι → ℝ)) (k : ℕ) (c : Chart ι)
    (hn : v ⬝ᵥ v = w ⬝ᵥ w) (hd : diff c v w ≠ 0) :
    marker c v w ∈ BareRankGlue.highLabelsAt W k ↔
      BareRankGlue.HasOpen (W ∩ {m | Fiber (marker c v w) (fun i j => m (i, j))}) k := by
  let q := marker c v w
  change (BareRankGlue.Normalized (q ∘ Sum.inl) (q ∘ Sum.inr) ∧
    BareRankGlue.HasOpen (BareRankGlue.Trace W (q ∘ Sum.inl) (q ∘ Sum.inr)) k) ↔ _
  rw [and_iff_right (marker_normalized c hn hd), trace_eq]

end Erdos1083.BareTraceAdapter
