import Submission.HNLocal.TraceChord
import Submission.HNLocal.TraceStrong

namespace HNLocal
open Set MeasureTheory Filter Metric Complex
open scoped ENNReal Topology
namespace Trace

/-- One color cannot occur eventually along two unrelated sequences of centers at
nominally adjacent slots on a positive angular set. A compact subset of a common tail
is transported by the *actual* unit-chord correction. -/
theorem no_common_tail {S : Set ℂ} (hS : MeasurableSet S) (hind : Independent S)
    {p : ℂ} {x y : ℕ → ℂ} (hx : Tendsto x atTop (𝓝 p)) (hy : Tendsto y atTop (𝓝 p)) :
    ∀ᵐ t : ℝ, ¬ ((∀ᶠ n in atTop, x n + phase t ∈ S) ∧ (∀ᶠ n in atTop, y n + phase (t + step) ∈ S)) := by
  have hd : Tendsto (fun n => x n - y n) atTop (𝓝 0) := by simpa using hx.sub hy
  have h (N : ℕ) : ∀ᵐ t : ℝ, ¬ ∀ n ≥ N, x n + phase t ∈ S ∧ y n + phase (t+step) ∈ S := by
    let W := {t : ℝ | ∀ n ≥ N, x n + phase t ∈ S ∧ y n + phase (t+step) ∈ S}
    have hW : MeasurableSet W := by
      simp only [W, ofPred_forall]; apply MeasurableSet.iInter; intro n
      apply MeasurableSet.iInter; intro _
      exact (hS.preimage (by fun_prop : Measurable (fun t => x n + phase t))).inter
        (hS.preimage (by fun_prop : Measurable (fun t => y n + phase (t+step))))
    suffices hz : volume W = 0 by simpa only [ae_iff,not_not,W] using hz
    by_contra hbad
    obtain ⟨K,hKW,hK,hpos⟩ := hW.exists_lt_isCompact (pos_iff_ne_zero.mpr hbad)
    have hnear : ∀ᶠ n in atTop, ‖x n-y n‖ ≤ 1 := by
      filter_upwards [hd (ball_mem_nhds (0:ℂ) (by norm_num : 0 < (1:ℝ)))] with n hn
      exact (show ‖x n - y n‖ < 1 by simpa only [mem_preimage, mem_ball, dist_zero_right] using hn).le
    obtain ⟨n,hn,hsmall,hov⟩ := ((eventually_ge_atTop N).and (hnear.and (hd.eventually (eventually_chord_overlap hK hpos)))).exists
    obtain ⟨t,ht,hc⟩ := nonempty_of_measure_ne_zero hov.ne'
    exact hind _ ((hKW ht) n hn).1 _ ((hKW hc) n hn).2 (chordMap_distance _ _ hsmall t)
  filter_upwards [ae_all_iff.2 h] with t ht ⟨h1,h2⟩
  obtain ⟨N,hN⟩ := eventually_atTop.1 (h1.and h2)
  exact ht N hN

private theorem exposure_sparse {C : Ink → Set ℂ} {p : ℂ} {s : Finset Ink} {i : Ink}
    (hs : s.card ≤ 2) (hi : i ∈ s) (hv : ∀ j ∈ s, j ≠ i → Active C p j) :
    ∃ T : {T : Finset Ink // Sparse C p T}, ∀ j ∈ s, j ∉ T.val → j = i := by
  classical
  by_cases h : ∃ j ∈ s, j ≠ i
  · obtain ⟨j,hj,hji⟩ := h
    have hsub : {i,j} ⊆ s := by
      intro k hk; simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl <;> assumption
    have he := Finset.eq_of_subset_of_card_le hsub (by simpa [Ne.symm hji] using hs)
    refine ⟨⟨{j}, sparse_singleton (hv j hj hji)⟩,?_⟩
    intro k hk hnk; rw [← he] at hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    exact hk.resolve_right (by simpa only [Finset.mem_singleton] using hnk)
  · exact ⟨⟨∅,sparse_empty C p⟩,fun j hj _ => by_contra fun hji => h ⟨j,hj,hji⟩⟩

end Trace
open Trace

theorem trace_expose {C : Ink → Set ℂ} (hC : Core C) (hno : ∀ p, NoAlt (lists C p)) (p : ℂ) :
    ∀ᵐ t : ℝ, ∀ i, Expose (lists C p) (Active C p) t i → ¬Expose (lists C p) (Active C p) (t+step) i := by
  classical
  let Ts := {T : Finset Ink // Sparse C p T}
  choose x hx ha using fun T : Ts => actual_roots hC T.property
  have ha0 := ae_all_iff.2 ha
  have hn : ∀ᵐ t : ℝ, ∀ T U : Ts, ∀ i : Ink, ¬ ((∀ᶠ n in atTop, x T n + phase t ∈ C i) ∧
        (∀ᶠ n in atTop, x U n + phase (t+step) ∈ C i)) :=
    ae_all_iff.mpr fun T => ae_all_iff.mpr fun U => ae_all_iff.mpr fun i =>
      no_common_tail (hC.meas i) (hC.indep i) (hx T) (hx U)
  have hlist := trace_lists hC hno p
  have hshift := (measurePreserving_add_right (volume : Measure ℝ) step).quasiMeasurePreserving
  filter_upwards [ha0, hshift.ae ha0, hlist, hshift.ae hlist, hn] with t h0 h1 hc0 hc1 ht i e0 e1
  obtain ⟨T,hT⟩ := Trace.exposure_sparse hc0.2 e0.1 e0.2
  obtain ⟨U,hU⟩ := Trace.exposure_sparse hc1.2 e1.1 e1.2
  apply ht T U i
  exact ⟨(h0 T).mono (fun n ⟨j,hj,ho,hm⟩ => hT j hj ho ▸ hm),
    (h1 U).mono (fun n ⟨j,hj,ho,hm⟩ => hU j hj ho ▸ hm)⟩

end HNLocal
