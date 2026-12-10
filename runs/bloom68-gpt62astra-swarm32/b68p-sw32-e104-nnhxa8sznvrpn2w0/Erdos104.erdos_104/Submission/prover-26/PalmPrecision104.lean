import Submission.PalmRegular104

/-! # All positive precisions on the same physical sample

The signed limits are independent of the error requested later. Fix the sample first;
then obtain the common finite buffer for any positive real precision **pointwise**.
This avoids an uncountable intersection of conull events.
-/

namespace Erdos104.PalmTrace
open ParallelDrift OrbitWindow RawRank Filter MeasureTheory Topology

/-- Finite simultaneous clocks with both signed limits give a regularity buffer for
*every* positive real error, not only for a preselected countable sequence. -/
theorem exists_regular_of_limits {α J : Type*} [Finite J] [MeasurableSpace α] {π : Measure α}
    {E : α ≃ᵐ α} {φ : J → α → ℝ} {u : α} (hc : ∀ j, Limits π E (φ j) u) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℕ, u ∈ MarkClock.regularSet π E φ ε T := by
  classical
  let _ := Fintype.ofFinite J
  choose B hB using (fun j => MarkClock.exists_buffer hε (hc j atTop (by simp)) (hc j atBot (by simp)))
  refine ⟨∑ j, B j, fun j n => (hB j n).trans ?_⟩
  gcongr
  exact Finset.single_le_sum (f := B) (fun k _ => Nat.zero_le (B k)) (Finset.mem_univ j)

/-- Simultaneous version of `ae_kept_regular`. The precision, orbit and time may all
be picked *after* the area sample and actual permutation. At *every* signed time on a
kept orbit some buffer works; whenever a prescribed Palm buffer `T` passes there,
`RegularAt` has the actual `Tracks` and `SignedFrequency` with length `T/ε`. -/
theorem ae_kept_regular_all {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {D : Ω → Raw} {τ : Cell → Ω → Ω}
    {E : (Ω × Fin 3) ≃ᵐ (Ω × Fin 3)} {π : Measure (Ω × Fin 3)} [IsFiniteMeasure π]
    {φ : Fin 2 → Ω × Fin 3 → ℝ} {U : Set (Ω × Fin 3)} {rot : (Ω × Fin 3) → Ω × Fin 3}
    (C : MarkClock.Core π E U rot) {N : ℕ} (hN : 2 ≤ N)
    (hU : ∀ u ∈ U, RankParallel.Cut N (fun i => (D u.1).rate (0,i)))
    (hE : MeasurePreserving E π π) (hi : ∀ j, Integrable (φ j) π)
    (hπ : ae π = ae (DiscretePalm.palm μ (fun _ : Fin 3 => {ω | 0 ∈ (D ω).active})))
    (hA : MeasurableSet {ω | 0 ∈ (D ω).active}) (hτ : ∀ q, MeasurePreserving (τ q) μ μ)
    (hr : ∀ q, ∀ᵐ ω ∂μ, Rebase (D (τ q ω)) (D ω) q)
    (htr : ∀ᵐ ω ∂μ, ∀ e : Equiv.Perm (Live (D ω)), MatchesRaw (D ω) e →
      Trace e E.toEquiv (rootAt τ ω) φ) :
    ∀ᵐ ω ∂μ, ∀ e : Equiv.Perm (Live (D ω)), MatchesRaw (D ω) e → ∀ i : Orbit e,
      rootAt τ ω i.out ∈ C.kept → ∀ a : ℤ,
        let u := rootAt τ ω (clock e i a)
        let v := (D ω).rate i.out.val
        let fr := MarkClock.slope π E (C.marked.indicator 1) (rootAt τ ω i.out)
        let P := markedTime e (rootAt τ ω) C.marked i
        (∀ l ∈ ({atTop,atBot} : Set (Filter ℤ)), Tendsto (fun n : ℤ => (countFrom P a n : ℝ) / (n:ℝ)) l (𝓝 fr)) ∧
        ∀ ε : ℝ, 0 < ε → (∃ T, u ∈ MarkClock.regularSet π E (MarkClock.clocks C φ) ε T) ∧
          ∀ T, u ∈ MarkClock.regularSet π E (MarkClock.clocks C φ) ε T →
            ‖direction v‖ = 1 ∧ 1/(N:ℝ)^2 ≤ scaledSpeed N v ∧ scaledSpeed N v ≤ 1 ∧ C.threshold ≤ fr ∧
            RegularAt (fun k => pos N (clock e i k)) P a (direction v) (scaledSpeed N v) fr ε ((T:ℝ)/ε) := by
  have hmi : Integrable (C.marked.indicator (1 : Ω × Fin 3 → ℝ)) π := (integrable_const (1 : ℝ)).indicator C.marked_meas
  have hli (j : Option (Fin 2)) := ae_limits hE (f := MarkClock.clocks C φ j) (by cases j with
    | none => exact hmi
    | some k => exact hi k)
  have hall := ae_all_live hπ hA hτ hr ((ae_all_iff.mpr hli).and C.frequency_lower)
  filter_upwards [htr,hall,ae_all_iff.mpr hr] with ω ht hclock hcov e he i hk a
  let H := ht e he
  have hv (t : Live (D ω)) := (D ω).rate_eq (H.drifts he t (fun j => (hclock t).1 (some j)))
  have hlim := (hclock (clock e i a)).1
  have hf := (hclock (clock e i a)).2 ((H.kept_clock C i a).2 hk)
  refine ⟨H.countFrom_limits _ i a (hlim none),fun ε hε => ⟨exists_regular_of_limits hlim hε,fun T hreg => ?_⟩⟩
  rw [hv i.out]
  exact H.regularAt C i a hε hN hreg (hlim none) hf (speed_on_cut hU hcov hv)

end Erdos104.PalmTrace
