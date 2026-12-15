import Submission.Maynard.LimitGeometry
import Submission.Maynard.Admissible
import Submission.Maynard.MovingGaps
import Submission.GPY.SmallGaps

/-!
# Pintz's initial-interval deduction from a uniform strong tuple input

The input `UniformConsecutiveTuple` is an explicitly stated proposition, NOT
an axiom or a proved theorem in this project.  It is the qualitative portion
of the logarithmically uniform, *consecutive* prime-tuple statement used by
Pintz.  Ordinary fixed-tuple DHL(k,2) does not have these quantifiers.

Assuming this input, we prove every step of the deduction to an initial
interval in the exact `log n` normalization.  The proof chooses wheel-rounded
moving tuples at each scale, uses a finite pigeonhole extraction of the pair,
and then applies the closed-set argument in `LimitGeometry`.
-/

open Filter Real Finset Set
open scoped Topology

namespace Maynard.PintzReduction

open Maynard.LimitGeometry Maynard.Admissible Maynard.MovingGaps

/-- Qualitative uniform strong tuple property at logarithmic width `η`.
For all sufficiently large `X`, it works for *every* admissible `k`-set of
shifts in `[0,η log X]` simultaneously.  The selected primes are required
to be consecutive, including against all primes outside the tuple. -/
def UniformConsecutiveTuple (k : ℕ) (η : ℝ) : Prop :=
  ∀ᶠ X : ℕ in atTop, ∀ H : Finset ℕ,
    H.card = k → GPY.SelbergBridge.Admissible H →
    (∀ h ∈ H, (h : ℝ) ≤ η * Real.log (X : ℝ)) →
    ∃ n h₁ h₂ : ℕ, X ≤ n ∧ n ≤ 2 * X ∧ h₁ ∈ H ∧ h₂ ∈ H ∧ h₁ < h₂ ∧
      (n + h₁).Prime ∧ (n + h₂).Prime ∧
      ∀ r : ℕ, n + h₁ < r → r < n + h₂ → ¬ r.Prime

/-- Each fixed wheel-rounded logarithmic shift is eventually smaller than
its dyadic scale. -/
theorem eventually_rounded_le_scale (k : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    ∀ᶠ X : ℕ in atTop, roundedShift k x X ≤ X := by
  let a : ℝ := x + 1
  have ha : 0 < a := by dsimp [a]; linarith
  filter_upwards [GPY.Bridge.eventually_window_le a ha] with X hwindow
  have hle : (roundedShift k x X : ℝ) ≤ a * Real.log (X : ℝ) := by
    calc
      _ ≤ x * Real.log (X : ℝ) := roundedShift_le k x hx X
      _ ≤ a * Real.log (X : ℝ) :=
        mul_le_mul_of_nonneg_right (by dsimp [a]; linarith) (Real.log_natCast_nonneg X)
  have hf : roundedShift k x X ≤ GPY.Bridge.window a X := by
    exact Nat.le_floor hle
  exact hf.trans hwindow

/-- The uniform strong tuple input yields the finite-difference property for
the *actual* prime-gap limit set, on any positive interval no longer than
its permitted window. -/
theorem local_differences_of_uniform_consecutive {k : ℕ} {η a : ℝ}
    (ha : 0 < a) (haη : a ≤ η)
    (hstrong : UniformConsecutiveTuple k η) :
    LocalDifferenceProperty Erdos5.limitPointSet a k := by
  classical
  intro T hcard hT
  let β : Fin k → ℝ := T.orderEmbOfFin hcard
  have hβmem (i : Fin k) : β i ∈ T := Finset.orderEmbOfFin_mem T hcard i
  have hβ0 (i : Fin k) : 0 ≤ β i := (hT (β i) (hβmem i)).1
  have hβa (i : Fin k) : β i ≤ a := (hT (β i) (hβmem i)).2
  have hβ : StrictMono β := (T.orderEmbOfFin hcard).strictMono
  let s : Fin k → ℕ → ℕ := fun i X => roundedShift k (β i) X
  have hmono : ∀ᶠ X : ℕ in atTop, StrictMono (fun i : Fin k => s i X) :=
    eventually_roundedShift_strictMono β hβ0 hβ
  have htuple := eventually_rounded_tuple β hβ0 hβa hβ
  have hevent : ∀ᶠ X : ℕ in atTop,
      ∃ i j : Fin k, i < j ∧ ∃ n : ℕ,
        X ≤ n ∧ n ≤ 2 * X ∧ s i X < s j X ∧
        (n + s i X).Prime ∧ (n + s j X).Prime ∧
        ∀ r : ℕ, n + s i X < r → r < n + s j X → ¬ r.Prime := by
    filter_upwards [hstrong, htuple, hmono] with X hs ht hm
    let H := Finset.univ.image (fun i : Fin k => s i X)
    have ht' : H.card = k ∧ GPY.SelbergBridge.Admissible H ∧
        ∀ h ∈ H, (h : ℝ) ≤ a * Real.log (X : ℝ) := ht
    have hη : ∀ h ∈ H, (h : ℝ) ≤ η * Real.log (X : ℝ) := by
      intro h hh
      exact (ht'.2.2 h hh).trans
        (mul_le_mul_of_nonneg_right haη (Real.log_natCast_nonneg X))
    obtain ⟨n, h₁, h₂, hnlow, hnhigh, hh₁, hh₂, hlt, hp, hq, hvoid⟩ :=
      hs H ht'.1 ht'.2.1 hη
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hh₁
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hh₂
    have hij : i < j := by
      apply (hm.lt_iff_lt).1
      simpa [hi, hj] using hlt
    refine ⟨i, j, hij, n, hnlow, hnhigh, ?_, ?_, ?_, ?_⟩
    · simpa [hi, hj] using hlt
    · simpa [hi] using hp
    · simpa [hj] using hq
    · simpa [hi, hj] using hvoid
  have hfreq : ∃ᶠ X : ℕ in atTop,
      ∃ ij : Fin k × Fin k, ij.1 < ij.2 ∧ ∃ n : ℕ,
        X ≤ n ∧ n ≤ 2 * X ∧ s ij.1 X < s ij.2 X ∧
        (n + s ij.1 X).Prime ∧ (n + s ij.2 X).Prime ∧
        ∀ r : ℕ, n + s ij.1 X < r → r < n + s ij.2 X → ¬ r.Prime := by
    apply hevent.frequently.mono
    intro X hX
    obtain ⟨i, j, hij, hn⟩ := hX
    exact ⟨(i, j), hij, hn⟩
  obtain ⟨ij, hijfreq⟩ := Filter.frequently_exists.1 hfreq
  obtain ⟨X₀, hX₀⟩ := hijfreq.exists
  have hij : ij.1 < ij.2 := hX₀.1
  have hfreqpair : ∃ᶠ X : ℕ in atTop, ∃ n : ℕ,
      X ≤ n ∧ n ≤ 2 * X ∧ s ij.1 X < s ij.2 X ∧
      (n + s ij.1 X).Prime ∧ (n + s ij.2 X).Prime ∧
      ∀ r : ℕ, n + s ij.1 X < r → r < n + s ij.2 X → ¬ r.Prime :=
    hijfreq.mono (fun X h => h.2)
  have hlim₁ : Tendsto (fun X : ℕ => (s ij.1 X : ℝ) / Real.log (X : ℝ))
      atTop (𝓝 (β ij.1)) := tendsto_roundedShift_ratio k (β ij.1) (hβ0 ij.1)
  have hlim₂ : Tendsto (fun X : ℕ => (s ij.2 X : ℝ) / Real.log (X : ℝ))
      atTop (𝓝 (β ij.2)) := tendsto_roundedShift_ratio k (β ij.2) (hβ0 ij.2)
  have hsize : ∀ᶠ X : ℕ in atTop, s ij.1 X ≤ X :=
    eventually_rounded_le_scale k (β ij.1) (hβ0 ij.1)
  have hcluster := cluster_of_moving_endpoints hlim₁ hlim₂ hsize hfreqpair
  exact ⟨β ij.1, hβmem ij.1, β ij.2, hβmem ij.2, hβ hij, hcluster⟩

/-- The existing unconditional GPY theorem establishes the zero cluster
point without using either admitted declaration of the specification. -/
theorem zero_mem_limitPointSet : (0 : ℝ) ∈ Erdos5.limitPointSet := by
  obtain ⟨n, hn, hlim⟩ := GPY.SmallGaps.zero_subsequence
  change MapClusterPt (0 : ℝ) atTop Erdos5.normalizedGap
  apply MapClusterPt.of_comp hn.tendsto_atTop
  simpa only [Function.comp_def] using hlim.mapClusterPt

/-- The exact conditional reduction to Pintz's interval.  This is not an
unconditional proof: `hstrong` is the currently unproved analytic input. -/
theorem initial_interval_of_uniform_consecutive {k : ℕ} {η : ℝ}
    (hη : 0 < η) (hstrong : UniformConsecutiveTuple k η) :
    ∃ c : ℝ, 0 < c ∧ Set.Icc 0 c ⊆ Erdos5.limitPointSet := by
  have ha : 0 < η / 2 := by linarith
  have hprop := local_differences_of_uniform_consecutive ha (show η / 2 ≤ η by linarith) hstrong
  exact initial_interval_of_local_differences Erdos5.limitPointSet
    isClosed_setOfPred_clusterPt zero_mem_limitPointSet ha hprop

/-- The same conditional result written as the actual strictly increasing
subsequence conclusion of the specification, for every `C` in the interval. -/
theorem initial_subsequences_of_uniform_consecutive {k : ℕ} {η : ℝ}
    (hη : 0 < η) (hstrong : UniformConsecutiveTuple k η) :
    ∃ c : ℝ, 0 < c ∧ ∀ C : ℝ, 0 ≤ C → C ≤ c →
      ∃ n : ℕ → ℕ, StrictMono n ∧
        Tendsto (fun i => Erdos5.normalizedGap (n i)) atTop (𝓝 C) := by
  obtain ⟨c, hc, hset⟩ := initial_interval_of_uniform_consecutive hη hstrong
  refine ⟨c, hc, ?_⟩
  intro C hC hCc
  have hcluster : MapClusterPt C atTop Erdos5.normalizedGap := hset ⟨hC, hCc⟩
  obtain ⟨n, hn, hlim⟩ := hcluster.tendsto_subseq
  exact ⟨n, hn, by simpa only [Function.comp_def] using hlim⟩

#print axioms eventually_rounded_le_scale
#print axioms local_differences_of_uniform_consecutive
#print axioms zero_mem_limitPointSet
#print axioms initial_interval_of_uniform_consecutive
#print axioms initial_subsequences_of_uniform_consecutive

end Maynard.PintzReduction
