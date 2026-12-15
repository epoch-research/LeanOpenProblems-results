import Submission.SynchronizedGaps.Dominating

/-!
# A synchronized initial interval for moving consecutive prime gaps

For a fixed finite family of scale functions eventually dominating the
base tower, consider the limits, normalized by the logarithm of the base
tower, of positive raw gaps which occur simultaneously at all those scales.
The occurrence witnesses are actual globally consecutive primes.

This joint limit set is closed, contains zero, and has a local finite-
difference property.  Therefore it contains a positive initial interval.
The interval and successful parameters can depend on the fixed scale family.
No extension to arbitrary normalized targets is asserted.
-/

open Filter Finset Set Real
open scoped Topology
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

namespace SynchronizedGaps

open Maynard.PrimeDifferenceLimits Maynard.SmoothDilates
open Maynard.GridGeometry Maynard.LimitGeometry Maynard.SixthConsecutive

/-- Base-log-normalized raw gaps realized at all of the given scales,
with tower parameter at least `T`. -/
def jointValues {r : ℕ} (f : Fin r → ℕ → ℕ) (T : ℕ) : Set ℝ :=
  {x | ∃ t : ℕ, T ≤ t ∧ ∃ d : ℕ, 0 < d ∧
    x = (d : ℝ) / Real.log (tower t : ℝ) ∧
    ∀ s : Fin r, GapAt (f s t) d}

/-- The full finite joint limit set, including its topological closure. -/
def jointSet {r : ℕ} (f : Fin r → ℕ → ℕ) : Set ℝ :=
  ⋂ T : ℕ, closure (jointValues f T)

theorem isClosed_jointSet {r : ℕ} (f : Fin r → ℕ → ℕ) : IsClosed (jointSet f) := by
  exact isClosed_iInter (fun _ => isClosed_closure)

/-- The definition of joint limits is precisely an arbitrary-accuracy,
cofinal simultaneous-occurrence assertion. -/
theorem jointSet_approx {r : ℕ} (f : Fin r → ℕ → ℕ) {C : ℝ}
    (hC : C ∈ jointSet f) (ε : ℝ) (hε : 0 < ε) (T : ℕ) :
    ∃ t : ℕ, T ≤ t ∧ ∃ d : ℕ, 0 < d ∧
      |(d : ℝ) / Real.log (tower t : ℝ) - C| < ε ∧
      ∀ s : Fin r, GapAt (f s t) d := by
  have hc : C ∈ closure (jointValues f T) := (Set.mem_iInter.mp hC) T
  obtain ⟨x, ⟨t, ht, d, hd, hx, hgap⟩, hdist⟩ :=
    (Metric.mem_closure_iff.mp hc) ε hε
  refine ⟨t, ht, d, hd, ?_, hgap⟩
  rw [Real.dist_eq, abs_sub_comm] at hdist
  simpa only [hx] using hdist

/-- Zero is joint, obtained from an actual fixed raw gap recurring at all
chosen scales on cofinally many common parameters. -/
theorem zero_mem_jointSet {r : ℕ} (f : Fin r → ℕ → ℕ) (hdom : ∀ᶠ t : ℕ in atTop, ∀ s, tower t ≤ f s t) :
    (0 : ℝ) ∈ jointSet f := by
  have hf : ∀ s, Tendsto (f s) atTop atTop := dominating_scales_tendsto f hdom
  obtain ⟨B, hB, hs⟩ := synchronized_raw_gaps_syndetic f hf
  obtain ⟨d, _, _, hd, hfreq⟩ := hs 0
  obtain ⟨u, hu, huProp⟩ := Filter.extraction_of_frequently_atTop hfreq
  have hlog : Tendsto (fun n : ℕ => Real.log (tower (u n) : ℝ)) atTop atTop := by
    have h1 : Tendsto (fun n : ℕ => (tower (u n) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_tower.comp hu.tendsto_atTop)
    exact Real.tendsto_log_atTop.comp h1
  have hlim : Tendsto (fun n : ℕ => (d : ℝ) / Real.log (tower (u n) : ℝ))
      atTop (𝓝 0) := hlog.const_div_atTop (d : ℝ)
  apply Set.mem_iInter.mpr
  intro T
  apply isClosed_closure.mem_of_tendsto hlim
  filter_upwards [hu.tendsto_atTop.eventually_ge_atTop T] with n hn
  apply subset_closure
  exact ⟨u n, hn, d, hd, rfl, huProp n⟩

/-- Every sufficiently large factorial-grid tuple in the short window has
some nonzero difference in the common-scale joint limit set. -/
theorem joint_grid_property {r : ℕ} (f : Fin r → ℕ → ℕ) (hdom : ∀ᶠ t : ℕ in atTop, ∀ s, tower t ≤ f s t) :
    GridDifferenceProperty (jointSet f) (tupleSize r) sixthWindow := by
  apply Filter.Eventually.of_forall
  intro b a ha hdiv hgrid
  have h395 : ∀ i, Nat.factorial 395 ∣ a i := by
    intro i
    exact (Nat.factorial_dvd_factorial (le_max_left 395 (budget 395 r))).trans (hdiv i)
  obtain ⟨i, j, hij, hfreq⟩ :=
    dominating_grid_simultaneous a ha h395 b hgrid f hdom (budget_le_tupleSize r)
  refine ⟨i, j, hij, ?_⟩
  have hdpos : 0 < a j - a i := Nat.sub_pos_of_lt (ha hij)
  have heq : ((a j : ℝ) - (a i : ℝ)) * gridStep b =
      ((a j - a i : ℕ) : ℝ) * gridStep b := by
    rw [Nat.cast_sub (ha hij).le]
  rw [heq]
  apply Set.mem_iInter.mpr
  intro T
  obtain ⟨t, ht, hgood⟩ := Filter.frequently_atTop.mp hfreq (max T b)
  have hT : T ≤ t := (le_max_left _ _).trans ht
  have hb : b ≤ t := (le_max_right _ _).trans ht
  apply subset_closure
  refine ⟨t, hT, (a j - a i) * twoDilate b (tower t),
    Nat.mul_pos hdpos (twoDilate_pos b (tower t)), ?_, hgood⟩
  rw [Nat.cast_mul, mul_div_assoc, twoDilate_tower_ratio hb]

/-- For each finite dominating family, a positive interval of *base-log targets*
is jointly realizable by the same raw gap at every scale. -/
theorem joint_initial_interval {r : ℕ} (f : Fin r → ℕ → ℕ) (hdom : ∀ᶠ t : ℕ in atTop, ∀ s, tower t ≤ f s t) :
    ∃ c : ℝ, 0 < c ∧ c ≤ sixthWindow ∧ ∀ C : ℝ, 0 ≤ C → C ≤ c →
      ∀ ε : ℝ, 0 < ε → ∀ T : ℕ,
        ∃ t : ℕ, T ≤ t ∧ ∃ d : ℕ, 0 < d ∧
          |(d : ℝ) / Real.log (tower t : ℝ) - C| < ε ∧
          ∀ s : Fin r, GapAt (f s t) d := by
  have hlocal : LocalDifferenceProperty (jointSet f) sixthWindow (tupleSize r) :=
    local_differences_of_grid (isClosed_jointSet f) le_rfl (joint_grid_property f hdom)
  obtain ⟨c, hc, hset⟩ := initial_interval_of_local_differences
    (jointSet f) (isClosed_jointSet f) (zero_mem_jointSet f hdom) sixthWindow_pos hlocal
  refine ⟨min c sixthWindow, lt_min hc sixthWindow_pos, min_le_right _ _, ?_⟩
  intro C hC hCc ε hε T
  have hmem : C ∈ jointSet f := hset ⟨hC, hCc.trans (min_le_left _ _)⟩
  exact jointSet_approx f hmem ε hε T

#print axioms isClosed_jointSet
#print axioms jointSet_approx
#print axioms zero_mem_jointSet
#print axioms joint_grid_property
#print axioms joint_initial_interval

end SynchronizedGaps
