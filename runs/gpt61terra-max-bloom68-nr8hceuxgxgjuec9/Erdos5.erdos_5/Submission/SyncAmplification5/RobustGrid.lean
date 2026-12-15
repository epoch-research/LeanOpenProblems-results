import Submission.SyncAmplification5.StructuredInterval

/-!
# A single interval uniform in all slow binary-cofactor bounds

The fixed-grid limit set is defined before any control function `g`.  Its
local difference property holds with the same budget, and every one of its
points can be approximated with *any* prescribed divergent `g`, because each
individual grid coefficient and grid index is fixed before taking cofinally
many scale parameters.  Finite-edge compactness also imposes all moduli.
-/

open Filter Finset Set Real
open scoped Topology
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

namespace SyncAmplification5

open SynchronizedGaps
open Maynard.PrimeDifferenceLimits Maynard.SmoothDilates
open Maynard.GridGeometry Maynard.LimitGeometry Maynard.SixthConsecutive

/-- A fixed normalized grid value with quantitative simultaneous occurrences
at a cofinal set of common scale parameters. -/
def robustGridValues {r : ℕ} (f : Fin r → ℕ → ℕ) (q : ℕ) : Set ℝ :=
  {x | ∃ b u : ℕ, 0 < u ∧ q ∣ u ∧ x = (u : ℝ) * gridStep b ∧
    ∃ᶠ t : ℕ in atTop, ∀ s : Fin r,
      gapCountLower (f s t) ≤
        ((gapPrimes (f s t) (u * twoDilate b (tower t))).card : ℝ)}

def robustGridSet {r : ℕ} (f : Fin r → ℕ → ℕ) (q : ℕ) : Set ℝ :=
  closure (robustGridValues f q)

theorem robustGridSet_closed {r : ℕ} (f : Fin r → ℕ → ℕ) (q : ℕ) :
    IsClosed (robustGridSet f q) := isClosed_closure

theorem robustGridSet_antitone {r : ℕ} (f : Fin r → ℕ → ℕ)
    {q Q : ℕ} (hdiv : q ∣ Q) : robustGridSet f Q ⊆ robustGridSet f q := by
  apply closure_mono
  intro x hx
  obtain ⟨b, u, hu, hQ, hx, hfreq⟩ := hx
  exact ⟨b, u, hu, hdiv.trans hQ, hx, hfreq⟩

/-- The grid set lies in every prescribed slowly controlled quantitative
structured set.  The control function is chosen *after* the grid set. -/
theorem robustGridSet_sub_structuredSet {r : ℕ} (f : Fin r → ℕ → ℕ)
    (hdom : ∀ᶠ t : ℕ in atTop, ∀ s, tower t ≤ f s t)
    (g : ℕ → ℕ) (hg : Tendsto g atTop atTop) (q : ℕ) :
    robustGridSet f q ⊆ structuredSet f g q := by
  apply closure_minimal ?_ (structuredSet_closed f g q)
  intro x hx
  obtain ⟨b, u, hu, hq, hx, hfreq⟩ := hx
  apply Set.mem_iInter.mpr
  intro T
  have hpos : ∀ᶠ t : ℕ in atTop, ∀ s : Fin r, 0 < f s t := by
    apply Filter.eventually_all.mpr
    intro s
    exact ((dominating_scales_tendsto f hdom) s).eventually_gt_atTop 0
  have hsmall := hg.eventually_ge_atTop (max b u)
  obtain ⟨t, ht, hgood, hpos', hsmall'⟩ :=
    Filter.frequently_atTop.mp (hfreq.and_eventually (hpos.and hsmall)) (max T b)
  have hT : T ≤ t := (le_max_left _ _).trans ht
  have hb : b ≤ t := (le_max_right _ _).trans ht
  apply subset_closure
  refine ⟨t, hT, u * twoDilate b (tower t), Nat.mul_pos hu (twoDilate_pos b (tower t)),
    dvd_mul_of_dvd_left hq _, ?_, ?_, ?_⟩
  · exact ⟨b, u, (le_max_left _ _).trans hsmall', (le_max_right _ _).trans hsmall',
      by rw [twoDilate_tower]⟩
  · rw [hx, Nat.cast_mul, mul_div_assoc, twoDilate_tower_ratio hb]
  · intro s
    exact ⟨gapAt_of_count_lower (hpos' s) (hgood s), hgood s⟩

/-- The fixed-grid set has the same short finite-difference property. -/
theorem robustGridSet_local_property {r : ℕ} (f : Fin r → ℕ → ℕ)
    (hdom : ∀ᶠ t : ℕ in atTop, ∀ s, tower t ≤ f s t) {q : ℕ} (hq : 0 < q) :
    LocalDifferenceProperty (robustGridSet f q) sixthWindow (tupleSize r) := by
  classical
  intro T hcard hT
  let k := tupleSize r
  let β : Fin k → ℝ := T.orderEmbOfFin hcard
  have hβmem (i : Fin k) : β i ∈ T := Finset.orderEmbOfFin_mem T hcard i
  have hβ0 (i : Fin k) : 0 ≤ β i := (hT (β i) (hβmem i)).1
  have hβa (i : Fin k) : β i ≤ sixthWindow := (hT (β i) (hβmem i)).2
  have hβ : StrictMono β := (T.orderEmbOfFin hcard).strictMono
  let round : ℕ → Fin k → ℕ := fun b i => divisibleRound k q (β i) b
  have hmono : ∀ᶠ b : ℕ in atTop, StrictMono (round b) :=
    eventually_divisibleRound_strictMono hq β hβ0 hβ
  have hevent : ∀ᶠ b : ℕ in atTop,
      ∃ ij : Fin k × Fin k, ij.1 < ij.2 ∧
        ((round b ij.2 : ℝ) - (round b ij.1 : ℝ)) * gridStep b ∈ robustGridSet f q := by
    filter_upwards [hmono] with b hm
    have hdiv395 : ∀ i, Nat.factorial 395 ∣ round b i := by
      intro i
      exact (Nat.factorial_dvd_factorial (le_max_left 395 (budget 395 r))).trans
        (divisibleRound_dvd k q (β i) b).2
    have hbound : ∀ i, (round b i : ℝ) * gridStep b ≤ sixthWindow := by
      intro i
      exact (divisibleRound_bounds k hq (hβ0 i) b).trans (hβa i)
    obtain ⟨i, j, hij, hfreq⟩ :=
      count_dominating_grid_simultaneous (round b) hm hdiv395 b hbound f hdom (budget_le_tupleSize r)
    refine ⟨(i, j), hij, ?_⟩
    have hdpos : 0 < round b j - round b i := Nat.sub_pos_of_lt (hm hij)
    have hqdiff : q ∣ round b j - round b i :=
      Nat.dvd_sub (divisibleRound_dvd k q (β j) b).1 (divisibleRound_dvd k q (β i) b).1
    have heq : ((round b j : ℝ) - (round b i : ℝ)) * gridStep b =
        ((round b j - round b i : ℕ) : ℝ) * gridStep b := by
      rw [Nat.cast_sub (hm hij).le]
    apply subset_closure
    exact ⟨b, round b j - round b i, hdpos, hqdiff, heq, hfreq⟩
  obtain ⟨ij, hijfreq⟩ := Filter.frequently_exists.1 hevent.frequently
  obtain ⟨b, hb⟩ := hijfreq.exists
  have hij : ij.1 < ij.2 := hb.1
  obtain ⟨u, hu, huProp⟩ := Filter.extraction_of_frequently_atTop hijfreq
  have hlim : Tendsto (fun b : ℕ =>
      ((round b ij.2 : ℝ) - (round b ij.1 : ℝ)) * gridStep b)
      atTop (𝓝 (β ij.2 - β ij.1)) := by
    have h := (tendsto_divisibleRound k hq (hβ0 ij.2)).sub
      (tendsto_divisibleRound k hq (hβ0 ij.1))
    simpa only [sub_mul] using h
  have hmem : β ij.2 - β ij.1 ∈ robustGridSet f q := by
    apply (robustGridSet_closed f q).mem_of_tendsto (hlim.comp hu.tendsto_atTop)
    exact Filter.Eventually.of_forall (fun n => (huProp n).2)
  exact ⟨β ij.1, hβmem ij.1, β ij.2, hβmem ij.2, hβ hij, hmem⟩

/-- The grid set robust under every positive fixed modulus. -/
def universalRobustGridSet {r : ℕ} (f : Fin r → ℕ → ℕ) : Set ℝ :=
  ⋂ n : ℕ, robustGridSet f n.factorial

theorem universalRobustGridSet_closed {r : ℕ} (f : Fin r → ℕ → ℕ) :
    IsClosed (universalRobustGridSet f) :=
  isClosed_iInter (fun n => robustGridSet_closed f n.factorial)

theorem universalRobustGridSet_sub_structuredSet {r : ℕ} (f : Fin r → ℕ → ℕ)
    (hdom : ∀ᶠ t : ℕ in atTop, ∀ s, tower t ≤ f s t)
    (g : ℕ → ℕ) (hg : Tendsto g atTop atTop) {q : ℕ} (hq : 0 < q) :
    universalRobustGridSet f ⊆ structuredSet f g q := by
  intro x hx
  have hxgrid : x ∈ robustGridSet f q :=
    robustGridSet_antitone f (Nat.dvd_factorial hq (le_refl q)) ((Set.mem_iInter.mp hx) q)
  exact robustGridSet_sub_structuredSet f hdom g hg q hxgrid

theorem universalRobustGridSet_local_property {r : ℕ} (f : Fin r → ℕ → ℕ)
    (hdom : ∀ᶠ t : ℕ in atTop, ∀ s, tower t ≤ f s t) :
    LocalDifferenceProperty (universalRobustGridSet f) sixthWindow (tupleSize r) := by
  classical
  intro T hcard hbound
  have hall (n : ℕ) : ∃ ij : (↥T × ↥T), ij.1.1 < ij.2.1 ∧
      ij.2.1 - ij.1.1 ∈ robustGridSet f n.factorial := by
    obtain ⟨x, hx, y, hy, hxy, hmem⟩ :=
      robustGridSet_local_property f hdom (Nat.factorial_pos n) T hcard hbound
    exact ⟨(⟨x, hx⟩, ⟨y, hy⟩), hxy, hmem⟩
  have hevent : ∀ᶠ n : ℕ in atTop, ∃ ij : (↥T × ↥T), ij.1.1 < ij.2.1 ∧
      ij.2.1 - ij.1.1 ∈ robustGridSet f n.factorial := Filter.Eventually.of_forall hall
  obtain ⟨ij, hfreq⟩ := Filter.frequently_exists.mp hevent.frequently
  obtain ⟨n, hn⟩ := hfreq.exists
  refine ⟨ij.1.1, ij.1.2, ij.2.1, ij.2.2, hn.1, ?_⟩
  apply Set.mem_iInter.mpr
  intro m
  obtain ⟨n, hmn, hn⟩ := Filter.frequently_atTop.mp hfreq m
  exact robustGridSet_antitone f (Nat.factorial_dvd_factorial hmn) hn.2

/-- One positive interval works for every divergent g and every fixed
positive modulus.  It depends only on the chosen finite scale family. -/
theorem universal_robust_grid_initial_interval {r : ℕ} (f : Fin r → ℕ → ℕ)
    (hdom : ∀ᶠ t : ℕ in atTop, ∀ s, tower t ≤ f s t) :
    ∃ c : ℝ, 0 < c ∧ c ≤ sixthWindow ∧ Set.Icc 0 c ⊆ universalRobustGridSet f := by
  have hlocal := universalRobustGridSet_local_property f hdom
  have hclosed := universalRobustGridSet_closed f
  have hzero := zero_of_closed_local hclosed sixthWindow_pos hlocal
  obtain ⟨c, hc, hset⟩ := initial_interval_of_local_differences
    (universalRobustGridSet f) hclosed hzero sixthWindow_pos hlocal
  exact ⟨min c sixthWindow, lt_min hc sixthWindow_pos, min_le_right _ _,
    fun x hx => hset ⟨hx.1, hx.2.trans (min_le_left _ _)⟩⟩

#print axioms robustGridSet_sub_structuredSet
#print axioms robustGridSet_local_property
#print axioms universalRobustGridSet_sub_structuredSet
#print axioms universal_robust_grid_initial_interval

end SyncAmplification5
