import Submission.SyncAmplification5.QuantGrid

/-!
# A common initial interval with near-linear synchronized multiplicities

The same positive interval works with arbitrary fixed divisibility moduli.
Every selected raw gap has at least `c X/(1+log(3X))^K` distinct
consecutive-prime occurrences at *each* matched scale, with universal
positive c and fixed K, not merely one occurrence per scale.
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

/-- Joint normalized raw gap values with a fixed modulus and quantitative
counts at every matched scale. -/
def quantValues {r : ℕ} (f : Fin r → ℕ → ℕ) (q T : ℕ) : Set ℝ :=
  {x | ∃ t : ℕ, T ≤ t ∧ ∃ d : ℕ, 0 < d ∧ q ∣ d ∧
    x = (d : ℝ) / Real.log (tower t : ℝ) ∧
    ∀ s : Fin r, GapAt (f s t) d ∧
      gapCountLower (f s t) ≤ ((gapPrimes (f s t) d).card : ℝ)}

def quantSet {r : ℕ} (f : Fin r → ℕ → ℕ) (q : ℕ) : Set ℝ :=
  ⋂ T : ℕ, closure (quantValues f q T)

theorem quantSet_closed {r : ℕ} (f : Fin r → ℕ → ℕ) (q : ℕ) :
    IsClosed (quantSet f q) := isClosed_iInter (fun _ => isClosed_closure)

theorem quantSet_approx {r : ℕ} (f : Fin r → ℕ → ℕ) {q : ℕ} {C : ℝ}
    (hC : C ∈ quantSet f q) (ε : ℝ) (hε : 0 < ε) (T : ℕ) :
    ∃ t : ℕ, T ≤ t ∧ ∃ d : ℕ, 0 < d ∧ q ∣ d ∧
      |(d : ℝ) / Real.log (tower t : ℝ) - C| < ε ∧
      ∀ s : Fin r, GapAt (f s t) d ∧
        gapCountLower (f s t) ≤ ((gapPrimes (f s t) d).card : ℝ) := by
  have hc : C ∈ closure (quantValues f q T) := (Set.mem_iInter.mp hC) T
  obtain ⟨x, ⟨t, ht, d, hd, hq, hx, hg⟩, hdist⟩ :=
    (Metric.mem_closure_iff.mp hc) ε hε
  refine ⟨t, ht, d, hd, hq, ?_, hg⟩
  rw [Real.dist_eq, abs_sub_comm] at hdist
  simpa only [hx] using hdist

theorem quantSet_antitone {r : ℕ} (f : Fin r → ℕ → ℕ) {q Q : ℕ}
    (hdiv : q ∣ Q) : quantSet f Q ⊆ quantSet f q := by
  intro x hx
  apply Set.mem_iInter.mpr
  intro T
  have h : x ∈ closure (quantValues f Q T) := (Set.mem_iInter.mp hx) T
  apply (closure_mono (s := quantValues f Q T) (t := quantValues f q T) ?_) h
  intro y hy
  obtain ⟨t, ht, d, hd, hQ, hy, hg⟩ := hy
  exact ⟨t, ht, d, hd, hdiv.trans hQ, hy, hg⟩

theorem quantSet_local_property {r : ℕ} (f : Fin r → ℕ → ℕ)
    (hdom : ∀ᶠ t : ℕ in atTop, ∀ s, tower t ≤ f s t) {q : ℕ} (hq : 0 < q) :
    LocalDifferenceProperty (quantSet f q) sixthWindow (tupleSize r) := by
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
        ((round b ij.2 : ℝ) - (round b ij.1 : ℝ)) * gridStep b ∈ quantSet f q := by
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
    rw [heq]
    apply Set.mem_iInter.mpr
    intro U
    have hpos : ∀ᶠ t : ℕ in atTop, ∀ s : Fin r, 0 < f s t := by
      apply Filter.eventually_all.mpr
      intro s
      exact ((dominating_scales_tendsto f hdom) s).eventually_gt_atTop 0
    obtain ⟨t, ht, hgood, hpos⟩ :=
      Filter.frequently_atTop.mp (hfreq.and_eventually hpos) (max U b)
    have hU : U ≤ t := (le_max_left _ _).trans ht
    have hb : b ≤ t := (le_max_right _ _).trans ht
    apply subset_closure
    refine ⟨t, hU, (round b j - round b i) * twoDilate b (tower t),
      Nat.mul_pos hdpos (twoDilate_pos b (tower t)), dvd_mul_of_dvd_left hqdiff _, ?_, ?_⟩
    · rw [Nat.cast_mul, mul_div_assoc, twoDilate_tower_ratio hb]
    · intro s
      exact ⟨gapAt_of_count_lower (hpos s) (hgood s), hgood s⟩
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
  have hmem : β ij.2 - β ij.1 ∈ quantSet f q := by
    apply (quantSet_closed f q).mem_of_tendsto (hlim.comp hu.tendsto_atTop)
    exact Filter.Eventually.of_forall (fun n => (huProp n).2)
  exact ⟨β ij.1, hβmem ij.1, β ij.2, hβmem ij.2, hβ hij, hmem⟩


/-- A closed set with a local finite-difference property automatically
contains zero: apply the property to a progressively finer arithmetic
progression. -/
theorem zero_of_closed_local {S : Set ℝ} (hclosed : IsClosed S)
    {η : ℝ} (hη : 0 < η) {k : ℕ} (hlocal : LocalDifferenceProperty S η k) :
    (0 : ℝ) ∈ S := by
  apply hclosed.closure_subset
  apply (Metric.mem_closure_iff).mpr
  intro ε hε
  let v : ℝ := min η ε
  let r : ℝ := v / ((k : ℝ) + 1)
  have hv : 0 < v := lt_min hη hε
  have hden : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hr : 0 < r := div_pos hv hden
  have hfactor : (((k - 1 : ℕ) : ℝ)) ≤ (k : ℝ) + 1 := by
    have hn : k - 1 ≤ k + 1 := by omega
    exact_mod_cast hn
  have heq : ((k : ℝ) + 1) * r = v := by
    dsimp [r]
    field_simp
  have hwidth : (((k - 1 : ℕ) : ℝ)) * r ≤ η := by
    calc
      _ ≤ ((k : ℝ) + 1) * r := mul_le_mul_of_nonneg_right hfactor hr.le
      _ = v := heq
      _ ≤ η := min_le_left _ _
  obtain ⟨j, hjpos, hjk, hjmem⟩ :=
    Maynard.SharpConsequences.some_small_multiple_mem_of_local hlocal r hr hwidth
  have hjreal : (j : ℝ) < (k : ℝ) + 1 := by
    have hn : j < k + 1 := by omega
    exact_mod_cast hn
  have hsmall : (j : ℝ) * r < ε := by
    calc
      _ < ((k : ℝ) + 1) * r := mul_lt_mul_of_pos_right hjreal hr
      _ = v := heq
      _ ≤ ε := min_le_right _ _
  have hn : (0 : ℝ) ≤ (j : ℝ) * r := mul_nonneg (Nat.cast_nonneg _) hr.le
  refine ⟨(j : ℝ) * r, hjmem, ?_⟩
  rw [Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg hn]
  exact hsmall

/-- The closed joint quantitative set is intersected over all factorial
moduli.  The choice of count coefficient and exponent is independent of
the modulus. -/
def universalQuantSet {r : ℕ} (f : Fin r → ℕ → ℕ) : Set ℝ :=
  ⋂ n : ℕ, quantSet f n.factorial

theorem universalQuantSet_closed {r : ℕ} (f : Fin r → ℕ → ℕ) :
    IsClosed (universalQuantSet f) :=
  isClosed_iInter (fun n => quantSet_closed f n.factorial)

theorem universalQuantSet_sub_quantSet {r : ℕ} (f : Fin r → ℕ → ℕ)
    {q : ℕ} (hq : 0 < q) : universalQuantSet f ⊆ quantSet f q := by
  intro x hx
  apply (quantSet_antitone f (Nat.dvd_factorial hq (le_refl q)))
  exact (Set.mem_iInter.mp hx) q

/-- Uniform local tuple size permits compactness through all moduli, while
retaining the quantitative count at every matched scale. -/
theorem universalQuantSet_local_property {r : ℕ} (f : Fin r → ℕ → ℕ)
    (hdom : ∀ᶠ t : ℕ in atTop, ∀ s, tower t ≤ f s t) :
    LocalDifferenceProperty (universalQuantSet f) sixthWindow (tupleSize r) := by
  classical
  intro T hcard hbound
  have hall (n : ℕ) : ∃ ij : (↥T × ↥T), ij.1.1 < ij.2.1 ∧
      ij.2.1 - ij.1.1 ∈ quantSet f n.factorial := by
    obtain ⟨x, hx, y, hy, hxy, hmem⟩ :=
      quantSet_local_property f hdom (Nat.factorial_pos n) T hcard hbound
    exact ⟨(⟨x, hx⟩, ⟨y, hy⟩), hxy, hmem⟩
  have hevent : ∀ᶠ n : ℕ in atTop, ∃ ij : (↥T × ↥T), ij.1.1 < ij.2.1 ∧
      ij.2.1 - ij.1.1 ∈ quantSet f n.factorial := Filter.Eventually.of_forall hall
  obtain ⟨ij, hfreq⟩ := Filter.frequently_exists.mp hevent.frequently
  obtain ⟨n, hn⟩ := hfreq.exists
  refine ⟨ij.1.1, ij.1.2, ij.2.1, ij.2.2, hn.1, ?_⟩
  apply Set.mem_iInter.mpr
  intro m
  obtain ⟨n, hmn, hn⟩ := Filter.frequently_atTop.mp hfreq m
  exact quantSet_antitone f (Nat.factorial_dvd_factorial hmn) hn.2

/-- One initial interval works simultaneously for every fixed modulus, with
an identical logarithmic-power count bound at every matched scale. -/
theorem universal_quant_initial_interval {r : ℕ} (f : Fin r → ℕ → ℕ)
    (hdom : ∀ᶠ t : ℕ in atTop, ∀ s, tower t ≤ f s t) :
    ∃ c : ℝ, 0 < c ∧ c ≤ sixthWindow ∧ Set.Icc 0 c ⊆ universalQuantSet f := by
  have hlocal := universalQuantSet_local_property f hdom
  have hclosed := universalQuantSet_closed f
  have hzero := zero_of_closed_local hclosed sixthWindow_pos hlocal
  obtain ⟨c, hc, hset⟩ := initial_interval_of_local_differences
    (universalQuantSet f) hclosed hzero sixthWindow_pos hlocal
  exact ⟨min c sixthWindow, lt_min hc sixthWindow_pos, min_le_right _ _,
    fun x hx => hset ⟨hx.1, hx.2.trans (min_le_left _ _)⟩⟩

#print axioms quantSet_local_property
#print axioms zero_of_closed_local
#print axioms universal_quant_initial_interval

end SyncAmplification5
