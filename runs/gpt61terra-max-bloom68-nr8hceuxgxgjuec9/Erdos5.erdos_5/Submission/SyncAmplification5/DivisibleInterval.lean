import Submission.SynchronizedGaps.SpecBridge
import Submission.SynchronizedGaps.Divisible

/-!
# Synchronized prime gaps with arbitrarily growing divisibility constraints

This file does not use either admitted declaration from `Submission.Spec`.
For each fixed finite family of scales, it constructs one positive interval
of base-log gap limits that is independent of every prescribed fixed
modulus.  The key is that inserting a fixed modulus into the grid changes
neither the tuple size nor the short-window width.  Nested factorial moduli
and a finite-pair pigeonhole then give simultaneous membership for *all*
moduli.  The endpoint may still depend on the scale family.
-/

open Filter Finset Set Real
open scoped Topology
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

namespace SyncAmplification5

open SynchronizedGaps
open Maynard.PrimeDifferenceLimits Maynard.SmoothDilates
open Maynard.GridGeometry Maynard.LimitGeometry Maynard.SixthConsecutive

/-- Actual joint gap values subject to one fixed divisibility condition. -/
def divisibleValues {r : ℕ} (f : Fin r → ℕ → ℕ) (q T : ℕ) : Set ℝ :=
  {x | ∃ t : ℕ, T ≤ t ∧ ∃ d : ℕ, 0 < d ∧ q ∣ d ∧
    x = (d : ℝ) / Real.log (tower t : ℝ) ∧
    ∀ s : Fin r, GapAt (f s t) d}

/-- The closed, cofinal limit set for one fixed modulus. -/
def divisibleSet {r : ℕ} (f : Fin r → ℕ → ℕ) (q : ℕ) : Set ℝ :=
  ⋂ T : ℕ, closure (divisibleValues f q T)

theorem divisibleSet_closed {r : ℕ} (f : Fin r → ℕ → ℕ) (q : ℕ) :
    IsClosed (divisibleSet f q) :=
  isClosed_iInter (fun _ => isClosed_closure)

theorem divisibleSet_approx {r : ℕ} (f : Fin r → ℕ → ℕ) {q : ℕ} {C : ℝ}
    (hC : C ∈ divisibleSet f q) (ε : ℝ) (hε : 0 < ε) (T : ℕ) :
    ∃ t : ℕ, T ≤ t ∧ ∃ d : ℕ, 0 < d ∧ q ∣ d ∧
      |(d : ℝ) / Real.log (tower t : ℝ) - C| < ε ∧
      ∀ s : Fin r, GapAt (f s t) d := by
  have hc : C ∈ closure (divisibleValues f q T) := (Set.mem_iInter.mp hC) T
  obtain ⟨x, ⟨t, ht, d, hd, hq, hx, hg⟩, hdist⟩ :=
    (Metric.mem_closure_iff.mp hc) ε hε
  refine ⟨t, ht, d, hd, hq, ?_, hg⟩
  rw [Real.dist_eq, abs_sub_comm] at hdist
  simpa only [hx] using hdist

/-- Larger divisibility requirements give smaller closed joint sets. -/
theorem divisibleSet_antitone {r : ℕ} (f : Fin r → ℕ → ℕ) {q Q : ℕ}
    (hdiv : q ∣ Q) : divisibleSet f Q ⊆ divisibleSet f q := by
  intro x hx
  apply Set.mem_iInter.mpr
  intro T
  have h : x ∈ closure (divisibleValues f Q T) := (Set.mem_iInter.mp hx) T
  apply (closure_mono (s := divisibleValues f Q T) (t := divisibleValues f q T) ?_) h
  intro y hy
  obtain ⟨t, ht, d, hd, hQ, hy, hg⟩ := hy
  exact ⟨t, ht, d, hd, hdiv.trans hQ, hy, hg⟩

/-- Each fixed modulus admits a fixed synchronized raw gap; its normalized
length tends to zero as the common parameter tends to infinity. -/
theorem zero_mem_divisibleSet {r : ℕ} (f : Fin r → ℕ → ℕ)
    (hdom : ∀ᶠ t : ℕ in atTop, ∀ s, tower t ≤ f s t) {q : ℕ} (hq : 0 < q) :
    (0 : ℝ) ∈ divisibleSet f q := by
  have hf : ∀ s, Tendsto (f s) atTop atTop := dominating_scales_tendsto f hdom
  obtain ⟨B, hB, hs⟩ := synchronized_divisible_raw_gaps_syndetic f hf q hq
  obtain ⟨d, _, _, hdq, hd, hfreq⟩ := hs 0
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
  exact ⟨u n, hn, d, hd, hdq, rfl, huProp n⟩

/-- Round to a multiple of `q * k!` on a refining dyadic grid. -/
noncomputable def divisibleRound (k q : ℕ) (x : ℝ) (b : ℕ) : ℕ :=
  q * gridRound k (x / (q : ℝ)) b

theorem divisibleRound_dvd (k q : ℕ) (x : ℝ) (b : ℕ) :
    q ∣ divisibleRound k q x b ∧ k.factorial ∣ divisibleRound k q x b := by
  constructor
  · exact dvd_mul_right q _
  · exact dvd_mul_of_dvd_right (factorial_dvd_gridRound k (x / (q : ℝ)) b) q

theorem divisibleRound_bounds (k : ℕ) {q : ℕ} (hq : 0 < q) {x : ℝ}
    (hx : 0 ≤ x) (b : ℕ) :
    (divisibleRound k q x b : ℝ) * gridStep b ≤ x := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have h := (gridRound_bounds k (x / (q : ℝ)) (div_nonneg hx hqR.le) b).1
  have hmul := mul_le_mul_of_nonneg_left h hqR.le
  have hcancel : (q : ℝ) * (x / (q : ℝ)) = x := by field_simp
  calc
    (divisibleRound k q x b : ℝ) * gridStep b =
        (q : ℝ) * ((gridRound k (x / (q : ℝ)) b : ℝ) * gridStep b) := by
          simp only [divisibleRound, Nat.cast_mul]; ring
    _ ≤ (q : ℝ) * (x / (q : ℝ)) := hmul
    _ = x := hcancel

theorem tendsto_divisibleRound (k : ℕ) {q : ℕ} (hq : 0 < q) {x : ℝ}
    (hx : 0 ≤ x) :
    Tendsto (fun b : ℕ => (divisibleRound k q x b : ℝ) * gridStep b) atTop (𝓝 x) := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hlim := (tendsto_gridRound k (x / (q : ℝ)) (div_nonneg hx hqR.le)).const_mul (q : ℝ)
  have hcancel : (q : ℝ) * (x / (q : ℝ)) = x := by field_simp
  rw [hcancel] at hlim
  apply hlim.congr'
  filter_upwards [] with b
  simp only [divisibleRound, Nat.cast_mul]
  ring

theorem eventually_divisibleRound_strictMono {k q : ℕ} (hq : 0 < q) (β : Fin k → ℝ)
    (hβ0 : ∀ i, 0 ≤ β i) (hβ : StrictMono β) :
    ∀ᶠ b : ℕ in atTop, StrictMono (fun i : Fin k => divisibleRound k q (β i) b) := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hβ' : StrictMono (fun i => β i / (q : ℝ)) := by
    intro i j hij
    exact div_lt_div_of_pos_right (hβ hij) hqR
  have hm := eventually_gridRound_strictMono (fun i => β i / (q : ℝ))
    (fun i => div_nonneg (hβ0 i) hqR.le) hβ'
  filter_upwards [hm] with b hb i j hij
  exact Nat.mul_lt_mul_of_pos_left (hb hij) hq

/-- Inserting an arbitrary fixed modulus preserves the local difference
property with the *same* window and the *same* Ramsey tuple size. -/
theorem divisibleSet_local_property {r : ℕ} (f : Fin r → ℕ → ℕ)
    (hdom : ∀ᶠ t : ℕ in atTop, ∀ s, tower t ≤ f s t) {q : ℕ} (hq : 0 < q) :
    LocalDifferenceProperty (divisibleSet f q) sixthWindow (tupleSize r) := by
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
        ((round b ij.2 : ℝ) - (round b ij.1 : ℝ)) * gridStep b ∈ divisibleSet f q := by
    filter_upwards [hmono] with b hm
    have hdiv395 : ∀ i, Nat.factorial 395 ∣ round b i := by
      intro i
      exact (Nat.factorial_dvd_factorial (le_max_left 395 (budget 395 r))).trans
        (divisibleRound_dvd k q (β i) b).2
    have hbound : ∀ i, (round b i : ℝ) * gridStep b ≤ sixthWindow := by
      intro i
      exact (divisibleRound_bounds k hq (hβ0 i) b).trans (hβa i)
    obtain ⟨i, j, hij, hfreq⟩ :=
      dominating_grid_simultaneous (round b) hm hdiv395 b hbound f hdom (budget_le_tupleSize r)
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
    obtain ⟨t, ht, hgood⟩ := Filter.frequently_atTop.mp hfreq (max U b)
    have hU : U ≤ t := (le_max_left _ _).trans ht
    have hb : b ≤ t := (le_max_right _ _).trans ht
    apply subset_closure
    refine ⟨t, hU, (round b j - round b i) * twoDilate b (tower t),
      Nat.mul_pos hdpos (twoDilate_pos b (tower t)), dvd_mul_of_dvd_left hqdiff _, ?_, hgood⟩
    rw [Nat.cast_mul, mul_div_assoc, twoDilate_tower_ratio hb]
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
  have hmem : β ij.2 - β ij.1 ∈ divisibleSet f q := by
    apply (divisibleSet_closed f q).mem_of_tendsto (hlim.comp hu.tendsto_atTop)
    exact Filter.Eventually.of_forall (fun n => (huProp n).2)
  exact ⟨β ij.1, hβmem ij.1, β ij.2, hβmem ij.2, hβ hij, hmem⟩

/-- The intersection over factorial moduli is equivalent to all fixed
positive moduli, but is explicitly nested. -/
def universalDivSet {r : ℕ} (f : Fin r → ℕ → ℕ) : Set ℝ :=
  ⋂ n : ℕ, divisibleSet f n.factorial

theorem universalDivSet_closed {r : ℕ} (f : Fin r → ℕ → ℕ) :
    IsClosed (universalDivSet f) :=
  isClosed_iInter (fun n => divisibleSet_closed f n.factorial)

theorem zero_mem_universalDivSet {r : ℕ} (f : Fin r → ℕ → ℕ)
    (hdom : ∀ᶠ t : ℕ in atTop, ∀ s, tower t ≤ f s t) :
    (0 : ℝ) ∈ universalDivSet f := by
  apply Set.mem_iInter.mpr
  intro n
  exact zero_mem_divisibleSet f hdom (Nat.factorial_pos n)

theorem universalDivSet_sub_divisibleSet {r : ℕ} (f : Fin r → ℕ → ℕ)
    {q : ℕ} (hq : 0 < q) : universalDivSet f ⊆ divisibleSet f q := by
  intro x hx
  apply (divisibleSet_antitone f (Nat.dvd_factorial hq (le_refl q)))
  exact (Set.mem_iInter.mp hx) q

/-- Compactness is finite here: a fixed tuple has only finitely many candidate
edges.  A single edge recurs cofinally often and hence lies in every nested
factorial-modulus set.  This gives the same local tuple size and window. -/
theorem universalDivSet_local_property {r : ℕ} (f : Fin r → ℕ → ℕ)
    (hdom : ∀ᶠ t : ℕ in atTop, ∀ s, tower t ≤ f s t) :
    LocalDifferenceProperty (universalDivSet f) sixthWindow (tupleSize r) := by
  classical
  intro T hcard hbound
  have hall (n : ℕ) : ∃ ij : (↥T × ↥T), ij.1.1 < ij.2.1 ∧
      ij.2.1 - ij.1.1 ∈ divisibleSet f n.factorial := by
    obtain ⟨x, hx, y, hy, hxy, hmem⟩ :=
      divisibleSet_local_property f hdom (Nat.factorial_pos n) T hcard hbound
    exact ⟨(⟨x, hx⟩, ⟨y, hy⟩), hxy, hmem⟩
  have hevent : ∀ᶠ n : ℕ in atTop, ∃ ij : (↥T × ↥T), ij.1.1 < ij.2.1 ∧
      ij.2.1 - ij.1.1 ∈ divisibleSet f n.factorial := Filter.Eventually.of_forall hall
  obtain ⟨ij, hfreq⟩ := Filter.frequently_exists.mp hevent.frequently
  obtain ⟨n, hn⟩ := hfreq.exists
  refine ⟨ij.1.1, ij.1.2, ij.2.1, ij.2.2, hn.1, ?_⟩
  apply Set.mem_iInter.mpr
  intro m
  obtain ⟨n, hmn, hn⟩ := Filter.frequently_atTop.mp hfreq m
  exact divisibleSet_antitone f (Nat.factorial_dvd_factorial hmn) hn.2

/-- One interval works for all moduli simultaneously, with the endpoint
chosen before the modulus. -/
theorem universal_divisible_initial_interval {r : ℕ} (f : Fin r → ℕ → ℕ)
    (hdom : ∀ᶠ t : ℕ in atTop, ∀ s, tower t ≤ f s t) :
    ∃ c : ℝ, 0 < c ∧ c ≤ sixthWindow ∧ Set.Icc 0 c ⊆ universalDivSet f := by
  obtain ⟨c, hc, hset⟩ := initial_interval_of_local_differences
    (universalDivSet f) (universalDivSet_closed f) (zero_mem_universalDivSet f hdom)
    sixthWindow_pos (universalDivSet_local_property f hdom)
  exact ⟨min c sixthWindow, lt_min hc sixthWindow_pos, min_le_right _ _,
    fun x hx => hset ⟨hx.1, hx.2.trans (min_le_left _ _)⟩⟩

/-- Arbitrary-accuracy simultaneous occurrences, with the modulus chosen
*after* the target interval. -/
theorem universal_divisible_initial_approx {r : ℕ} (f : Fin r → ℕ → ℕ)
    (hdom : ∀ᶠ t : ℕ in atTop, ∀ s, tower t ≤ f s t) :
    ∃ c : ℝ, 0 < c ∧ c ≤ sixthWindow ∧ ∀ C : ℝ, 0 ≤ C → C ≤ c →
      ∀ q : ℕ, 0 < q → ∀ ε : ℝ, 0 < ε → ∀ T : ℕ,
        ∃ t : ℕ, T ≤ t ∧ ∃ d : ℕ, 0 < d ∧ q ∣ d ∧
          |(d : ℝ) / Real.log (tower t : ℝ) - C| < ε ∧
          ∀ s : Fin r, GapAt (f s t) d := by
  obtain ⟨c, hc, hcw, hset⟩ := universal_divisible_initial_interval f hdom
  refine ⟨c, hc, hcw, ?_⟩
  intro C hC hCc q hq ε hε T
  exact divisibleSet_approx f (universalDivSet_sub_divisibleSet f hq (hset ⟨hC, hCc⟩)) ε hε T

/-- A nonnegative member of a fixed-modulus set can be approximated with
arbitrarily large raw gaps.  At zero this uses fixed-gap syndeticity; at a
positive target it follows from the positive limiting ratio. -/
theorem divisibleSet_approx_unbounded {r : ℕ} (f : Fin r → ℕ → ℕ)
    (hdom : ∀ᶠ t : ℕ in atTop, ∀ s, tower t ≤ f s t)
    {q : ℕ} (hq : 0 < q) {C : ℝ} (hC : 0 ≤ C) (hmem : C ∈ divisibleSet f q)
    (ε : ℝ) (hε : 0 < ε) (T D : ℕ) :
    ∃ t : ℕ, T ≤ t ∧ ∃ d : ℕ, D ≤ d ∧ 0 < d ∧ q ∣ d ∧
      |(d : ℝ) / Real.log (tower t : ℝ) - C| < ε ∧
      ∀ s : Fin r, GapAt (f s t) d := by
  have hlog : Tendsto (fun t : ℕ => Real.log (tower t : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp tendsto_tower)
  rcases hC.eq_or_lt with hzero | hpos
  · subst C
    have hf : ∀ s, Tendsto (f s) atTop atTop := dominating_scales_tendsto f hdom
    obtain ⟨B, hB, hs⟩ := synchronized_divisible_raw_gaps_syndetic f hf q hq
    obtain ⟨d, hdD, hdB, hdq, hdpos, hfreq⟩ := hs D
    have hlim : Tendsto (fun t : ℕ => (d : ℝ) / Real.log (tower t : ℝ)) atTop (𝓝 0) :=
      hlog.const_div_atTop (d : ℝ)
    have hnear : ∀ᶠ t : ℕ in atTop,
        |(d : ℝ) / Real.log (tower t : ℝ) - 0| < ε := by
      have h := hlim.eventually (Metric.ball_mem_nhds (0 : ℝ) hε)
      filter_upwards [h] with t ht
      simpa only [Metric.mem_ball, Real.dist_eq] using ht
    obtain ⟨t, ht, hh⟩ := Filter.frequently_atTop.mp (hfreq.and_eventually hnear) T
    exact ⟨t, ht, d, hdD, hdpos, hdq, hh.2, hh.1⟩
  · have hprod : Tendsto (fun t : ℕ => (C / 2) * Real.log (tower t : ℝ)) atTop atTop :=
      Filter.Tendsto.const_mul_atTop (by linarith) hlog
    have hevent : ∀ᶠ t : ℕ in atTop,
        0 < Real.log (tower t : ℝ) ∧ (D : ℝ) ≤ (C / 2) * Real.log (tower t : ℝ) :=
      (hlog.eventually_gt_atTop 0).and (hprod.eventually_ge_atTop (D : ℝ))
    obtain ⟨T', hT'⟩ := Filter.eventually_atTop.mp hevent
    obtain ⟨t, ht, d, hdpos, hdq, hnear, hgap⟩ :=
      divisibleSet_approx f hmem (min ε (C / 2)) (lt_min hε (by linarith)) (max T T')
    have htT : T ≤ t := (le_max_left _ _).trans ht
    have htT' : T' ≤ t := (le_max_right _ _).trans ht
    have hlogpos := (hT' t htT').1
    have hlarge := (hT' t htT').2
    have hnear' : |(d : ℝ) / Real.log (tower t : ℝ) - C| < C / 2 :=
      hnear.trans_le (min_le_right _ _)
    have hratio : C / 2 < (d : ℝ) / Real.log (tower t : ℝ) := by
      have h := (abs_lt.mp hnear').1
      linarith
    have hDreal : (D : ℝ) ≤ d := hlarge.trans (le_of_lt ((lt_div_iff₀ hlogpos).mp hratio))
    have hDnat : D ≤ d := by exact_mod_cast hDreal
    exact ⟨t, htT, d, hDnat, hdpos, hdq, hnear.trans_le (min_le_left _ _), hgap⟩

#print axioms divisibleSet_local_property
#print axioms universalDivSet_local_property
#print axioms universal_divisible_initial_approx

end SyncAmplification5
