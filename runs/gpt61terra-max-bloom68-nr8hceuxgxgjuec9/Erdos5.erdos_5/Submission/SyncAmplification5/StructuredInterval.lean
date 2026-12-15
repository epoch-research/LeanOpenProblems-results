import Submission.SyncAmplification5.QuantSequences

/-!
# Prime gaps with controlled binary cofactor

On a common positive finite-scale interval, the actual raw consecutive
prime gaps can be chosen of the form `u * 2^(t-b)`, with both `u` and `b`
bounded by an arbitrarily slowly divergent function of the tower parameter
t.  The same gaps have prescribed finite-prefix divisibility and the
universal logarithmic-power multiplicity at every matched scale.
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

/-- A raw gap whose non-binary cofactor and loss in the binary exponent are
both at most `g t`. -/
def BinaryStructured (g : ℕ → ℕ) (t d : ℕ) : Prop :=
  ∃ b u : ℕ, b ≤ g t ∧ u ≤ g t ∧ d = u * 2 ^ (t - b)

/-- In particular, almost the full binary scale factor divides the raw gap. -/
theorem binary_structured_pow_dvd {g : ℕ → ℕ} {t d : ℕ}
    (h : BinaryStructured g t d) : 2 ^ (t - g t) ∣ d := by
  obtain ⟨b, u, hb, hu, rfl⟩ := h
  exact dvd_mul_of_dvd_right (pow_dvd_pow 2 (by omega : t - g t ≤ t - b)) u

/-- Every prime factor is either 2 or at most the controlled cofactor. -/
theorem binary_structured_prime_factor_bound {g : ℕ → ℕ} {t d p : ℕ}
    (hd : 0 < d) (h : BinaryStructured g t d) (hp : p.Prime) (hpd : p ∣ d) :
    p ≤ max 2 (g t) := by
  obtain ⟨b, u, hb, hu, heq⟩ := h
  rw [heq] at hd hpd
  have hupos : 0 < u := by
    have hpow : 0 < 2 ^ (t - b) := by positivity
    nlinarith
  rcases hp.dvd_mul.mp hpd with hpu | hppow
  · exact (Nat.le_of_dvd hupos hpu).trans (hu.trans (le_max_right _ _))
  · have hp2 : p ∣ 2 := hp.dvd_of_dvd_pow hppow
    have heq2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hp2
    simpa only [heq2] using (le_max_left 2 (g t))

/-- Quantitative joint values with binary structure and fixed divisibility. -/
def structuredValues {r : ℕ} (f : Fin r → ℕ → ℕ)
    (g : ℕ → ℕ) (q T : ℕ) : Set ℝ :=
  {x | ∃ t : ℕ, T ≤ t ∧ ∃ d : ℕ, 0 < d ∧ q ∣ d ∧
    BinaryStructured g t d ∧ x = (d : ℝ) / Real.log (tower t : ℝ) ∧
    ∀ s : Fin r, GapAt (f s t) d ∧
      gapCountLower (f s t) ≤ ((gapPrimes (f s t) d).card : ℝ)}

def structuredSet {r : ℕ} (f : Fin r → ℕ → ℕ)
    (g : ℕ → ℕ) (q : ℕ) : Set ℝ :=
  ⋂ T : ℕ, closure (structuredValues f g q T)

theorem structuredSet_closed {r : ℕ} (f : Fin r → ℕ → ℕ)
    (g : ℕ → ℕ) (q : ℕ) : IsClosed (structuredSet f g q) :=
  isClosed_iInter (fun _ => isClosed_closure)

theorem structuredSet_approx {r : ℕ} (f : Fin r → ℕ → ℕ) (g : ℕ → ℕ)
    {q : ℕ} {C : ℝ} (hC : C ∈ structuredSet f g q)
    (ε : ℝ) (hε : 0 < ε) (T : ℕ) :
    ∃ t : ℕ, T ≤ t ∧ ∃ d : ℕ, 0 < d ∧ q ∣ d ∧ BinaryStructured g t d ∧
      |(d : ℝ) / Real.log (tower t : ℝ) - C| < ε ∧
      ∀ s : Fin r, GapAt (f s t) d ∧
        gapCountLower (f s t) ≤ ((gapPrimes (f s t) d).card : ℝ) := by
  have hc : C ∈ closure (structuredValues f g q T) := (Set.mem_iInter.mp hC) T
  obtain ⟨x, ⟨t, ht, d, hd, hq, hs, hx, hg⟩, hdist⟩ :=
    (Metric.mem_closure_iff.mp hc) ε hε
  refine ⟨t, ht, d, hd, hq, hs, ?_, hg⟩
  rw [Real.dist_eq, abs_sub_comm] at hdist
  simpa only [hx] using hdist

theorem structuredSet_antitone {r : ℕ} (f : Fin r → ℕ → ℕ) (g : ℕ → ℕ)
    {q Q : ℕ} (hdiv : q ∣ Q) : structuredSet f g Q ⊆ structuredSet f g q := by
  intro x hx
  apply Set.mem_iInter.mpr
  intro T
  have h : x ∈ closure (structuredValues f g Q T) := (Set.mem_iInter.mp hx) T
  apply (closure_mono (s := structuredValues f g Q T) (t := structuredValues f g q T) ?_) h
  intro y hy
  obtain ⟨t, ht, d, hd, hQ, hs, hy, hg⟩ := hy
  exact ⟨t, ht, d, hd, hdiv.trans hQ, hs, hy, hg⟩

/-- The factorial-grid Ramsey proof still works with an arbitrarily slowly
divergent bound on the grid coefficient and binary-exponent loss. -/
theorem structuredSet_local_property {r : ℕ} (f : Fin r → ℕ → ℕ)
    (hdom : ∀ᶠ t : ℕ in atTop, ∀ s, tower t ≤ f s t)
    (g : ℕ → ℕ) (hg : Tendsto g atTop atTop) {q : ℕ} (hq : 0 < q) :
    LocalDifferenceProperty (structuredSet f g q) sixthWindow (tupleSize r) := by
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
        ((round b ij.2 : ℝ) - (round b ij.1 : ℝ)) * gridStep b ∈ structuredSet f g q := by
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
    have hsmall := hg.eventually_ge_atTop (max b (round b j - round b i))
    obtain ⟨t, ht, hgood, hpos', hsmall'⟩ :=
      Filter.frequently_atTop.mp (hfreq.and_eventually (hpos.and hsmall)) (max U b)
    have hU : U ≤ t := (le_max_left _ _).trans ht
    have hb : b ≤ t := (le_max_right _ _).trans ht
    apply subset_closure
    refine ⟨t, hU, (round b j - round b i) * twoDilate b (tower t),
      Nat.mul_pos hdpos (twoDilate_pos b (tower t)), dvd_mul_of_dvd_left hqdiff _, ?_, ?_, ?_⟩
    · exact ⟨b, round b j - round b i, (le_max_left _ _).trans hsmall',
        (le_max_right _ _).trans hsmall', by rw [twoDilate_tower]⟩
    · rw [Nat.cast_mul, mul_div_assoc, twoDilate_tower_ratio hb]
    · intro s
      exact ⟨gapAt_of_count_lower (hpos' s) (hgood s), hgood s⟩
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
  have hmem : β ij.2 - β ij.1 ∈ structuredSet f g q := by
    apply (structuredSet_closed f g q).mem_of_tendsto (hlim.comp hu.tendsto_atTop)
    exact Filter.Eventually.of_forall (fun n => (huProp n).2)
  exact ⟨β ij.1, hβmem ij.1, β ij.2, hβmem ij.2, hβ hij, hmem⟩

/-- Intersection over all fixed positive moduli. -/
def universalStructuredSet {r : ℕ} (f : Fin r → ℕ → ℕ) (g : ℕ → ℕ) : Set ℝ :=
  ⋂ n : ℕ, structuredSet f g n.factorial

theorem universalStructuredSet_closed {r : ℕ} (f : Fin r → ℕ → ℕ) (g : ℕ → ℕ) :
    IsClosed (universalStructuredSet f g) :=
  isClosed_iInter (fun n => structuredSet_closed f g n.factorial)

theorem universalStructuredSet_sub_structuredSet {r : ℕ} (f : Fin r → ℕ → ℕ)
    (g : ℕ → ℕ) {q : ℕ} (hq : 0 < q) :
    universalStructuredSet f g ⊆ structuredSet f g q := by
  intro x hx
  apply structuredSet_antitone f g (Nat.dvd_factorial hq (le_refl q))
  exact (Set.mem_iInter.mp hx) q

theorem universalStructuredSet_local_property {r : ℕ} (f : Fin r → ℕ → ℕ)
    (hdom : ∀ᶠ t : ℕ in atTop, ∀ s, tower t ≤ f s t)
    (g : ℕ → ℕ) (hg : Tendsto g atTop atTop) :
    LocalDifferenceProperty (universalStructuredSet f g) sixthWindow (tupleSize r) := by
  classical
  intro T hcard hbound
  have hall (n : ℕ) : ∃ ij : (↥T × ↥T), ij.1.1 < ij.2.1 ∧
      ij.2.1 - ij.1.1 ∈ structuredSet f g n.factorial := by
    obtain ⟨x, hx, y, hy, hxy, hmem⟩ :=
      structuredSet_local_property f hdom g hg (Nat.factorial_pos n) T hcard hbound
    exact ⟨(⟨x, hx⟩, ⟨y, hy⟩), hxy, hmem⟩
  have hevent : ∀ᶠ n : ℕ in atTop, ∃ ij : (↥T × ↥T), ij.1.1 < ij.2.1 ∧
      ij.2.1 - ij.1.1 ∈ structuredSet f g n.factorial := Filter.Eventually.of_forall hall
  obtain ⟨ij, hfreq⟩ := Filter.frequently_exists.mp hevent.frequently
  obtain ⟨n, hn⟩ := hfreq.exists
  refine ⟨ij.1.1, ij.1.2, ij.2.1, ij.2.2, hn.1, ?_⟩
  apply Set.mem_iInter.mpr
  intro m
  obtain ⟨n, hmn, hn⟩ := Filter.frequently_atTop.mp hfreq m
  exact structuredSet_antitone f g (Nat.factorial_dvd_factorial hmn) hn.2

/-- A single positive interval survives all moduli, for any prescribed
arbitrarily slowly divergent binary-cofactor bound. -/
theorem universal_structured_initial_interval {r : ℕ} (f : Fin r → ℕ → ℕ)
    (hdom : ∀ᶠ t : ℕ in atTop, ∀ s, tower t ≤ f s t)
    (g : ℕ → ℕ) (hg : Tendsto g atTop atTop) :
    ∃ c : ℝ, 0 < c ∧ c ≤ sixthWindow ∧ Set.Icc 0 c ⊆ universalStructuredSet f g := by
  have hlocal := universalStructuredSet_local_property f hdom g hg
  have hclosed := universalStructuredSet_closed f g
  have hzero := zero_of_closed_local hclosed sixthWindow_pos hlocal
  obtain ⟨c, hc, hset⟩ := initial_interval_of_local_differences
    (universalStructuredSet f g) hclosed hzero sixthWindow_pos hlocal
  exact ⟨min c sixthWindow, lt_min hc sixthWindow_pos, min_le_right _ _,
    fun x hx => hset ⟨hx.1, hx.2.trans (min_le_left _ _)⟩⟩

#print axioms binary_structured_pow_dvd
#print axioms binary_structured_prime_factor_bound
#print axioms structuredSet_local_property
#print axioms universal_structured_initial_interval

end SyncAmplification5
