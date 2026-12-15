import Submission.SyncAmplification5.Sequences
import Submission.Maynard.SixthQuantitative
import Submission.Maynard.QuantitativePair

/-!
# Quantitative synchronization of raw consecutive-prime gaps

The fixed exponent and coefficient come from the audited uniform short-tuple
count.  Ramsey chooses a single raw gap whose distinct prime starting
points meet the lower bound at all scales in a finite family.
-/

open Filter Finset Set Real
open scoped Topology BigOperators
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

namespace SyncAmplification5

open SynchronizedGaps
open GPY.SelbergBridge GPY.ScaleBounds
open Maynard.GrowingWheel Maynard.SeparatedLocal Maynard.WeightedPintz
open Maynard.SixthConsecutive Maynard.SixthQuantitative
open Maynard.QuantitativeCount Maynard.QuantitativeRemoval
open Maynard.QuantitativePair Maynard.QuantitativeBridge

/-- The first prime endpoints of actual consecutive gaps `d` in `(X,3X]`. -/
noncomputable def gapPrimes (X d : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Ioc X (3 * X)).filter (fun p => p.Prime ∧ (p + d).Prime ∧
    ∀ a : ℕ, p < a → a < p + d → ¬ a.Prime)

/-- Uniform positive coefficient, independent of tuple, scale family, and
fixed modulus. -/
noncomputable def pairCountConstant : ℝ := countConstant / (395 : ℝ) ^ 2

theorem pairCountConstant_pos : 0 < pairCountConstant := by
  exact div_pos countConstant_pos (by norm_num)

/-- The lower bound used at every matched scale. -/
noncomputable def gapCountLower (X : ℕ) : ℝ :=
  pairCountConstant * (X : ℝ) / logScale (3 * X) ^ countExponent 395

theorem gapCountLower_pos {X : ℕ} (hX : 0 < X) : 0 < gapCountLower X := by
  have hXr : (0 : ℝ) < X := by exact_mod_cast hX
  have hlog : 0 < logScale (3 * X) := by have := logScale_ge_one (3 * X); linarith
  exact div_pos (mul_pos pairCountConstant_pos hXr) (pow_pos hlog _)

theorem gapAt_of_positive_count {X d : ℕ} (h : 0 < (gapPrimes X d).card) : GapAt X d := by
  obtain ⟨p, hp⟩ := Finset.card_pos.mp h
  have hp' : p ∈ Finset.Ioc X (3 * X) ∧ p.Prime ∧ (p + d).Prime ∧
      ∀ a : ℕ, p < a → a < p + d → ¬ a.Prime := by
    simpa only [gapPrimes, Finset.mem_filter] using hp
  exact ⟨p, (Finset.mem_Ioc.mp hp'.1).1, (Finset.mem_Ioc.mp hp'.1).2,
    hp'.2.1, hp'.2.2.1, hp'.2.2.2⟩

theorem gapAt_of_count_lower {X d : ℕ} (hX : 0 < X)
    (hcount : gapCountLower X ≤ ((gapPrimes X d).card : ℝ)) : GapAt X d := by
  have hpos : (0 : ℝ) < ((gapPrimes X d).card : ℝ) := (gapCountLower_pos hX).trans_le hcount
  apply gapAt_of_positive_count
  exact_mod_cast hpos

/-- A fixed pair of shift coordinates maps injectively from translations to
first prime endpoints of the corresponding *raw consecutive* gap. -/
theorem pairBases_card_le_gapPrimes {k : ℕ} (X : ℕ) (a : Fin k → ℕ)
    (i j : Fin k) (hsize : a i ≤ X) :
    (pairBases X a i j).card ≤ (gapPrimes X (a j - a i)).card := by
  classical
  let P := pairBases X a i j
  let g : ℕ → ℕ := fun n => n + a i
  have hinj : Set.InjOn g P := by
    intro n hn m hm heq
    exact Nat.add_right_cancel heq
  have hsub : P.image g ⊆ gapPrimes X (a j - a i) := by
    intro p hp
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hp
    have hn' : n ∈ Finset.Ioc X (2 * X) ∧ ConsecutiveEndpoints X (a i) (a j) n := by
      simpa only [P, pairBases, Finset.mem_filter] using hn
    have hnlow := (Finset.mem_Ioc.mp hn'.1).1
    have hnhi := (Finset.mem_Ioc.mp hn'.1).2
    have hlt := hn'.2.2.2.1
    have hp1 := hn'.2.2.2.2.1
    have hp2 := hn'.2.2.2.2.2.1
    have hvoid := hn'.2.2.2.2.2.2
    have hend : n + a i + (a j - a i) = n + a j := by omega
    have hI : n + a i ∈ Finset.Ioc X (3 * X) := Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
    have hprime2 : (n + a i + (a j - a i)).Prime := by simpa only [hend] using hp2
    have hno : ∀ z : ℕ, n + a i < z → z < n + a i + (a j - a i) → ¬ z.Prime := by
      intro z hz1 hz2
      apply hvoid z hz1
      simpa only [hend] using hz2
    simpa only [gapPrimes, Finset.mem_filter] using ⟨hI, hp1, hprime2, hno⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_iff.mpr hinj] at hcard
  exact hcard

/-- An indexed edge whose corresponding exact gap has many first-prime
occurrences in the given scale. -/
def CountEdge {m : ℕ} (a : Fin m → ℕ) (X : ℕ) (e : Finset (Fin m)) : Prop :=
  ∃ i j : Fin m, i < j ∧ e = {i, j} ∧
    gapCountLower X ≤ ((gapPrimes X (a j - a i)).card : ℝ)

/-- Quantitative analogue of the moving 395-subtuple Ramsey hypothesis. -/
theorem count_moving_eventually_hits {m r : ℕ}
    (h : ℕ → Fin m → ℕ) (f : Fin r → ℕ → ℕ)
    (hf : ∀ s, Tendsto (f s) atTop atTop)
    (hmono : ∀ᶠ t : ℕ in atTop, StrictMono (h t))
    (hdiv : ∀ᶠ t : ℕ in atTop, ∀ i, Nat.factorial 395 ∣ h t i)
    (hsep : ∀ᶠ t : ℕ in atTop, ∀ s, SeparatesDifferences (h t) (wheel (f s t)))
    (hwidth : ∀ᶠ t : ℕ in atTop, ∀ s i,
      (h t i : ℝ) ≤ sixthWindow * Real.log (f s t : ℝ))
    (hsize : ∀ᶠ t : ℕ in atTop, ∀ s i, h t i ≤ f s t) :
    ∀ᶠ t : ℕ in atTop, ∀ s : Fin r,
      Hits 395 (CountEdge (h t) (f s t)) Finset.univ := by
  classical
  have hdetect : ∀ᶠ t : ℕ in atTop, ∀ s : Fin r,
      ∀ a : Fin 395 → ℕ,
        SeparatesDifferences a (wheel (f s t)) → Function.Injective a →
        Admissible (Finset.univ.image a) →
        (tupleWidth a : ℝ) ≤ sixthWindow * Real.log (f s t : ℝ) →
        countConstant * (f s t : ℝ) / logScale (3 * f s t) ^ countExponent 395 ≤
          ((consecutiveBases (Finset.Ioc (f s t) (2 * f s t)) a).card : ℝ) := by
    apply Filter.eventually_all.mpr
    intro s
    exact (hf s).eventually eventually_uniform_short_count
  have hpositive : ∀ᶠ t : ℕ in atTop, ∀ s : Fin r, 0 < f s t := by
    apply Filter.eventually_all.mpr
    intro s
    exact (hf s).eventually_gt_atTop 0
  filter_upwards [hdetect, hpositive, hmono, hdiv, hsep, hwidth, hsize]
    with t ht hpos hm hd hs hw hz
  intro s U _ hU
  let e : Fin 395 ≃ U := (Finset.equivFinOfCardEq hU).symm
  let a : Fin 395 → ℕ := fun i => h t (e i).1
  have hainj : Function.Injective a := by
    intro i j hij
    apply e.injective
    apply Subtype.ext
    exact hm.injective hij
  have hcard : (Finset.univ.image a).card = 395 := by
    rw [Finset.card_image_of_injective _ hainj]
    simp
  have hadm : Admissible (Finset.univ.image a) := by
    apply Maynard.Admissible.factorial_multiples_admissible 395 _ hcard
    intro v hv
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
    exact hd (e i).1
  have hasep : SeparatesDifferences a (wheel (f s t)) := by
    intro i j hij p hp hdist
    have hneq : (e i).1 ≠ (e j).1 := by
      intro he
      exact hij (e.injective (Subtype.ext he))
    exact hs s (e i).1 (e j).1 hneq p hp hdist
  have hnonempty : (Finset.univ : Finset (Fin 395)).Nonempty :=
    ⟨⟨0, by norm_num⟩, Finset.mem_univ _⟩
  obtain ⟨i₀, hi₀, hmax⟩ := Finset.exists_mem_eq_sup
    (Finset.univ : Finset (Fin 395)) hnonempty a
  have hawidth : (tupleWidth a : ℝ) ≤ sixthWindow * Real.log (f s t : ℝ) := by
    change ((Finset.univ.sup a : ℕ) : ℝ) ≤ _
    rw [hmax]
    exact hw s (e i₀).1
  have htotal := ht s a hasep hainj hadm hawidth
  obtain ⟨ij, hij⟩ := exists_pair_card_ge (by norm_num : 0 < 395) (f s t) a
  have hreal : ((consecutiveBases (Finset.Ioc (f s t) (2 * f s t)) a).card : ℝ) ≤
      (395 : ℝ) ^ 2 * ((pairBases (f s t) a ij.1 ij.2).card : ℝ) := by
    exact_mod_cast hij
  have hpair : gapCountLower (f s t) ≤ ((pairBases (f s t) a ij.1 ij.2).card : ℝ) := by
    change (countConstant / (395 : ℝ) ^ 2) * (f s t : ℝ) /
      logScale (3 * f s t) ^ countExponent 395 ≤ _
    have hbig := htotal.trans hreal
    have hc : (0 : ℝ) < (395 : ℝ) ^ 2 := by norm_num
    have he : (countConstant / (395 : ℝ) ^ 2) * (f s t : ℝ) /
        logScale (3 * f s t) ^ countExponent 395 =
        (countConstant * (f s t : ℝ) / logScale (3 * f s t) ^ countExponent 395) /
          (395 : ℝ) ^ 2 := by ring
    rw [he]
    exact (div_le_iff₀ hc).2 (by simpa only [mul_comm] using hbig)
  have hpairpos : 0 < (pairBases (f s t) a ij.1 ij.2).card := by
    have hr : (0 : ℝ) < ((pairBases (f s t) a ij.1 ij.2).card : ℝ) :=
      (gapCountLower_pos (hpos s)).trans_le hpair
    exact_mod_cast hr
  obtain ⟨n, hn⟩ := Finset.card_pos.mp hpairpos
  have hn' : n ∈ Finset.Ioc (f s t) (2 * f s t) ∧
      ConsecutiveEndpoints (f s t) (a ij.1) (a ij.2) n := by
    simpa only [pairBases, Finset.mem_filter] using hn
  have hshift : a ij.1 < a ij.2 := hn'.2.2.2.1
  have hindex : (e ij.1).1 < (e ij.2).1 := (hm.lt_iff_lt).mp hshift
  have hsize' : a ij.1 ≤ f s t := hz s (e ij.1).1
  have hcountsNat := pairBases_card_le_gapPrimes (f s t) a ij.1 ij.2 hsize'
  have hcounts : ((pairBases (f s t) a ij.1 ij.2).card : ℝ) ≤
      ((gapPrimes (f s t) (a ij.2 - a ij.1)).card : ℝ) := by exact_mod_cast hcountsNat
  refine ⟨{(e ij.1).1, (e ij.2).1}, ?_, ?_, (e ij.1).1, (e ij.2).1,
    hindex, rfl, ?_⟩
  · simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨(e ij.1).2, (e ij.2).2⟩
  · simp [ne_of_lt hindex]
  · exact hpair.trans hcounts

/-- One moving indexed edge has the quantitative count at every scale on a
cofinal set of common parameters. -/
theorem count_moving_fixed_pair {m r : ℕ}
    (h : ℕ → Fin m → ℕ) (f : Fin r → ℕ → ℕ) (hm : budget 395 r ≤ m)
    (hf : ∀ s, Tendsto (f s) atTop atTop)
    (hmono : ∀ᶠ t : ℕ in atTop, StrictMono (h t))
    (hdiv : ∀ᶠ t : ℕ in atTop, ∀ i, Nat.factorial 395 ∣ h t i)
    (hsep : ∀ᶠ t : ℕ in atTop, ∀ s, SeparatesDifferences (h t) (wheel (f s t)))
    (hwidth : ∀ᶠ t : ℕ in atTop, ∀ s i,
      (h t i : ℝ) ≤ sixthWindow * Real.log (f s t : ℝ))
    (hsize : ∀ᶠ t : ℕ in atTop, ∀ s i, h t i ≤ f s t) :
    ∃ i j : Fin m, i < j ∧ ∃ᶠ t : ℕ in atTop, ∀ s : Fin r,
      gapCountLower (f s t) ≤ ((gapPrimes (f s t) (h t j - h t i)).card : ℝ) := by
  classical
  have hevent : ∀ᶠ t : ℕ in atTop,
      ∃ e : Finset (Fin m), e.card = 2 ∧
        ∀ s : Fin r, CountEdge (h t) (f s t) e := by
    filter_upwards [count_moving_eventually_hits h f hf hmono hdiv hsep hwidth hsize] with t ht
    let ps : List (Finset (Fin m) → Prop) :=
      List.ofFn (fun s : Fin r => CountEdge (h t) (f s t))
    have hc : budget 395 ps.length ≤ (Finset.univ : Finset (Fin m)).card := by
      simpa [ps] using hm
    have hh : ∀ P ∈ ps, Hits 395 P Finset.univ := by
      intro P hP
      obtain ⟨s, rfl⟩ := List.mem_ofFn.mp hP
      exact ht s
    obtain ⟨e, _, he2, hall⟩ := common_edge_of_finite_hits ps Finset.univ hc hh
    refine ⟨e, he2, ?_⟩
    intro s
    exact hall (CountEdge (h t) (f s t)) (List.mem_ofFn.mpr ⟨s, rfl⟩)
  obtain ⟨e, he⟩ := Filter.frequently_exists.mp hevent.frequently
  obtain ⟨t, ht⟩ := he.exists
  obtain ⟨x, y, hxy, hpair⟩ := Finset.card_eq_two.mp ht.1
  rcases lt_or_gt_of_ne hxy with hxylt | hyxlt
  · refine ⟨x, y, hxylt, ?_⟩
    apply he.mono
    intro t ht s
    obtain ⟨u, v, huv, heuv, hp⟩ := ht.2 s
    have heq : ({x, y} : Finset (Fin m)) = {u, v} := hpair.symm.trans heuv
    obtain ⟨rfl, rfl⟩ := ordered_pair_of_same_edge hxylt huv heq
    exact hp
  · have hpair' : e = {y, x} := by simpa [Finset.pair_comm] using hpair
    refine ⟨y, x, hyxlt, ?_⟩
    apply he.mono
    intro t ht s
    obtain ⟨u, v, huv, heuv, hp⟩ := ht.2 s
    have heq : ({y, x} : Finset (Fin m)) = {u, v} := hpair'.symm.trans heuv
    obtain ⟨rfl, rfl⟩ := ordered_pair_of_same_edge hyxlt huv heq
    exact hp

#print axioms pairBases_card_le_gapPrimes
#print axioms count_moving_fixed_pair

end SyncAmplification5
