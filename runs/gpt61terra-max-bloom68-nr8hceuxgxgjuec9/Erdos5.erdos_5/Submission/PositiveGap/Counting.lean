import Submission.PositiveGap.Sieve

/-!
# Finite and asymptotic counts of close prime pairs

We count all pairs, not just consecutive pairs.  Every close pair is contained
in many shifted logarithmic windows; those translated two-point tuples are
injected into the summands of the unweighted sieve mass.
-/

open Filter Real Finset
open scoped Topology BigOperators
set_option maxHeartbeats 10000000

namespace PositiveGap.Counting

open PositiveGap.Sieve GPY.Detector GPY.DivisorExpansion GPY.MixedCombination
open GPY.CombinedMoments GPY.CombinedLocalScaling GPY.CombinedLocal GPY.HighSmoothTail
open GPY.Bridge GPY.CombinedMomentLimits GPY.ScaleBounds GPY.MomentComponents

/-- Ordered prime pairs in the dyadic interval, excluding a window-width
boundary at the left.  The second prime may exceed the dyadic endpoint. -/
noncomputable def closePairs (X H : ℕ) : Finset (ℕ × ℕ) := by
  classical
  exact (((Finset.Ioc (X + H) (2 * X)) ×ˢ (Finset.Ioc 0 (2 * X + H))).filter
    fun pq => pq.1.Prime ∧ pq.2.Prime ∧ pq.1 < pq.2 ∧ 2 * (pq.2 - pq.1) ≤ H)

/-- Two prime shifts in a window based at an integer in the dyadic interval. -/
noncomputable def primeWindows (X H : ℕ) : Finset (ℕ × Finset ℕ) := by
  classical
  exact (((Finset.Ioc X (2 * X)) ×ˢ ((Finset.Icc 1 H).powersetCard 2)).filter
    fun ns => ∀ h ∈ ns.2, (ns.1 + h).Prime)

theorem pair_set_injective {a b c d : ℕ} (hab : a < b) (hcd : c < d)
    (h : ({a, b} : Finset ℕ) = {c, d}) : a = c ∧ b = d := by
  have ha : a = c ∨ a = d := by
    have hm : a ∈ ({c, d} : Finset ℕ) := h ▸ Finset.mem_insert_self a {b}
    simpa using hm
  have hc : c = a ∨ c = b := by
    have hm : c ∈ ({a, b} : Finset ℕ) := h.symm ▸ Finset.mem_insert_self c {d}
    simpa using hm
  have hb : b = c ∨ b = d := by
    have hm0 : b ∈ ({a, b} : Finset ℕ) := by simp
    have hm : b ∈ ({c, d} : Finset ℕ) := h ▸ hm0
    simpa using hm
  omega

/-- Sliding each pair through the first half of a window gives distinct
window/tuple pairs. -/
theorem closePairs_sliding_le (X H : ℕ) :
    (closePairs X H).card * (H / 2) ≤ (primeWindows X H).card := by
  classical
  let A := (closePairs X H) ×ˢ (Finset.Icc 1 (H / 2))
  let f : (ℕ × ℕ) × ℕ → ℕ × Finset ℕ := fun pk =>
    (pk.1.1 - pk.2, {pk.2, pk.2 + (pk.1.2 - pk.1.1)})
  have hmap : Set.MapsTo f A (primeWindows X H) := by
    intro pk hpk
    have hmem := Finset.mem_product.mp hpk
    have hpq := Finset.mem_filter.mp hmem.1
    have hprod := Finset.mem_product.mp hpq.1
    have hp := Finset.mem_Ioc.mp hprod.1
    have hq := Finset.mem_Ioc.mp hprod.2
    have hprops := hpq.2
    have hk := Finset.mem_Icc.mp hmem.2
    have hk2 : 2 * pk.2 ≤ H := by omega
    have hdiff : 0 < pk.1.2 - pk.1.1 := by omega
    have hsum : pk.2 + (pk.1.2 - pk.1.1) ≤ H := by omega
    have hfirst : pk.1.1 - pk.2 + pk.2 = pk.1.1 := by omega
    have hsecond : pk.1.1 - pk.2 + (pk.2 + (pk.1.2 - pk.1.1)) = pk.1.2 := by omega
    apply Finset.mem_filter.mpr
    constructor
    · apply Finset.mem_product.mpr
      constructor
      · apply Finset.mem_Ioc.mpr
        dsimp [f]
        omega
      · apply Finset.mem_powersetCard.mpr
        constructor
        · intro h hh
          simp only [f, Finset.mem_insert, Finset.mem_singleton] at hh
          simp only [Finset.mem_Icc]
          rcases hh with rfl | rfl <;> omega
        · dsimp [f]
          rw [Finset.card_insert_of_notMem]
          · simp
          · simp only [Finset.mem_singleton]
            omega
    · intro h hh
      simp only [f, Finset.mem_insert, Finset.mem_singleton] at hh ⊢
      rcases hh with rfl | rfl
      · simpa only [hfirst] using hprops.1
      · simpa only [hsecond] using hprops.2.1
  have hinj : Set.InjOn f A := by
    intro pk hpk pl hpl heq
    have hpkp := (Finset.mem_filter.mp (Finset.mem_product.mp hpk).1).2
    have hplp := (Finset.mem_filter.mp (Finset.mem_product.mp hpl).1).2
    have hpkK := Finset.mem_Icc.mp (Finset.mem_product.mp hpk).2
    have hplK := Finset.mem_Icc.mp (Finset.mem_product.mp hpl).2
    have hpkRange := Finset.mem_Ioc.mp (Finset.mem_product.mp
      (Finset.mem_filter.mp (Finset.mem_product.mp hpk).1).1).1
    have hplRange := Finset.mem_Ioc.mp (Finset.mem_product.mp
      (Finset.mem_filter.mp (Finset.mem_product.mp hpl).1).1).1
    have hfst : pk.1.1 - pk.2 = pl.1.1 - pl.2 := congrArg Prod.fst heq
    have hsnd : ({pk.2, pk.2 + (pk.1.2 - pk.1.1)} : Finset ℕ) =
        {pl.2, pl.2 + (pl.1.2 - pl.1.1)} := congrArg Prod.snd heq
    have hpair := pair_set_injective (by omega : pk.2 < pk.2 + (pk.1.2 - pk.1.1))
      (by omega : pl.2 < pl.2 + (pl.1.2 - pl.1.1)) hsnd
    have hpk2 : 2 * pk.2 ≤ H := by omega
    have hpl2 : 2 * pl.2 ≤ H := by omega
    have hpk_le : pk.2 ≤ pk.1.1 := by omega
    have hpl_le : pl.2 ≤ pl.1.1 := by omega
    have hp_eq : pk.1.1 = pl.1.1 := by omega
    have hq_eq : pk.1.2 = pl.1.2 := by omega
    exact Prod.ext (Prod.ext hp_eq hq_eq) hpair.1
  have hcard := Finset.card_le_card_of_injOn f hmap hinj
  simpa [A, Finset.card_product, Nat.card_Icc] using hcard

/-- Every prime window contributes `(log R)^4` to the total sieve mass. -/
theorem primeWindows_le_mass (X H R : ℕ) (hR : 2 ≤ R) (hRX : R ≤ X) :
    ((primeWindows X H).card : ℝ) * Real.log (R : ℝ) ^ 4 ≤ PositiveGap.Sieve.mass X H R := by
  classical
  let T := (Finset.Ioc X (2 * X)) ×ˢ ((Finset.Icc 1 H).powersetCard 2)
  let w : ℕ × Finset ℕ → ℝ := fun ns =>
    (combinedTruncated R ns.2 singletonIndex degree coefficient ns.1) ^ 2
  have hsub : primeWindows X H ⊆ T := Finset.filter_subset _ _
  have hw (ns : ℕ × Finset ℕ) (hns : ns ∈ primeWindows X H) :
      w ns = Real.log (R : ℝ) ^ 4 := by
    have hmem := Finset.mem_filter.mp hns
    have hp := Finset.mem_product.mp hmem.1
    have hn := Finset.mem_Ioc.mp hp.1
    have hs := Finset.mem_powersetCard.mp hp.2
    have hbig : ∀ h ∈ ns.2, R < ns.1 + h := by
      intro h hh
      have hhi := Finset.mem_Icc.mp (hs.1 hh)
      omega
    have hscore := combinedTruncated_eq_log_sq hR hs.2 hbig hmem.2
    dsimp [w]
    rw [hscore, ← pow_mul]
  have hsum : (∑ ns ∈ primeWindows X H, w ns) =
      ((primeWindows X H).card : ℝ) * Real.log (R : ℝ) ^ 4 := by
    calc
      _ = ∑ _ns ∈ primeWindows X H, Real.log (R : ℝ) ^ 4 :=
        Finset.sum_congr rfl (fun ns hns => hw ns hns)
      _ = _ := by simp
  have hmass : (∑ ns ∈ T, w ns) = PositiveGap.Sieve.mass X H R := by
    unfold T w PositiveGap.Sieve.mass combinedMass combinedAggregateWeight
    rw [Finset.sum_product]
  rw [← hsum, ← hmass]
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub (by
    intro ns hns hnot
    dsimp [w]
    exact sq_nonneg _)

/-- Finite close-pair count controlled by the explicit two-shift mass. -/
theorem closePairs_mul_log_four_le_mass (X H R : ℕ) (hR : 2 ≤ R) (hRX : R ≤ X) :
    ((closePairs X H).card : ℝ) * (H / 2 : ℕ) * Real.log (R : ℝ) ^ 4 ≤ PositiveGap.Sieve.mass X H R := by
  have hcount : ((closePairs X H).card : ℝ) * (H / 2 : ℕ) ≤ (primeWindows X H).card := by
    exact_mod_cast closePairs_sliding_le X H
  have hmul := mul_le_mul_of_nonneg_right hcount (pow_nonneg (Real.log_natCast_nonneg R) 4)
  exact hmul.trans (primeWindows_le_mass X H R hR hRX)

/-- A uniform-in-`eta` constant bounds the number of close prime pairs in a
logarithmic window.  The threshold in `X` may depend on `eta`. -/
theorem eventually_closePairs_le (eta : ℝ) (heta : 0 < eta) :
    ∀ᶠ X : ℕ in atTop,
      ((closePairs X (window eta X)).card : ℝ) ≤
        (1024 * massBound) * eta * (X : ℝ) / Real.log (X : ℝ) := by
  have hlogratio := tendsto_level_log_ratio (1 / 8) (by norm_num)
  have hratio := hlogratio.eventually (Ioi_mem_nhds
    (show (1 / 16 : ℝ) < (1 / 4 : ℝ) - 1 / 8 by norm_num))
  have hwindow := (GPY.GallagherAddShift.tendsto_window_atTop eta heta).eventually_ge_atTop 2
  filter_upwards [eventually_mass_le eta heta, hratio, hwindow,
      eventually_combined_sizes eta (1 / 8) heta (by norm_num), eventually_ge_atTop 2]
    with X hmass hratio hH hsize hX
  let H := window eta X
  let R := level (1 / 8) X
  let L : ℝ := Real.log (X : ℝ)
  let r : ℝ := Real.log (R : ℝ)
  let a : ℝ := (closePairs X H).card
  let h : ℝ := H
  let t : ℝ := ((H / 2 : ℕ) : ℝ)
  let x : ℝ := X
  let K : ℝ := massBound
  have hXpos : 0 < x := by dsimp [x]; exact_mod_cast (show 0 < X by omega)
  have hLpos : 0 < L := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  have hR : 2 ≤ R := hsize.2.2
  have hrpos : 0 < r := Real.log_pos (by exact_mod_cast (show 1 < R by omega))
  have hKpos : 0 < K := massBound_pos
  have hapos : 0 ≤ a := by dsimp [a]; positivity
  have hhpos : 0 < h := by dsimp [h, H]; exact_mod_cast (show 0 < window eta X by omega)
  have htpos : 0 ≤ t := by dsimp [t]; positivity
  have hR2X : R ^ 2 ≤ X := level_sq_le_X (1 / 8) (by norm_num) X (by omega)
  have hRX : R ≤ X := (Nat.le_self_pow (by norm_num : 2 ≠ 0) R).trans hR2X
  have hraw := closePairs_mul_log_four_le_mass X H R hR hRX
  change a * t * r ^ 4 ≤ PositiveGap.Sieve.mass X H R at hraw
  change PositiveGap.Sieve.mass X H R ≤ K * (x * h ^ 2 * r ^ 2) at hmass
  have hcancelR : a * t * r ^ 2 ≤ K * x * h ^ 2 := by
    have hr2 : 0 < r ^ 2 := pow_pos hrpos _
    apply (mul_le_mul_iff_of_pos_right hr2).1
    calc
      (a * t * r ^ 2) * r ^ 2 = a * t * r ^ 4 := by ring
      _ ≤ PositiveGap.Sieve.mass X H R := hraw
      _ ≤ K * (x * h ^ 2 * r ^ 2) := hmass
      _ = (K * x * h ^ 2) * r ^ 2 := by ring
  have hHcomp : h ≤ 4 * t := by
    have hh : H ≤ 4 * (H / 2) := by omega
    dsimp [h, t]
    exact_mod_cast hh
  have hcancelH : a * r ^ 2 ≤ 4 * K * x * h := by
    apply (mul_le_mul_iff_of_pos_right hhpos).1
    calc
      (a * r ^ 2) * h ≤ (a * r ^ 2) * (4 * t) :=
        mul_le_mul_of_nonneg_left hHcomp (by positivity)
      _ = 4 * (a * t * r ^ 2) := by ring
      _ ≤ 4 * (K * x * h ^ 2) := mul_le_mul_of_nonneg_left hcancelR (by norm_num)
      _ = (4 * K * x * h) * h := by ring
  have hHbound : h ≤ eta * L := by
    dsimp [h, H, window, L]
    exact Nat.floor_le (mul_nonneg heta.le (Real.log_natCast_nonneg X))
  have hLr : L ≤ 16 * r := by
    change (1 / 16 : ℝ) < r / L at hratio
    have hr := (lt_div_iff₀ hLpos).1 hratio
    linarith
  have hLsq : L ^ 2 ≤ 256 * r ^ 2 := by
    have h := pow_le_pow_left₀ hLpos.le hLr 2
    nlinarith
  have hfinalmul : (a * L) * L ≤ (1024 * K * eta * x) * L := by
    calc
      (a * L) * L = a * L ^ 2 := by ring
      _ ≤ a * (256 * r ^ 2) := mul_le_mul_of_nonneg_left hLsq hapos
      _ = 256 * (a * r ^ 2) := by ring
      _ ≤ 256 * (4 * K * x * h) := mul_le_mul_of_nonneg_left hcancelH (by norm_num)
      _ ≤ 256 * (4 * K * x * (eta * L)) := by gcongr
      _ = (1024 * K * eta * x) * L := by ring
  have hfinal : a * L ≤ 1024 * K * eta * x := (mul_le_mul_iff_of_pos_right hLpos).1 hfinalmul
  change a ≤ (1024 * K) * eta * x / L
  apply (le_div_iff₀ hLpos).2
  nlinarith


#print axioms eventually_closePairs_le
#print axioms pair_set_injective
#print axioms closePairs_sliding_le
#print axioms primeWindows_le_mass
#print axioms closePairs_mul_log_four_le_mass

end PositiveGap.Counting
