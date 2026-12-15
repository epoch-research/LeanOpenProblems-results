import Submission.Erdos975HooleyWindow975

/-!
# Finite gcd-overlap inequality for two divisor windows

This file formalizes the finite `Δ₂² ≤ ∑ Δ₃` mechanism using real
multiplicative windows.  The analytic prime-copy matching, polynomial sieve,
and mean estimates in the accompanying research note are not formalized here.
This file does not import or prove the admitted specification.
-/

open Finset

namespace Erdos975OverlapWindow975

open Erdos975HooleyWindow975

/-- Ordered divisor pairs with product dividing `m`, each in a prescribed
multiplicative window. -/
noncomputable def doubleWindow (m : ℕ) (t u c : ℝ) : Finset (ℕ × ℕ) :=
  (m.divisors.product m.divisors).filter (fun ab =>
    ab.1 * ab.2 ∣ m ∧ t < (ab.1 : ℝ) ∧ (ab.1 : ℝ) ≤ c * t ∧
      u < (ab.2 : ℝ) ∧ (ab.2 : ℝ) ≤ c * u)

/-- Counts attainable by a pair of positive window centers. -/
noncomputable def doubleCounts (c : ℝ) (m : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (m.divisors.card * m.divisors.card + 1)).filter (fun k =>
    ∃ t u : ℝ, 0 < t ∧ 0 < u ∧ (doubleWindow m t u c).card = k)

/-- Finite maximum of the two-dimensional window count. -/
noncomputable def doubleDelta (c : ℝ) (m : ℕ) : ℕ :=
  (doubleCounts c m).sup id

/-- Every actual pair window is bounded by the corresponding finite maximum. -/
theorem double_count_le_delta (c : ℝ) (m : ℕ) (t u : ℝ)
    (ht : 0 < t) (hu : 0 < u) :
    (doubleWindow m t u c).card ≤ doubleDelta c m := by
  classical
  apply Finset.le_sup (f := id)
  apply Finset.mem_filter.mpr
  constructor
  · apply Finset.mem_range.mpr
    have hle := Finset.card_le_card (Finset.filter_subset
      (fun ab : ℕ × ℕ =>
        ab.1 * ab.2 ∣ m ∧ t < (ab.1 : ℝ) ∧ (ab.1 : ℝ) ≤ c * t ∧
          u < (ab.2 : ℝ) ∧ (ab.2 : ℝ) ≤ c * u)
      (m.divisors.product m.divisors))
    change (doubleWindow m t u c).card ≤
      (m.divisors.product m.divisors).card at hle
    have hle' : (doubleWindow m t u c).card ≤
        m.divisors.card * m.divisors.card := by
      calc
        _ ≤ (m.divisors.product m.divisors).card := hle
        _ = m.divisors.card * m.divisors.card := Finset.card_product _ _
    change (doubleWindow m t u c).card < m.divisors.card * m.divisors.card + 1
    exact Nat.lt_succ_of_le hle'
  · exact ⟨t, u, ht, hu, rfl⟩

/-- The quotients by the gcd have a product dividing the corresponding
quotient of any common multiple. -/
theorem gcd_quotients_product_dvd (m a b : ℕ) (ha : 0 < a)
    (ham : a ∣ m) (hbm : b ∣ m) :
    (a / a.gcd b) * (b / a.gcd b) ∣ m / a.gcd b := by
  let g := a.gcd b
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_left b ha
  have hga : g ∣ a := Nat.gcd_dvd_left a b
  have hgb : g ∣ b := Nat.gcd_dvd_right a b
  have hgm : g ∣ m := hga.trans ham
  have hleft : g * (a / g) = a := Nat.mul_div_cancel' hga
  have hright : g * (b / g) = b := Nat.mul_div_cancel' hgb
  have hab : g * ((a / g) * (b / g)) = a.lcm b := by
    apply Nat.eq_of_mul_eq_mul_left hgpos
    calc
      g * (g * ((a / g) * (b / g))) = (g * (a / g)) * (g * (b / g)) := by ring
      _ = a * b := by rw [hleft, hright]
      _ = g * a.lcm b := by simpa [g] using (Nat.gcd_mul_lcm a b).symm
  apply (Nat.dvd_div_iff_mul_dvd hgm).2
  rw [hab]
  exact Nat.lcm_dvd ham hbm

/-- On a fixed gcd fiber, dividing both components by the gcd is an
injection into a two-dimensional divisor window. -/
theorem gcd_fiber_card_le_doubleDelta (m g : ℕ) (t c : ℝ) (ht : 0 < t)
    (hm : 0 < m) (hg : g ∈ m.divisors) :
    (((divisorWindow m t c).product (divisorWindow m t c)).filter
      (fun ab => ab.1.gcd ab.2 = g)).card ≤ doubleDelta c (m / g) := by
  classical
  have hgpos : 0 < g := Nat.pos_of_mem_divisors hg
  have hgdiv : g ∣ m := (Nat.mem_divisors.mp hg).1
  have hqpos : 0 < m / g := Nat.div_pos (Nat.le_of_dvd hm hgdiv) hgpos
  have hgR : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hgpos
  let s := ((divisorWindow m t c).product (divisorWindow m t c)).filter
      (fun ab => ab.1.gcd ab.2 = g)
  have hmap : s.card ≤ (doubleWindow (m / g) (t / g) (t / g) c).card := by
    apply Finset.card_le_card_of_injOn (fun ab : ℕ × ℕ => (ab.1 / g, ab.2 / g))
    · intro ab hab
      have hab' := Finset.mem_filter.mp hab
      have hmem := Finset.mem_product.mp hab'.1
      have ha := Finset.mem_filter.mp hmem.1
      have hb := Finset.mem_filter.mp hmem.2
      have hadiv : ab.1 ∣ m := (Nat.mem_divisors.mp ha.1).1
      have hbdiv : ab.2 ∣ m := (Nat.mem_divisors.mp hb.1).1
      have hapos : 0 < ab.1 := Nat.pos_of_mem_divisors ha.1
      have hga : g ∣ ab.1 := by simpa [← hab'.2] using Nat.gcd_dvd_left ab.1 ab.2
      have hgb : g ∣ ab.2 := by simpa [← hab'.2] using Nat.gcd_dvd_right ab.1 ab.2
      have hprod : (ab.1 / g) * (ab.2 / g) ∣ m / g := by
        simpa [hab'.2] using gcd_quotients_product_dvd m ab.1 ab.2 hapos hadiv hbdiv
      have haquot : ab.1 / g ∣ m / g := (Nat.dvd_mul_right _ _).trans hprod
      have hbquot : ab.2 / g ∣ m / g := (Nat.dvd_mul_left _ _).trans hprod
      have hfac_a : (g : ℝ) * (ab.1 / g : ℕ) = (ab.1 : ℝ) := by
        exact_mod_cast Nat.mul_div_cancel' hga
      have hfac_b : (g : ℝ) * (ab.2 / g : ℕ) = (ab.2 : ℝ) := by
        exact_mod_cast Nat.mul_div_cancel' hgb
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨haquot, by omega⟩,
          Nat.mem_divisors.mpr ⟨hbquot, by omega⟩⟩, hprod, ?_, ?_, ?_, ?_⟩
      · apply (div_lt_iff₀ hgR).2
        simpa [mul_comm, hfac_a] using ha.2.1
      · have hx : ((ab.1 / g : ℕ) : ℝ) ≤ (c * t) / g := by
          apply (le_div_iff₀ hgR).2
          simpa [mul_comm, hfac_a] using ha.2.2
        simpa [mul_div_assoc] using hx
      · apply (div_lt_iff₀ hgR).2
        simpa [mul_comm, hfac_b] using hb.2.1
      · have hx : ((ab.2 / g : ℕ) : ℝ) ≤ (c * t) / g := by
          apply (le_div_iff₀ hgR).2
          simpa [mul_comm, hfac_b] using hb.2.2
        simpa [mul_div_assoc] using hx
    · intro ab hab cd hcd heq
      have hab' := Finset.mem_filter.mp hab
      have hcd' := Finset.mem_filter.mp hcd
      have ha : g ∣ ab.1 := by simpa [← hab'.2] using Nat.gcd_dvd_left ab.1 ab.2
      have hb : g ∣ ab.2 := by simpa [← hab'.2] using Nat.gcd_dvd_right ab.1 ab.2
      have hc : g ∣ cd.1 := by simpa [← hcd'.2] using Nat.gcd_dvd_left cd.1 cd.2
      have hd : g ∣ cd.2 := by simpa [← hcd'.2] using Nat.gcd_dvd_right cd.1 cd.2
      have h1 : ab.1 / g = cd.1 / g := congrArg Prod.fst heq
      have h2 : ab.2 / g = cd.2 / g := congrArg Prod.snd heq
      apply Prod.ext
      · calc
          ab.1 = g * (ab.1 / g) := (Nat.mul_div_cancel' ha).symm
          _ = g * (cd.1 / g) := by rw [h1]
          _ = cd.1 := Nat.mul_div_cancel' hc
      · calc
          ab.2 = g * (ab.2 / g) := (Nat.mul_div_cancel' hb).symm
          _ = g * (cd.2 / g) := by rw [h2]
          _ = cd.2 := Nat.mul_div_cancel' hd
  exact hmap.trans (double_count_le_delta c (m / g) (t / g) (t / g)
    (div_pos ht hgR) (div_pos ht hgR))

/-- Each fixed divisor window satisfies the gcd-overlap moment bound. -/
theorem window_count_square_le_overlap (m : ℕ) (t c : ℝ)
    (hm : 0 < m) (ht : 0 < t) :
    (divisorWindow m t c).card * (divisorWindow m t c).card ≤
      ∑ g ∈ m.divisors, doubleDelta c (m / g) := by
  classical
  let s := (divisorWindow m t c).product (divisorWindow m t c)
  have hmaps : Set.MapsTo (fun ab : ℕ × ℕ => ab.1.gcd ab.2)
      (↑s : Set (ℕ × ℕ)) (↑m.divisors : Set ℕ) := by
    intro ab hab
    have hmem := Finset.mem_product.mp hab
    have ha := (Nat.mem_divisors.mp (Finset.mem_filter.mp hmem.1).1).1
    have hg : ab.1.gcd ab.2 ∣ m := (Nat.gcd_dvd_left _ _).trans ha
    exact Nat.mem_divisors.mpr ⟨hg, by omega⟩
  calc
    (divisorWindow m t c).card * (divisorWindow m t c).card = s.card := by
      exact (Finset.card_product _ _).symm
    _ = ∑ g ∈ m.divisors, (s.filter (fun ab => ab.1.gcd ab.2 = g)).card :=
      Finset.card_eq_sum_card_fiberwise hmaps
    _ ≤ ∑ g ∈ m.divisors, doubleDelta c (m / g) := by
      apply Finset.sum_le_sum
      intro g hg
      exact gcd_fiber_card_le_doubleDelta m g t c ht hm hg

/-- The square of the maximal single-window count is bounded by the sum of
maximal double-window counts over gcd divisors. -/
theorem windowDelta_square_le_overlap (m : ℕ) (c : ℝ) (hm : 0 < m) :
    windowDelta c m * windowDelta c m ≤
      ∑ g ∈ m.divisors, doubleDelta c (m / g) := by
  classical
  have hcard : (divisorWindow m 1 c).card ≤ m.divisors.card :=
    Finset.card_le_card (Finset.filter_subset _ _)
  have hne : (windowCounts c m).Nonempty := by
    refine ⟨(divisorWindow m 1 c).card, ?_⟩
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hcard), ?_⟩
    exact ⟨1, by norm_num, rfl⟩
  have hmaxmem := Finset.max'_mem (windowCounts c m) hne
  have heq : windowDelta c m = (windowCounts c m).max' hne := by
    apply Nat.le_antisymm
    · apply Finset.sup_le
      intro b hb
      exact Finset.le_max' (windowCounts c m) b hb
    · exact Finset.le_sup (f := id) hmaxmem
  obtain ⟨t, ht, hcount⟩ := (Finset.mem_filter.mp hmaxmem).2
  rw [heq, ← hcount]
  exact window_count_square_le_overlap m t c hm ht

#print axioms double_count_le_delta
#print axioms gcd_quotients_product_dvd
#print axioms gcd_fiber_card_le_doubleDelta
#print axioms window_count_square_le_overlap
#print axioms windowDelta_square_le_overlap

end Erdos975OverlapWindow975
