import Mathlib

/-!
# Finite multiplicative divisor-window bound

The analytic average estimates for Hooley's delta function are not formalized
here.  This file proves only the finite, scale-invariant window inequality
used to place it in a submultiplicative sieve class.  It does not import the
admitted specification or prove an asymptotic.
-/

open Finset
open scoped Pointwise

namespace Erdos975HooleyWindow975

/-- Divisors of `m` in the multiplicative window `(t,c*t]`. -/
noncomputable def divisorWindow (m : ℕ) (t c : ℝ) : Finset ℕ :=
  m.divisors.filter (fun q => t < (q : ℝ) ∧ (q : ℝ) ≤ c * t)

/-- A uniform cap over every positive window center, with fixed ratio `c`. -/
def WindowCap (c : ℝ) (m B : ℕ) : Prop :=
  ∀ t : ℝ, 0 < t → (divisorWindow m t c).card ≤ B

/-- The window count on a product is at most the number of divisors of the
first factor times a uniform window cap for the second.  Coprimality is not
needed for this upper bound. -/
theorem windowCap_mul (c : ℝ) (a b B : ℕ) (hcap : WindowCap c b B) :
    WindowCap c (a * b) (a.divisors.card * B) := by
  classical
  intro t ht
  have hcover : divisorWindow (a * b) t c ⊆
      a.divisors.biUnion (fun r =>
        (divisorWindow b (t / (r : ℝ)) c).image (fun s => r * s)) := by
    intro q hq
    have hq' := Finset.mem_filter.mp hq
    have hqdiv := hq'.1
    rw [Nat.divisors_mul] at hqdiv
    obtain ⟨r, hr, s, hs, rfl⟩ := Finset.mem_mul.mp hqdiv
    have hrpos : (0 : ℝ) < (r : ℝ) := by
      exact_mod_cast Nat.pos_of_mem_divisors hr
    apply Finset.mem_biUnion.mpr
    refine ⟨r, hr, ?_⟩
    apply Finset.mem_image.mpr
    refine ⟨s, ?_, rfl⟩
    apply Finset.mem_filter.mpr
    refine ⟨hs, ?_, ?_⟩
    · apply (div_lt_iff₀ hrpos).2
      simpa [Nat.cast_mul, mul_comm] using hq'.2.1
    · have hx : (s : ℝ) ≤ (c * t) / r := by
        apply (le_div_iff₀ hrpos).2
        simpa [Nat.cast_mul, mul_comm] using hq'.2.2
      simpa [mul_div_assoc] using hx
  calc
    (divisorWindow (a * b) t c).card ≤
        (a.divisors.biUnion (fun r =>
          (divisorWindow b (t / (r : ℝ)) c).image (fun s => r * s))).card :=
      Finset.card_le_card hcover
    _ ≤ ∑ r ∈ a.divisors,
        ((divisorWindow b (t / (r : ℝ)) c).image (fun s => r * s)).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ _r ∈ a.divisors, B := by
      apply Finset.sum_le_sum
      intro r hr
      have hrpos : (0 : ℝ) < (r : ℝ) := by
        exact_mod_cast Nat.pos_of_mem_divisors hr
      exact (Finset.card_image_le).trans (hcap (t / r) (div_pos ht hrpos))
    _ = a.divisors.card * B := by simp

/-- A cap by the complete number of divisors is always available. -/
theorem windowCap_card (c : ℝ) (m : ℕ) : WindowCap c m m.divisors.card := by
  classical
  intro t ht
  exact Finset.card_le_card (Finset.filter_subset _ _)

/-- The finite set of counts attained by positive multiplicative windows.
It is finite even though the window center ranges over all positive reals. -/
noncomputable def windowCounts (c : ℝ) (m : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (m.divisors.card + 1)).filter (fun k =>
    ∃ t : ℝ, 0 < t ∧ (divisorWindow m t c).card = k)

/-- The maximal count in a multiplicative window of ratio `c`. -/
noncomputable def windowDelta (c : ℝ) (m : ℕ) : ℕ :=
  (windowCounts c m).sup id

/-- Every window count is bounded by the finite maximal count. -/
theorem window_count_le_delta (c : ℝ) (m : ℕ) (t : ℝ) (ht : 0 < t) :
    (divisorWindow m t c).card ≤ windowDelta c m := by
  classical
  apply Finset.le_sup (f := id)
  apply Finset.mem_filter.mpr
  constructor
  · apply Finset.mem_range.mpr
    have hle := Finset.card_le_card (Finset.filter_subset
      (fun q : ℕ => t < (q : ℝ) ∧ (q : ℝ) ≤ c * t) m.divisors)
    change (divisorWindow m t c).card ≤ m.divisors.card at hle
    change (divisorWindow m t c).card < m.divisors.card + 1
    exact Nat.lt_succ_of_le hle
  · exact ⟨t, ht, rfl⟩

/-- Any uniform window cap also caps the maximal count. -/
theorem windowDelta_le_of_cap (c : ℝ) (m B : ℕ) (hcap : WindowCap c m B) :
    windowDelta c m ≤ B := by
  classical
  apply Finset.sup_le
  intro k hk
  have hk' := Finset.mem_filter.mp hk
  obtain ⟨t, ht, hcount⟩ := hk'.2
  change k ≤ B
  rw [← hcount]
  exact hcap t ht

/-- The finite Hooley-type submultiplicative inequality, with arbitrary
real window ratio and without a coprimality hypothesis. -/
theorem windowDelta_mul_le (c : ℝ) (a b : ℕ) :
    windowDelta c (a * b) ≤ a.divisors.card * windowDelta c b := by
  apply windowDelta_le_of_cap
  apply windowCap_mul
  intro t ht
  exact window_count_le_delta c b t ht

/-- The maximal window count never exceeds the divisor count. -/
theorem windowDelta_le_card (c : ℝ) (m : ℕ) :
    windowDelta c m ≤ m.divisors.card :=
  windowDelta_le_of_cap c m m.divisors.card (windowCap_card c m)

#print axioms windowCap_mul
#print axioms windowCap_card
#print axioms window_count_le_delta
#print axioms windowDelta_le_of_cap
#print axioms windowDelta_mul_le
#print axioms windowDelta_le_card

end Erdos975HooleyWindow975
