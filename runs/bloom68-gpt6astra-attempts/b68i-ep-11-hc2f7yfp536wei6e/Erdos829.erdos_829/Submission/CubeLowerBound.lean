import Submission.CubeLowerPositive

/-!
# Unboundedness of the ordered nonnegative cube-sum representation count

We construct infinitely many distinct positive rational points on `u³ + v³ = 9`
using the elementary tangent recurrence. Clearing the denominators of any finite
collection produces as many distinct ordered nonnegative integer root pairs as
desired, all representing `9 * L³` for one positive integer `L`.

This rules out only a constant upper bound. It does not prove or disprove the
polylogarithmic bound in Erdős Problem 829.
-/

namespace CubeLowerBound

/-- Clearing a positive rational denominator produces a natural number. -/
theorem exists_nat_eq_mul_of_den_dvd {q : ℚ} {L : ℕ}
    (hq : 0 ≤ q) (hdiv : q.den ∣ L) : ∃ a : ℕ, (a : ℚ) = (L : ℚ) * q := by
  obtain ⟨c, rfl⟩ := hdiv
  have hnum : ((q.num.toNat : ℕ) : ℚ) = (q.num : ℚ) := by
    exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr hq)
  have hmul : (q.num : ℚ) = q * (q.den : ℚ) :=
    (div_eq_iff (by exact_mod_cast q.den_ne_zero)).mp q.num_div_den
  refine ⟨q.num.toNat * c, ?_⟩
  push_cast
  rw [hnum, hmul]
  ring

/-- Any finite collection of good indices gives that many distinct root pairs
for one integer of the form `9 * L³`. -/
theorem finite_points_lower_bound (s : Finset ℕ) (hs : ∀ k ∈ s, good k) :
    ∃ L : ℕ, 0 < L ∧ s.card ≤ CubeReduction.R (9 * L ^ 3) := by
  classical
  let L : ℕ := ∏ k ∈ s, (u k).den * (v k).den
  have hL : 0 < L := by
    apply Finset.prod_pos
    intro k hk
    exact Nat.mul_pos (u k).den_pos (v k).den_pos
  have hdu (k : ℕ) (hk : k ∈ s) : (u k).den ∣ L :=
    (dvd_mul_right (u k).den (v k).den).trans
      (Finset.dvd_prod_of_mem (fun k => (u k).den * (v k).den) hk)
  have hdv (k : ℕ) (hk : k ∈ s) : (v k).den ∣ L :=
    (dvd_mul_left (v k).den (u k).den).trans
      (Finset.dvd_prod_of_mem (fun k => (u k).den * (v k).den) hk)
  have hscale (k : s) : ∃ p : ℕ × ℕ,
      (p.1 : ℚ) = (L : ℚ) * u k ∧ (p.2 : ℚ) = (L : ℚ) * v k := by
    obtain ⟨a, ha⟩ := exists_nat_eq_mul_of_den_dvd (hs k k.property).1 (hdu k k.property)
    obtain ⟨b, hb⟩ := exists_nat_eq_mul_of_den_dvd (hs k k.property).2 (hdv k k.property)
    exact ⟨(a, b), ha, hb⟩
  choose f hf using hscale
  have hfmem (k : s) : f k ∈ CubeReduction.rootPairs (9 * L ^ 3) := by
    apply CubeReduction.mem_rootPairs.mpr
    have hc : ((f k).1 : ℚ) ^ 3 + ((f k).2 : ℚ) ^ 3 = 9 * (L : ℚ) ^ 3 := by
      rw [(hf k).1, (hf k).2]
      calc
        ((L : ℚ) * u k) ^ 3 + ((L : ℚ) * v k) ^ 3 =
            (L : ℚ) ^ 3 * (u k ^ 3 + v k ^ 3) := by ring
        _ = 9 * (L : ℚ) ^ 3 := by rw [rational_cubes]; ring
    exact_mod_cast hc
  let g : s → CubeReduction.rootPairs (9 * L ^ 3) := fun k => ⟨f k, hfmem k⟩
  have hg : Function.Injective g := by
    intro i j hij
    apply Subtype.ext
    apply u_injective
    have hab : (f i).1 = (f j).1 := congrArg (fun p => p.val.1) hij
    have hc : (L : ℚ) * u i = (L : ℚ) * u j := by
      rw [← (hf i).1, ← (hf j).1, hab]
    exact mul_left_cancel₀ (by exact_mod_cast hL.ne') hc
  refine ⟨L, hL, ?_⟩
  rw [← CubeReduction.card_rootPairs]
  exact Finset.card_le_card_of_injective hg

/-- Unboundedness already holds on integers of the form `9 * L³`. -/
theorem unbounded_on_nine_mul_cubes (M : ℕ) :
    ∃ L : ℕ, 0 < L ∧ M ≤ CubeReduction.R (9 * L ^ 3) := by
  obtain ⟨s, hs, hcard⟩ := good_infinite.exists_subset_card_eq M
  obtain ⟨L, hL, hbound⟩ := finite_points_lower_bound s (fun k hk => hs hk)
  exact ⟨L, hL, hcard ▸ hbound⟩

/-- The ordered count of representations as two nonnegative cubes is unbounded. -/
theorem R_unbounded : ∀ M : ℕ, ∃ n : ℕ, M ≤ CubeReduction.R n := by
  intro M
  obtain ⟨L, _, hL⟩ := unbounded_on_nine_mul_cubes M
  exact ⟨9 * L ^ 3, hL⟩

open Asymptotics Filter

/-- A constant Big-O bound is impossible. This says nothing against a positive
power of `log n`. -/
theorem R_not_isBigO_one :
    ¬ ((fun n : ℕ => (CubeReduction.R n : ℝ)) =O[atTop] (fun _ : ℕ => (1 : ℝ))) := by
  intro h
  obtain ⟨C, hC⟩ := isBigO_one_nat_atTop_iff.mp h
  obtain ⟨M, hM⟩ := exists_nat_gt C
  obtain ⟨n, hn⟩ := R_unbounded M
  have hb : (CubeReduction.R n : ℝ) ≤ C := by
    simpa only [Real.norm_natCast] using hC n
  have hm : (M : ℝ) ≤ CubeReduction.R n := by exact_mod_cast hn
  linarith

/-- More generally, no real constant function is a Big-O upper bound. -/
theorem R_not_isBigO_const (c : ℝ) :
    ¬ ((fun n : ℕ => (CubeReduction.R n : ℝ)) =O[atTop] (fun _ : ℕ => c)) := by
  intro h
  exact R_not_isBigO_one (h.trans (isBigO_const_one ℝ c atTop))

#print axioms finite_points_lower_bound
#print axioms unbounded_on_nine_mul_cubes
#print axioms R_unbounded
#print axioms R_not_isBigO_one
#print axioms R_not_isBigO_const

end CubeLowerBound
