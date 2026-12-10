import Submission.TangentPositive

/-!
The tangent orbit used for unboundedness has at most logarithmically many
points whose denominators divide a single integer. This is not an upper bound
for all rational points on the cubic, or for the original representation count.
-/

open Asymptotics Filter

namespace Erdos829.Tangent

theorem two_pow_le_den (n : ℕ) : 2 ^ n ≤ (seq n).c.natAbs := by
  induction n with
  | zero => norm_num [seq_zero, initial]
  | succ n ih =>
    rw [pow_succ', seq_succ]
    exact (Nat.mul_le_mul_left 2 ih).trans (two_mul_c_natAbs_le_step (seq n))

/-- Every index whose reduced denominator divides `D` is at most `log₂ D`. -/
theorem index_le_log_of_den_dvd {n D : ℕ} (hD : 0 < D)
    (hn : (seqPoint n).1.den ∣ D) : n ≤ Nat.log 2 D := by
  rw [seqPoint_fst_den] at hn
  exact Nat.le_log_of_pow_le (by decide) ((two_pow_le_den n).trans (Nat.le_of_dvd hD hn))

/-- No finite part of this tangent orbit with a common denominator `D` can
have more than `1 + floor(log₂ D)` points. -/
theorem card_le_log_of_common_denominator {s : Finset ℕ} {D : ℕ} (hD : 0 < D)
    (hs : ∀ n ∈ s, (seqPoint n).1.den ∣ D) : s.card ≤ Nat.log 2 D + 1 := by
  have hsub : s ⊆ Finset.range (Nat.log 2 D + 1) := by
    intro n hn
    exact Finset.mem_range.mpr (by have h := index_le_log_of_den_dvd hD (hs n hn); omega)
  simpa only [Finset.card_range] using Finset.card_le_card hsub

theorem card_le_real_log_of_common_denominator {s : Finset ℕ} {D : ℕ} (hD : 0 < D)
    (hs : ∀ n ∈ s, (seqPoint n).1.den ∣ D) :
    (s.card : ℝ) ≤ Real.log (D : ℝ) / Real.log 2 + 1 := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hk : (s.card : ℝ) ≤ (Nat.log 2 D : ℝ) + 1 := by
    exact_mod_cast card_le_log_of_common_denominator hD hs
  have hp : (2 : ℝ) ^ Nat.log 2 D ≤ (D : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 hD.ne'
  have hlog := Real.log_le_log (by positivity : (0 : ℝ) < 2 ^ Nat.log 2 D) hp
  rw [Real.log_pow] at hlog
  have hq : (Nat.log 2 D : ℝ) ≤ Real.log (D : ℝ) / Real.log 2 :=
    (le_div_iff₀ hl).mpr hlog
  linarith

open scoped Classical in
/-- Count only positive points from this one orbit which clear with denominator `D`. -/
noncomputable def positiveOrbitIndices (D : ℕ) : Finset ℕ :=
  (Finset.range (Nat.log 2 D + 1)).filter
    (fun n => (seqPoint n).1.den ∣ D ∧ Positive (seqPoint n))

theorem mem_positiveOrbitIndices {n D : ℕ} (hD : 0 < D) :
    n ∈ positiveOrbitIndices D ↔
      (seqPoint n).1.den ∣ D ∧ Positive (seqPoint n) := by
  classical
  simp only [positiveOrbitIndices, Finset.mem_filter, Finset.mem_range]
  constructor
  · exact fun h => h.2
  · intro h
    exact ⟨by have hn := index_le_log_of_den_dvd hD h.1; omega, h⟩

/-- The orbit contribution alone is logarithmically bounded, despite being unbounded. -/
theorem positiveOrbitIndices_isBigO_log :
    (fun D : ℕ => ((positiveOrbitIndices D).card : ℝ)) =O[atTop]
      (fun D : ℕ => Real.log (D : ℝ)) := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlim : Tendsto (fun D : ℕ => Real.log (D : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  apply Asymptotics.IsBigO.of_bound ((Real.log 2)⁻¹ + 1)
  filter_upwards [eventually_gt_atTop 0, hlim.eventually_ge_atTop 1] with D hD hlog
  have hc := card_le_real_log_of_common_denominator hD
    (s := positiveOrbitIndices D) (fun n hn => ((mem_positiveOrbitIndices hD).mp hn).1)
  simp only [Real.norm_eq_abs, Nat.abs_cast, abs_of_nonneg (by linarith : 0 ≤ Real.log (D : ℝ))]
  calc
    ((positiveOrbitIndices D).card : ℝ) ≤ Real.log (D : ℝ) / Real.log 2 + 1 := hc
    _ ≤ ((Real.log 2)⁻¹ + 1) * Real.log (D : ℝ) := by
      rw [div_eq_mul_inv]
      nlinarith

end Erdos829.Tangent
