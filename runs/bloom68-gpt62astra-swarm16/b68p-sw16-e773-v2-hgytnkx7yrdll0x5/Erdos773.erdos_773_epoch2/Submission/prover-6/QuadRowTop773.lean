import Submission.QuadBlur773

/-! # Finite detection of the three quadratic coefficients on a rectangle

Slice the actual phase in each direction to detect the two pure coefficients. For the
mixed coefficient keep the original rectangular mean, removing only its constant turn.
-/

namespace Erdos773.QuadRow
open SplitMajor SplitPhase QuadBlur

private theorem turn_add (s t : ℝ) : turn (s+t) = turn s * turn t := by
  simp only [turn, AddChar.map_add_eq_mul, Circle.coe_mul]

private theorem mean_mul_left (R : ℕ) (k : ℂ) (f : ℤ → ℂ) :
    boxMean R (fun x => k * f x) = k * boxMean R f := by
  simp only [boxMean, ← Finset.mul_sum, mul_div_assoc]

/-- A maximizing slice in the second coordinate leaves a chirp with pure coefficient
`T`; its linear term may depend on the slice, but the remaining turn is constant. -/
private theorem large_chirp {R V : ℕ} {T W X Y Z K ρ : ℝ}
    (h : ρ ≤ ‖QuadShift.avg R V T W X Y Z K‖) :
    ∃ L : ℝ, ρ ≤ ‖boxMean R (chirp T L)‖ := by
  rw [QuadShift.avg, boxMean_comm R V] at h
  obtain ⟨y, _, hm⟩ := (box V).exists_max_image
    (fun y => ‖boxMean R (fun x => turn (QuadShift.phase T W X Y Z K x y))‖)
    ⟨0, by simp [box]⟩
  have hrow := h.trans (norm_boxMean_le hm)
  let k := turn (W*(y : ℝ)^2 + Z*y + K)
  have fac (x : ℤ) : turn (QuadShift.phase T W X Y Z K x y) = k * chirp T (Y+X*y) x := by
    dsimp only [k, chirp, QuadShift.phase]
    rw [← turn_add]
    congr 1
    ring
  refine ⟨Y+X*y, ?_⟩
  simpa only [fac, mean_mul_left, norm_mul, show ‖k‖ = 1 from Circle.norm_coe _, one_mul]
    using hrow

private theorem norm_avg_eq_test (R V : ℕ) (T W X Y Z K : ℝ) :
    ‖QuadShift.avg R V T W X Y Z K‖ = ‖Bilin.test R V X (chirp T Y) (chirp W Z)‖ := by
  have fac (x y : ℤ) : turn (QuadShift.phase T W X Y Z K x y) =
      turn K * (chirp T Y x * chirp W Z y * turn (X*(x : ℝ)*y)) := by
    simp only [chirp, ← turn_add, QuadShift.phase]
    congr 1
    ring
  have he : QuadShift.avg R V T W X Y Z K = turn K * Bilin.test R V X (chirp T Y) (chirp W Z) := by
    simp only [QuadShift.avg, Bilin.test, fac, mean_mul_left]
  rw [he, norm_mul, show ‖turn K‖ = 1 from Circle.norm_coe _, one_mul]

/-- A large quadratic row on the original rectangle detects both pure coefficients and
its mixed coefficient at their respective physical scales. -/
theorem top {R V : ℕ} {T W X Y Z K ρ : ℝ} (hp : 0 < ρ) (h1 : ρ ≤ 1)
    (hR : 51200/ρ^6 ≤ (R : ℝ)) (hV : 51200/ρ^6 ≤ (V : ℝ))
    (hbig : ρ ≤ ‖QuadShift.avg R V T W X Y Z K‖) :
    (∃ q : ℕ, 0 < q ∧ (q : ℝ) ≤ 64/ρ^2 ∧ ∃ z : ℤ, |(q : ℝ)*T-z| * (R : ℝ)^2 ≤ 131072/ρ^7) ∧
    (∃ q : ℕ, 0 < q ∧ (q : ℝ) ≤ 64/ρ^2 ∧ ∃ z : ℤ, |(q : ℝ)*W-z| * (V : ℝ)^2 ≤ 131072/ρ^7) ∧
    (∃ q : ℕ, 0 < q ∧ (q : ℝ) ≤ 8/ρ^2 ∧ ∃ z : ℤ, |(q : ℝ)*X-z| * ((R : ℝ)*V) ≤ 256/ρ^6) := by
  obtain ⟨_, ht⟩ := large_chirp hbig
  have hswap := hbig
  rw [QuadShift.avg_swap] at hswap
  obtain ⟨_, hw⟩ := large_chirp hswap
  refine ⟨QuadBlur.approx_chirp hp h1 hR ht, QuadBlur.approx_chirp hp h1 hV hw, ?_⟩
  rw [norm_avg_eq_test] at hbig
  have hu (C L : ℝ) (x : ℤ) : ‖chirp C L x‖ ≤ 1 := (Circle.norm_coe _).le
  obtain ⟨y0, _, A, hA, hc, hh⟩ := Bilin.pivot hp (fun x _ => hu T Y x) (fun y _ => hu W Z y) hbig
  let d := ρ^2/2
  have hd : 0 < d := by dsimp only [d]; positivity
  have hd1 : d ≤ 1 := by
    dsimp only [d]; linarith only [pow_le_one₀ hp.le h1 (n := 2)]
  have hside : 100/d^3 ≤ (R : ℝ) := by
    apply (div_le_iff₀ (pow_pos hd 3)).mpr
    dsimp only [d]; linarith only [(div_le_iff₀ (pow_pos hp 6)).mp hR]
  have hdiam : 8 ≤ d*(2*(V : ℝ)) := by
    have hv := (div_le_iff₀ (pow_pos hp 6)).mp hV
    have hv' := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hp.le h1 (by decide : 2 ≤ 6))
      (Nat.cast_nonneg V : (0 : ℝ) ≤ V)
    dsimp only [d]; linarith only [hv, hv']
  obtain ⟨q, hq, hqd, z, hz⟩ := Bilin.approx_of_dense_boxMean hd hd1 hside hdiam y0 A hA hc hh
  refine ⟨q, hq, ?_, z, ?_⟩
  · apply (le_div_iff₀ (pow_pos hp 2)).mpr
    have hq' := (le_div_iff₀ hd).mp hqd
    dsimp only [d] at hq'
    linarith only [hq']
  · apply (le_div_iff₀ (pow_pos hp 6)).mpr
    have hz' := (le_div_iff₀ (pow_pos hd 3)).mp hz
    dsimp only [d] at hz'
    linarith only [hz']

end Erdos773.QuadRow
