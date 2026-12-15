import Submission.Base
import Submission.RSmallDef
import Submission.PN
import Submission.PrEstCount
import Submission.RSHitArith
import Submission.RSHitStrip

/-!
# Estimating simultaneous hits in a strip

For a reduced progression use the power-log prime number theorem at the two
ends of the clipped interval. One additional log saving absorbs both errors
and the single possible extra prime at the left endpoint.
-/

set_option autoImplicit false
noncomputable section
namespace E970.RatCol
open Real Finset Filter

private lemma strip_sw (A B : ℕ) : ∀ᶠ R : ℝ in atTop,
    ∀ q a : ℕ, 0 < q → (q:ℝ) ≤ (log R)^B → q.Coprime a →
    ∀ (l h : ℝ) (n : ℕ), 0 < n →
      |(∑ r ∈ strip R l h n with r ≡ a [MOD q], log r) - R * width l h n / q.totient| ≤
        R / (log R)^A := by
  obtain ⟨R₀, hsw⟩ := eventually_atTop.mp (sw (A+1) B)
  filter_upwards [eventually_ge_atTop R₀, eventually_ge_atTop 1,
    tendsto_log_atTop.eventually (eventually_ge_atTop 6), PN.log_pow_le_x (A+2)]
      with R hR₀ hR hl hp q a hq hqR hc
  have hR' : 0 < R := zero_lt_one.trans_le hR
  have hl' : 0 < log R := by linarith
  -- SW and its modulus constraint are valid uniformly on the whole block.
  have ap : ∀ t : ℝ, R ≤ t → t ≤ 2*R →
      |(∑ r ∈ pr 0 t with r ≡ a [MOD q], log r) - t / q.totient| ≤
        2*R / (log R)^(A+1) := by
    intro t ht ht'
    have hlt := log_le_log hR' ht
    have hqt := hqR.trans (pow_le_pow_left₀ hl'.le hlt B)
    exact (hsw t (hR₀.trans ht) q a hq hqt hc).trans
      (div_le_div₀ (by positivity) ht' (by positivity) (pow_le_pow_left₀ hl'.le hlt _))
  have hcut : log (2*R) ≤ 2*R / (log R)^(A+1) := by
    have hs : log R ≤ R / (log R)^(A+1) := by
      rw [le_div_iff₀ (by positivity), ← pow_succ']
      exact hp
    rw [log_mul (by norm_num) hR'.ne', mul_div_assoc]
    linarith [log_two_lt_d9]
  have hsav : 3 * (2*R / (log R)^(A+1)) ≤ R / (log R)^A := by
    calc
      _ = 6 * (R / (log R)^(A+1)) := by ring
      _ ≤ log R * (R / (log R)^(A+1)) := by gcongr
      _ = R / (log R)^A := by rw [pow_succ]; field_simp
  intro l h n hn
  obtain ⟨x, y, hx, hxy, hy, hw, hclose⟩ := Hit.strip_compare hR l h hn (fun r ↦ r ≡ a [MOD q])
  have hsum : (∑ r ∈ pr x y with r ≡ a [MOD q], log r) +
      (∑ r ∈ pr 0 x with r ≡ a [MOD q], log r) =
      ∑ r ∈ pr 0 y with r ≡ a [MOD q], log r := by
    simp only [sum_filter]
    exact PrEst.sum_pr_split _ (hR'.le.trans hx) hxy
  have h₁ := abs_le.mp (ap x hx (hxy.trans hy))
  have h₂ := abs_le.mp (ap y (hx.trans hxy) hy)
  have h₃ := abs_le.mp (hclose.trans hcut)
  rw [hw, sub_div]
  apply le_trans _ hsav
  rw [abs_le]
  constructor <;> linarith only [hsum, h₁, h₂, h₃]

/-- The modulus exponent is fixed before taking the eventual estimate. -/
private lemma modulus_le {R : ℝ} {C K z V d : ℕ} (hz : (z:ℝ) ≤ (log R)^C)
    (hV : V ≤ z^2000) (hd : d ∈ monoSet z K) :
    ((V*d:ℕ):ℝ) ≤ (log R)^(C*(2000+K)) := by
  calc
    _ = (V:ℝ)*d := Nat.cast_mul _ _
    _ ≤ (z:ℝ)^2000 * (z:ℝ)^K := mul_le_mul (by exact_mod_cast hV)
      (mem_seg.mp (mem_filter.mp hd).1).2 (Nat.cast_nonneg _) (by positivity)
    _ = (z:ℝ)^(2000+K) := (pow_add _ _ _).symm
    _ ≤ _ := by rw [pow_mul]; exact pow_le_pow_left₀ (Nat.cast_nonneg z) hz _

/-- A simultaneous hit has the predicted product density, uniformly over
all tests in `monoSet` and for either sign of the nonzero cofactor `m`. -/
theorem hit_estimate : HitEstimate := by
  intro C K A
  filter_upwards [strip_sw A (C*(2000+K)), PN.log_pow_le_x C, eventually_ge_atTop 1]
    with R hsw hp hR z V _hz hz hV hV' η m hu hm l h _hl _hh d hd
  rcases Hit.classify (hz.trans hp) hV hu hd with ⟨hzero, hn⟩ | ⟨hdens, a, ha, he⟩
  · -- A vanishing Euler factor forces the actual hit set to be empty.
    have hempty : ((strip R l h m.natAbs).filter fun r : ℕ ↦ (V:ℤ)*d ∣ m*r - η) = ∅ :=
      filter_eq_empty_iff.mpr fun {r} hr ↦ hn r (mem_filter.mp hr).1
    rw [hempty, sum_empty, hzero, mul_zero, sub_zero, abs_zero]
    exact div_nonneg (zero_le_one.trans hR) (pow_nonneg (log_nonneg hR) _)
  · have hs : ((strip R l h m.natAbs).filter fun r : ℕ ↦ (V:ℤ)*d ∣ m*r - η) =
        (strip R l h m.natAbs).filter (fun r ↦ r ≡ a [MOD V*d]) :=
      filter_congr fun r _ ↦ he r
    have hd0 : 0 < d := (mem_seg.mp (mem_filter.mp hd).1).1
    rw [hs, mul_assoc (R * width l h m.natAbs), hdens, mul_one_div]
    exact hsw (V*d) a (Nat.mul_pos hV hd0) (modulus_le hz hV' hd) ha l h _
      (Int.natAbs_pos.mpr hm)

end E970.RatCol
