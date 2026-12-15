import Submission.Sprinkle
import Submission.Near
import Submission.FiniteBound

/-!
# A quantitative bound by localized sphere grouping

Take a covering radius on the scale of the cube root of `n log n`, and a
width on the scale of its square. In this range the local test costs beat
the dependence on the volume of a sphere. The grouped posterior trial then
gives an explicit bound on the factor lost over `2^n`.
-/

noncomputable section
namespace Erdos181
open Real SimpleGraph
namespace Rate
variable {r k n : ℕ}

structure Range (n k r : ℕ) : Prop where
  floor : 4 ≤ r
  width : k = 4*r^2
  room : 256*k ≤ n
  growth : (n:ℝ)*Real.log n ≤ (r:ℝ)^3

namespace Range
variable (h : Range n k r)
include h

lemma r_le : r ≤ k := by
  have := h.floor
  rw [h.width]
  nlinarith

lemma k_ge : 4 ≤ k := h.floor.trans h.r_le
lemma n_ge : 1024 ≤ n := by have := h.room; have := h.k_ge; omega
lemma n_pos : 0 < n := by have := h.n_ge; omega
lemma hN : 1024 ≤ (n:ℝ) := by exact_mod_cast h.n_ge
lemma half : 2*r ≤ n := by have := h.r_le; have := h.room; omega
lemma kN : 256*(k:ℝ) ≤ n := by exact_mod_cast h.room
lemma kR : (k:ℝ) = 4*r^2 := by exact_mod_cast h.width
lemma mono : k ≤ n := by have := h.room; omega

lemma first : 1000000 * (n:ℝ)^((4+r)*2) ≤ (n:ℝ)^(8*r) := by
  have := h.hN
  have := h.floor
  calc
    _ ≤ (n:ℝ)^2 * (n:ℝ)^((4+r)*2) := by
      exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
    _ ≤ _ := by rw [← pow_add]; exact pow_le_pow_right₀ (by linarith) (by omega)

lemma log_est : 8*(r:ℝ)*Real.log n ≤ (k:ℝ) * log 2 := by
  have hr : (4:ℝ) ≤ r := by exact_mod_cast h.floor
  have hr' : (0:ℝ) < r := by linarith
  have hn : 1024*(r:ℝ)^2 ≤ n := by linarith [h.kN, h.kR]
  have hlog : 0 ≤ log n := log_nonneg (by linarith [h.hN])
  have hl : 1024 * Real.log n ≤ r := by
    apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < (r:ℝ)^2)
    linarith [h.growth, mul_le_mul_of_nonneg_right hn hlog]
  rw [h.kR]
  nlinarith [log_two_gt_d9, mul_le_mul_of_nonneg_left hl hr'.le]

lemma lll : (1 + (↑(2*n.choose r:ℕ):ℝ) * ↑(2*n.choose r:ℕ)) * (3/2^k) ≤ 1/4 := by
  have hn := h.hN
  have hi : (n.choose r:ℝ) ≤ (n:ℝ)^(4+r) := by
    exact (show (n.choose r:ℝ) ≤ (n:ℝ)^r by exact_mod_cast Nat.choose_le_pow n r).trans
      (pow_le_pow_right₀ (by linarith) (by omega))
  have hj : (n:ℝ)^(8*r) ≤ 2^k := by
    rw [← exp_log (show 0 < (n:ℝ)^(8*r) by positivity),
      ← exp_log (by positivity : (0:ℝ)<2^k), exp_le_exp, log_pow, log_pow]
    push_cast
    exact h.log_est
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num), one_mul]
  apply le_trans _ (h.first.trans hj)
  rw [pow_mul]
  have hlo : (1:ℝ) ≤ (n:ℝ)^(4+r) := one_le_pow₀ (by linarith)
  push_cast
  nlinarith

lemma miss : ((n-k).choose r:ℝ) ≤ exp (-4*log n) * n.choose r := by
  have hn := h.hN
  have hn' : 0 < (n:ℝ) := by linarith
  let x := 1 - k / (n:ℝ)
  have hx : 0 ≤ x := sub_nonneg.mpr ((div_le_one hn').mpr (by exact_mod_cast h.mono))
  have hx' : x ≤ 1 := sub_le_self _ (by positivity)
  have he : (n:ℝ) - k ≤ x*n := by unfold x; rw [sub_mul,one_mul,div_mul_cancel₀ _ hn'.ne']
  apply (Hamming.choose_bound hx hx' h.mono he _).trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  calc
    _ ≤ (exp (-(k / (n:ℝ))))^r := pow_le_pow_left₀ hx
      (by unfold x; rw [sub_eq_neg_add]; exact add_one_le_exp _) _
    _ ≤ _ := by
      rw [← exp_nat_mul,exp_le_exp, ← neg_div, ← mul_div_assoc,
        div_le_iff₀ hn']
      rw [h.kR]
      linarith [h.growth]

lemma groups : Nonempty (Labels n (2*(64*k)) (n^r+1)) := by
  have hn := h.hN
  have hr := h.floor
  have hc : (n:ℝ) ≤ n.choose r := by
    exact_mod_cast (Nat.choose_one_right n).ge.trans (Hamming.choose_le _ (by omega) h.half)
  have hc' : (0:ℝ) < n.choose r := by linarith
  let p := 8*k/(n.choose r:ℝ)
  have hp : 0 ≤ p := by unfold p; positivity
  have hp' : p ≤ 1 := (div_le_one hc').mpr (by linarith [h.kN])
  have he : n.choose r * p = 8*k := by unfold p; field_simp
  have hm : n * ((n-k).choose r * p) ≤ (1:ℝ)/2 := by
    have he' : exp (-4*log n) = ((n:ℝ)^4)⁻¹ := by
      rw [neg_mul,exp_neg,show (4:ℝ) = ↑(4:ℕ) by norm_num,exp_nat_mul,exp_log (by linarith)]
    calc
      _ ≤ n * ((exp (-4*log n) * n.choose r) * p) := by gcongr; exact h.miss
      _ = (8*k*n:ℝ) / (n:ℝ)^4 := by rw [he', mul_assoc _ (↑(n.choose r):ℝ), he]; ring
      _ ≤ _ := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have hh : (n:ℝ)^2 ≤ (n:ℝ)^4 := pow_le_pow_right₀ (by linarith) (by decide)
        nlinarith [mul_le_mul_of_nonneg_right h.kN (show (0:ℝ) ≤ n by positivity)]
  obtain ⟨w,hw⟩ := Hamming.centers hp hp' h.half he hm h.lll
  rw [show (2*(64*k)) = 128*k by omega]
  exact Hamming.sparse_group (by omega) h.n_pos w hw

lemma second : (n:ℝ)^(8*r) ≤ exp (128*k/n) ^ (64*k) := by
  have hn := h.hN
  rw [← exp_log (by positivity : 0 < (n:ℝ)^(8*r)), log_pow, ← exp_nat_mul,exp_le_exp]
  push_cast
  rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
  rw [h.kR]
  linarith [mul_le_mul_of_nonneg_right h.growth (show (0:ℝ) ≤ r by positivity),
            show (0:ℝ) ≤ (r:ℝ)^4 by positivity]

lemma bound : (diagonalGraphRamsey (hypercube n) : ℝ) ≤ 2^n * exp (4096*r^2) := by
  let u := exp (128*k/n)
  let y := (2*u^4)^n
  let M := ⌈y⌉₊
  have hn := h.hN
  have hk := h.k_ge
  have hu : 1 < u := Real.one_lt_exp_iff.mpr (by positivity)
  have hu' : u ≤ 2 := by
    unfold u
    conv_rhs => rw [← exp_log (by norm_num : (0:ℝ) < 2)]
    rw [exp_le_exp,div_le_iff₀ (by positivity)]
    nlinarith [h.kN,log_two_gt_d9]
  have hZ : 4^(64*k) ≤ u^n := by
    have he : u^n = exp (128*k) := by
      unfold u
      rw [← exp_nat_mul,mul_div_cancel₀ _ (by positivity)]
    rw [he, ← exp_log (by positivity : (0:ℝ)<4^(64*k)),log_pow,exp_le_exp,
      show (4:ℝ) = 2^2 by norm_num,log_pow]
    push_cast
    nlinarith [log_two_lt_d9]
  have hs : 2 * (64*k) ≤ n := by have := h.room; omega
  have hj : 1000000 * (n:ℝ)^((4+r)*2) ≤ u^(64*k) := h.first.trans h.second
  have hd : 8 * (↑(2*(64*k)):ℝ) ≤ u^(64*k) := by
    apply le_trans _ hj
    have hi : (n:ℝ) ≤ (n:ℝ)^((4+r)*2) := le_self_pow₀ (by linarith) (by omega)
    have hv : (↑(2*(64*k)):ℝ) ≤ n := Nat.cast_le.mpr hs
    linarith
  obtain ⟨l⟩ := h.groups
  have hc := Estimate.criterion l (by omega) hs hu hu' hZ (Nat.le_ceil y) hd
    ((Estimate.poly h.n_pos r).trans hj)
  have hy : 1 ≤ y := one_le_pow₀ (by linarith [one_le_pow₀ (n := 4) hu.le])
  calc
    _ ≤ 4 * (M:ℝ) := by exact_mod_cast hc
    _ ≤ 8 * y := by unfold M; linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ y)]
    _ = 2^n * (8 * exp (2048*r^2)) := by
      have he : (u^4)^n = exp (2048*r^2) := by
        rw [← pow_mul,pow_mul',show u^n = exp (128*k) by
          unfold u; rw [← exp_nat_mul,mul_div_cancel₀ _ (by positivity)],← exp_nat_mul]
        push_cast
        rw [h.kR]
        ring_nf
      unfold y
      rw [mul_pow, he]
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hr : (4:ℝ) ≤ r := by exact_mod_cast h.floor
      rw [show (4096:ℝ)*r^2 = 2048*r^2 + 2048*r^2 by ring, exp_add]
      exact mul_le_mul_of_nonneg_right
        ((by nlinarith : (8:ℝ) ≤ 2048*r^2+1).trans (add_one_le_exp _)) (by positivity)

end Range

lemma envelope (hr : 4 ≤ r) (h : (n:ℝ)*log n ≤ (r:ℝ)^3) :
    (diagonalGraphRamsey (hypercube n) : ℝ) ≤ 2^n * exp (4096*r^2) := by
  by_cases hroom : 256*(4*r^2) ≤ n
  · exact Range.bound ⟨hr,rfl,hroom,h⟩
  have hn : 10 + n ≤ 4096*r^2 := by nlinarith
  calc
    _ ≤ 1024 * (4:ℝ)^n := by exact_mod_cast ramsey_finite_bound n
    _ = 2^n * 2^(10+n) := by rw [pow_add,show (4:ℝ) = 2*2 by norm_num,mul_pow]; ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have he : (↑(10+n:ℕ):ℝ) ≤ 4096*r^2 := by exact_mod_cast hn
      rw [← exp_log (by positivity : 0 < (2:ℝ)^(10+n)),log_pow, exp_le_exp]
      exact (mul_le_of_le_one_right (by positivity) (by linarith [log_two_lt_d9])).trans he

end Rate

/-- An explicit subexponential loss above the number of vertices of the cube. -/
theorem ramsey_rate (n : ℕ) (hn : 2 ≤ n) :
    (diagonalGraphRamsey (hypercube n) : ℝ) ≤
      2^n * exp (150000 * ((n:ℝ) * log n) ^ ((2:ℝ)/3)) := by
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hp : 1 ≤ (n:ℝ)*log n := by
    have h : log 2 ≤ log n := log_le_log (by norm_num) hn'
    nlinarith [log_two_gt_d9]
  let x := ((n:ℝ)*log n) ^ ((↑(3:ℕ):ℝ)⁻¹)
  have hx : 1 ≤ x := one_le_rpow hp (by positivity)
  have he : x^3 = (n:ℝ)*log n := rpow_inv_natCast_pow (by linarith) (by decide)
  let r := ⌈x⌉₊ + 4
  have h₁ : x ≤ (r:ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_add_right ..))
  have h₂ : (r:ℝ) ≤ 6*x := by
    unfold r
    push_cast
    linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ x)]
  have he' : (n:ℝ)*log n ≤ (r:ℝ)^3 := he.ge.trans (pow_le_pow_left₀ (by linarith) h₁ _)
  apply (Rate.envelope (Nat.le_add_left ..) he').trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [exp_le_exp, show (2:ℝ)/3 = (↑(3:ℕ):ℝ)⁻¹ * (↑(2:ℕ):ℝ) by norm_num,
    rpow_mul (by linarith : 0 ≤ (n:ℝ)*log n), Real.rpow_natCast]
  change 4096*(r:ℝ)^2 ≤ 150000*x^2
  nlinarith [pow_le_pow_left₀ (by positivity) h₂ 2]

end Erdos181
