import Submission.SymmetricLift
import Submission.SplitPhase
import Submission.WeylMajor
import Submission.WeylSmall
import Submission.WeylPhaseLinear

/-!
# A physical major arc from dense large one-dimensional box means

The inner sum uses all `2*R+1` sites. A large mean forces its slope close to an
integer. Dense returns on an integer set of diameter at most `2*V` then control
the common slope, with residual proportional to `1/(R*V)`.
-/

namespace Erdos773.Bilin

open SplitMajor SplitPhase Filter

/-- A large geometric mean bounds the distance to the nearest integer. Includes
`R = 0` and integral slopes; there is no division by a potentially zero chord. -/
theorem sub_round_le_of_boxMean {R : ℕ} {α d : ℝ} (hd : 0 < d)
    (h : d ≤ ‖boxMean R (fun x => turn (α*(x : ℝ)))‖) :
    |α - round α| ≤ (1/2) / (d*(2*(R : ℝ)+1)) := by
  have hL : 0 < ((box R).card : ℝ) := by rw [card_box]; positivity
  rw [boxMean, norm_div, Complex.norm_natCast, le_div_iff₀ hL] at h
  obtain ⟨k, hk⟩ := Weyl.interval_linear_near_int hd hL h
  simpa only [card_box, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using
    (round_le α k).trans hk

/-- Finite affine inverse, before absorbing any constants in powers of `N`.
The second scale is the **diameter** `2*V`, not the cardinality `2*V+1`.
The intercept may be anywhere; it need not be a hit, nor even lie in the box. -/
theorem approx_of_dense_boxMean {R V : ℕ} {ω d : ℝ} (hd : 0 < d) (hd1 : d ≤ 1)
    (hR : 100/d^3 ≤ (R : ℝ)) (hV : 8 ≤ d*(2*(V : ℝ)))
    (y0 : ℤ) (A : Finset ℤ) (hA : A ⊆ box V) (hcard : d*((box V).card : ℝ) ≤ A.card)
    (hlarge : ∀ y ∈ A, d ≤ ‖boxMean R (fun x => turn (ω*((y : ℝ)-(y0 : ℝ))*x))‖) :
    ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ 4/d ∧ ∃ z : ℤ, |(q : ℝ)*ω-z| * ((R : ℝ)*V) ≤ 32/d^3 := by
  have hr : 0 < (R : ℝ) := (show 0 < 100/d^3 by positivity).trans_le hR
  have hH : 0 < 2*(V : ℝ) := pos_of_mul_pos_right ((by norm_num : (0 : ℝ) < 8).trans_le hV) hd.le
  have hθ : 1/(d*R) ≤ d^2/100 := (div_le_div_iff₀ (mul_pos hd hr) (by norm_num)).mpr
    (by linarith only [(div_le_iff₀ (pow_pos hd 3)).mp hR])
  have hdiam (x : ℤ) (hx : x ∈ A) (y : ℤ) (hy : y ∈ A) : |(x : ℝ)-y| ≤ 2*(V : ℝ) :=
    (abs_sub _ _).trans <| (add_le_add (abs_real_le_of_mem_box (hA hx))
      (abs_real_le_of_mem_box (hA hy))).trans_eq (two_mul _).symm
  have hmass : d*(2*(V : ℝ)) ≤ A.card := by
    rw [card_box, Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat] at hcard
    linarith only [hcard, hd]
  have hgood (y : ℤ) (hy : y ∈ A) : ∃ k : ℤ, |(y : ℝ)*ω - (y0 : ℝ)*ω - k| ≤ 1/(d*R) := by
    let α := ω*((y : ℝ)-(y0 : ℝ))
    refine ⟨round α, ?_⟩
    rw [show (y : ℝ)*ω - (y0 : ℝ)*ω = α by dsimp [α]; ring]
    refine (sub_round_le_of_boxMean hd (hlarge y hy)).trans ?_
    apply (div_le_div_iff₀ (by positivity) (mul_pos hd hr)).mpr
    linarith only [hd, mul_pos hd hr]
  obtain ⟨q, hq, hqd, z, hz⟩ := Weyl.smallFractionalPartsInverse_finset A hd hd1
    (by positivity : 0 ≤ 1/(d*R)) hθ hV hdiam hmass hgood
  refine ⟨q, hq, hqd, z, (le_div_iff₀ (pow_pos hd 3)).mpr ?_⟩
  have he : |(q : ℝ)*ω-z| * (d^2*(2*(V : ℝ))) ≤ 64/(d*R) := by
    simpa only [mul_one_div] using (le_div_iff₀ (mul_pos (sq_pos_of_pos hd) hH)).mp hz
  linarith only [(le_div_iff₀ (mul_pos hd hr)).mp he]

/-- Power saving in the pivot threshold, with room for the cubic inverse-density loss. -/
noncomputable def gain (b : ℝ) : ℝ := min (b/16) (1/32)

theorem gain_pos {b : ℝ} (hb : 0 < b) : 0 < gain b :=
  lt_min (by positivity) (by norm_num)

theorem gain_room {b : ℝ} (hb : 0 < b) : 6*gain b < b ∧ 6*gain b < 1/2 := by
  constructor
  · linarith only [show gain b ≤ b/16 from min_le_left _ _, hb]
  · linarith only [show gain b ≤ 1/32 from min_le_right _ _]

private theorem eventually_mul_rpow_le (C : ℝ) {u v : ℝ} (huv : u < v) :
    ∀ᶠ N : ℕ in atTop, C*(N : ℝ)^u ≤ (N : ℝ)^v := by
  have hlim : Tendsto (fun N : ℕ => (N : ℝ)^(v-u)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr huv)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (1 : ℕ), hlim.eventually_ge_atTop C] with N hN hbig
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N from hN)
  calc
    C*(N : ℝ)^u ≤ (N : ℝ)^(v-u)*(N : ℝ)^u :=
      mul_le_mul_of_nonneg_right hbig (Real.rpow_nonneg hn.le _)
    _ = _ := by rw [← Real.rpow_add hn, sub_add_cancel]

/-- The same scalar loss controls all three costs: the two minimum side sizes,
the denominator, and the multiplicative error. -/
private theorem density_loss {n g : ℝ} (hn : 0 ≤ n) :
    100/((n^(-g))^2/2)^3 = 800*n^(6*g) := by
  rw [show 6*g = g*(6 : ℕ) by push_cast; ring, Real.rpow_mul_natCast hn, Real.rpow_neg hn,
    div_pow, ← pow_mul, inv_pow, div_div_eq_mul_div, div_inv_eq_mul]
  norm_num

/-- A dense pivot of large geometric means detects an ordinary degree-two physical
major arc. The eventual cutoff is uniform in both radii, the pivot, the set and `ω`.
The constraints use the actual integer dimensions, with neither a mesh nor an aspect
ratio hypothesis. -/
theorem major_of_pivot_eventually (b : ℝ) (hb : 0 < b) :
    ∀ᶠ N : ℕ in atTop, ∀ R V : ℕ, N ≤ R^2 → N ≤ V^2 → N^2 ≤ R*V → ∀ ω : ℝ,
      let δ := (N : ℝ)^(-gain b)
      (∃ y0 ∈ box V, ∃ A : Finset ℤ, A ⊆ box V ∧ (δ^2/2)*((box V).card : ℝ) ≤ A.card ∧
        ∀ y ∈ A, δ^2/2 ≤ ‖boxMean R (fun x => turn (ω*((y : ℝ)-(y0 : ℝ))*x))‖) →
      Weyl.Major N 2 b ω := by
  obtain ⟨hgb, hgw⟩ := gain_room hb
  filter_upwards [eventually_ge_atTop (1 : ℕ), eventually_mul_rpow_le 800 hgb,
    eventually_mul_rpow_le 800 hgw] with N hN hmajor hwidth
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N from hN)
  let δ := (N : ℝ)^(-gain b)
  let d := δ^2/2
  have hδ : 0 < δ := Real.rpow_pos_of_pos hn _
  have hδ1 : δ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hN)
    (neg_nonpos.mpr (gain_pos hb).le)
  have hd : 0 < d := by dsimp [d]; positivity
  have hd1 : d ≤ 1 := by
    dsimp only [d]; linarith only [pow_le_of_le_one hδ.le hδ1 two_ne_zero, hδ1]
  have hloss : 100/d^3 = 800*(N : ℝ)^(6*gain b) := density_loss hn.le
  have hside {K : ℕ} (hK : N ≤ K^2) : 100/d^3 ≤ (K : ℝ) := by
    refine (hloss.le.trans hwidth).trans ?_
    rw [← Real.sqrt_eq_rpow, Real.sqrt_le_iff]
    exact ⟨Nat.cast_nonneg _, by exact_mod_cast hK⟩
  have hbudget : 100/d^3 ≤ (N : ℝ)^b := hloss.le.trans hmajor
  have hsmall {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 100) : a/d ≤ 100/d^3 :=
    (div_le_div_of_nonneg_left ha (pow_pos hd 3) (pow_le_of_le_one hd.le hd1 (by decide))).trans
      (div_le_div_of_nonneg_right ha' (pow_nonneg hd.le 3))
  intro R V hR hV hRV ω
  dsimp only
  rintro ⟨y0, _, A, hA, hcard, hlarge⟩
  have hm : 8/d ≤ (V : ℝ) := (hsmall (by norm_num) (by norm_num)).trans (hside hV)
  obtain ⟨q, hq, hqd, z, hz⟩ := approx_of_dense_boxMean hd hd1 (hside hR)
    (by linarith only [(div_le_iff₀ hd).mp hm]) y0 A hA hcard hlarge
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < q := zero_lt_one.trans_le hq1
  have he : |ω-(z : ℝ)/q| ≤ |(q : ℝ)*ω-z| := calc
    |ω-(z : ℝ)/q| = |((q : ℝ)*ω-z)/q| := by congr 1; field_simp
    _ = |(q : ℝ)*ω-z|/(q : ℝ) := by rw [abs_div, abs_of_pos hq0]
    _ ≤ _ := div_le_self (abs_nonneg _) hq1
  refine ⟨z, q, hq, hqd.trans ((hsmall (by norm_num) (by norm_num)).trans hbudget), ?_⟩
  rw [show -((2 : ℕ) : ℝ) + b = b - (2 : ℕ) by ring, Real.rpow_sub hn, Real.rpow_natCast]
  exact (le_div_iff₀ (sq_pos_of_pos hn)).mpr <|
    (mul_le_mul he (by exact_mod_cast hRV : (N : ℝ)^2 ≤ (R : ℝ)*V) (sq_nonneg _) (abs_nonneg _)).trans
      (hz.trans ((div_le_div_of_nonneg_right (by norm_num : (32 : ℝ) ≤ 100) (pow_nonneg hd.le 3)).trans hbudget))

end Erdos773.Bilin
