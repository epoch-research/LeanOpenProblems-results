import Submission.Packing

/-!
# A finite dual test for the fourth moments

The coefficients used in the tangent bound are integers, in units of 1/100000.
For `cos θ` between 0 and 1 we bound the sum of the tangents
`4 d³ cos(kθ) - 3 d⁴` from below by 7394/100000. Subdivide [0,1] in a grid of mesh 1/32,
write `cos θ = (a + b x)/(32 + 32 x)` on each, `x ≥ 0`, and show the polynomial
obtained by clearing denominators has nonnegative coefficients. We use the
Chebyshev recurrence in both this proof and the finite certificate calculation.
-/

open Finset Real

namespace Erdos241.Dual

private def B : ℕ := 2^2688
private def H : ℤ := 32+32*(B:ℤ)
private def h (x : ℝ) := 32+32*x

private def test (N : ℤ) : List ℤ → ℤ → ℤ → ℤ → ℤ
  | [], s, _, _ => s
  | d :: ds, s, u, v => test N ds (H*s + 40000000000 * d^3 * v) v (2*N*v - H^2*u)

private noncomputable def reward (θ : ℝ) : ℕ → List ℤ → ℝ
  | _, [] => 0
  | k, d :: ds => 40000000000 * (d:ℝ)^3 * cos (((k : ℝ)+1)*θ) + reward θ (k+1) ds

private lemma cos_step (θ k : ℝ) :
    cos ((k+2)*θ) = 2*cos θ * cos ((k+1)*θ) - cos (k*θ) := by
  rw [show (k+2)*θ = (k+1)*θ + θ by ring, cos_add]
  nth_rw 1 [show k*θ = (k+1)*θ - θ by ring]
  rw [cos_sub]
  ring

private theorem test_spec (a b : ℕ) (ha : a ≤ 32) (hb : b ≤ 32)
    (x θ : ℝ) (hx : (a:ℝ)+b*x = h x * cos θ) (ds : List ℤ)
    (hd : ∀ d ∈ ds, d.natAbs ≤ 100000) (k : ℕ) (s u v : ℤ) (w : ℝ)
    (hs : Pack B x s (h x ^ k * w) (10^30 * 256^k))
    (hu : Pack B x u (h x ^ k * cos ((k:ℝ)*θ)) (256^k))
    (hv : Pack B x v (h x ^ (k+1) * cos (((k:ℝ)+1)*θ)) (256^(k+1))) :
    Pack B x (test (a+b*(B:ℤ)) ds s u v)
      (h x ^ (k+ds.length) * (w+reward θ k ds)) (10^30 * 256^(k+ds.length)) := by
  induction ds generalizing k s u v w with
  | nil => simpa [test, reward] using hs
  | cons d ds ih =>
    simp only [List.forall_mem_cons] at hd
    let w' := w + 40000000000 * (d:ℝ)^3 * cos (((k : ℝ)+1)*θ)
    have hs' : Pack B x (H*s + 40000000000 * d^3 * v) (h x ^ (k+1) * w')
        (10^30 * 256^(k+1)) := by
      have hd' : (40000000000 * d^3 : ℤ).natAbs ≤ 40000000000 * 100000^3 := by
        rw [Int.natAbs_mul, Int.natAbs_pow]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hd.1 _)
      have q := (hs.aff (a := 32) (b := 32) le_rfl le_rfl).add (hv.scale hd')
      refine Pack.mono ?_ (M := (32+32)*(10^30 * 256^k)+40000000000*100000^3*256^(k+1)) ?_
      · convert q using 1 <;> dsimp only [w', H, h] <;> push_cast <;> ring
      · rw [pow_succ]; omega
    have hv' : Pack B x (2*(a+b*(B:ℤ))*v - H^2*u)
        (h x ^ ((k+1)+1) * cos ((((k+1:ℕ):ℝ)+1)*θ)) (256^((k+1)+1)) := by
      have l := (hv.aff ha hb).scale (k:=2) (r:=2) le_rfl
      have r := ((hu.aff (a := 32) (b := 32) le_rfl le_rfl).aff
        (a := 32) (b := 32) le_rfl le_rfl).scale (k:=-1) (r:=1) le_rfl
      have q := l.add r
      refine Pack.mono ?_ (M := 2*((32+32)*256^(k+1)) + 1*((32+32)*((32+32)*256^k))) ?_
      · convert q using 1
        · unfold H; push_cast; ring
        · push_cast
          rw [show (k:ℝ)+1+1 = k+2 by ring, cos_step, hx]
          simp [h]; ring
      · rw [pow_succ 256 (k+1), pow_succ]; omega
    rw [test, reward, List.length_cons, show k+(ds.length+1) = k+1+ds.length by omega,
      ← add_assoc w]
    exact ih hd.2 (k+1) _ _ _ w' hs' (by simpa using hv) hv'

def data : List ℤ :=
  [47444, -29862, -26252, 21768, 20043, -17991, -16794, 15699, 14715, -14123,
   -13237, 12955, 12115, -12045, -11225, 11310, 10496, -10702, -9883, 10187,
   9359, -9744, -8903, 9358, 8502, -9018, -8144, 8715, 7823, -8442,
   -7532, 8196, 7267, -7972, -7023, 7766, 6798, -7578, -6590, 7403,
   6397, -7241, -6215, 7090, 6045, -6948, -5885, 6816, 5734, -6691,
   -5590, 6573, 5454, -6462, -5324, 6357, 5201, -6257, -5083, 6162,
   4969, -6071, -4861, 5984, 4756, -5901, -4656, 5822, 4558, -5746,
   -4465, 5672, 4374, -5602, -4286, 5534, 4201, -5469, -4118, 5405,
   4037, -5344, -3959, 5285, 3883, -5227, -3808, 5171, 3735, -5117,
   -3663, 5064, 3593, -5012, -3525, 4962, 3458, -4914, -3391, 4866,
   3326, -4820, -3262, 4775, 3199, -4732, -3138, 4689, 3077, -4647,
   -3016, 4606, 2957, -4566, -2899, 4526, 2841, -4487, -2784, 4449,
   2728, -4411, -2671, 4374, 2615, -4338, -2560, 4303, 2505, -4268,
   -2451, 4233, 2397, -4200, -2343, 4166, 2290, -4133, -2237, 4100,
   2184, -4068, -2131, 4035, 2077, -4004, -2024, 3973, 1972, -3942,
   -1919, 3911, 1865, -3881, -1812, 3852, 1758, -3823, -1705, 3794,
   1651, -3766, -1597, 3738, 1543, -3711, -1489, 3684, 1434, -3657,
   -1379, 3632, 1325, -3606, -1270, 3580, 1214, -3555, -1159, 3530,
   1103, -3506, -1046, 3482, 990, -3458, -933, 3435, 875, -3411,
   -817, 3388, 758, -3365, -698, 3343, 636, -3322, -574, 3301,
   512, -3282, -450, 3263, 387, -3244, -324, 3226, 260, -3208,
   -195, 3191, 128, -3175, -61, 3160, -6, -3145, 74, 3132,
   -143, -3120, 213, 3109, -283, -3099, 353, 3091, -423, -3084,
   493, 3077, -564, -3071, 634, 3066, -704, -3062, 774, 3057,
   -843, -3052, 914, 3048, -985, -3045, 1055, 3041, -1126, -3037,
   1199, 3036, -1270, -3033, 1342, 3032, -1413, -3031, 1483, 3028,
   -1553, -3025, 1623, 3021, -1693, -3015, 1764, 3009, -1835, -3003,
   1904, 2995, -1972, -2985, 2039, 2971, -2106, -2954, 2174, 2934,
   -2240, -2911, 2303, 2881, -2365, -2844, 2428, 2802, -2486, -2750,
   2542, 2688, -2593, -2613, 2639, 2522, -2676, -2410, 2703, 2270,
   -2717, -2094, 2711, 1868, -2680, -1572, 2617, 1169, -2518, -602,
   2413, -193, -2404, 1124, 2462, -1962, -2130, 2236, -1057, -1383]


private def check (a b : ℕ) :=
  let s := -7394*100000^4 - 300000 * (data.map (fun x ↦ x ^ 4)).sum
  let n : ℤ := a+b*(B:ℤ)
  let z := test n data s 1 n
  decide (0 ≤ z) && checkDigits B 321 z.toNat

set_option maxRecDepth 8192
set_option maxHeartbeats 30000000

private def mesh : Finset (ℕ × ℕ) :=
  {(0,1), (1,2), (2,4), (4,8), (8,12), (12,16), (16,20), (20,24), (24,28), (28,30), (30,31), (31,32)}

private lemma cover : ∀ i ∈ Finset.range 32,
    ∃ v ∈ mesh, v.1 ≤ i ∧ i < v.2 := by decide +kernel

private lemma cert : ∀ v ∈ mesh, v.1 ≤ 32 ∧ v.2 ≤ 32 ∧ check v.1 v.2 = true := by
  decide +kernel
private lemma endpt : check 32 31 = true := by decide +kernel

private def s₀ : ℤ := -7394*100000^4 - 300000 * (data.map (fun d ↦ d^4)).sum
private lemma hd : ∀ d ∈ data, d.natAbs ≤ 100000 := by decide +kernel
private lemma hs : s₀.natAbs ≤ 10^30 := by decide +kernel
private lemma large : 2 * (10^30 * 256^(0+data.length)) < B := by decide +kernel

private lemma reward_bound_piece (a b : ℕ) (ha : a ≤ 32) (hb : b ≤ 32)
    (hc : check a b = true) {x θ : ℝ} (hx : 0 ≤ x)
    (he : (a : ℝ) + b*x = h x * cos θ) :
    0 ≤ (s₀:ℝ) + reward θ 0 data := by
  let n : ℤ := a+b*(B:ℤ)
  have p : Pack B x s₀ (h x ^ 0 * (s₀:ℝ)) (10^30*256^0) := by
    simpa using Pack.const (B:=B) (x:=x) hs
  have q : Pack B x 1 (h x ^ 0 * cos ((0:ℕ)*θ)) (256^0) := by
    simpa using Pack.const (B:=B) (x:=x) (M:=1) (a:=1) le_rfl
  have r : Pack B x n (h x ^ (0+1) * cos ((((0:ℕ):ℝ)+1)*θ)) (256^(0+1)) := by
    have r' := (Pack.const (B:=B) (x:=x) (M:=1) (a:=1) le_rfl).aff ha hb
    simpa [← he, n] using r'.mono (M' := 256) (by decide)
  have pk := test_spec a b ha hb x θ he data hd 0 s₀ 1 n _ p q r
  let z := test n data s₀ 1 n
  change (decide (0 ≤ z) && checkDigits B 321 z.toNat) = true at hc
  rw [Bool.and_eq_true, decide_eq_true_eq] at hc
  have hw := pk.nonneg hx large (Int.toNat_of_nonneg hc.1).symm hc.2
  exact nonneg_of_mul_nonneg_right hw (pow_pos (show 0 < h x by unfold h; positivity) _)

private lemma reward_bound (θ : ℝ) (hθ : 0 ≤ cos θ) :
    0 ≤ (s₀:ℝ) + reward θ 0 data := by
  rcases (cos_le_one θ).eq_or_lt with hc | hc
  · exact reward_bound_piece 32 31 le_rfl (by decide) endpt (x:=0) le_rfl (by norm_num [h,hc])
  let a := ⌊32*cos θ⌋₊
  have hn : 0 ≤ 32*cos θ := by positivity
  have ha : a < 32 := (Nat.floor_lt hn).mpr (by push_cast; linarith)
  obtain ⟨⟨i,j⟩, hv, hi, hj⟩ := cover a (mem_range.mpr ha)
  obtain ⟨hi',hj',he⟩ := cert (i,j) hv
  have hij : (a:ℝ)+1 ≤ j := by exact_mod_cast (show a+1 ≤ j from hj)
  have hp : 0 < (j:ℝ)-32*cos θ := sub_pos.mpr ((Nat.lt_floor_add_one _).trans_le hij)
  have hq : 0 ≤ 32*cos θ - i := sub_nonneg.mpr
    ((Nat.cast_le.mpr (show i ≤ a from hi)).trans (Nat.floor_le hn))
  refine reward_bound_piece i j hi' hj' he (div_nonneg hq hp.le) ?_
  unfold h
  field_simp
  ring

private noncomputable def weight (ds : List ℤ) (i : ℕ) : ℝ :=
  ((ds[i]?.getD 0 : ℤ) : ℝ) / 100000

noncomputable def line (d b : ℝ) := 4*d^3*b - 3*d^4

private lemma reward_sum (θ : ℝ) (k : ℕ) (ds : List ℤ) :
    reward θ k ds - 300000 * ((ds.map (fun d ↦ d^4)).sum : ℤ) =
      100000 * 100000^4 * ∑ i ∈ range ds.length,
        line (weight ds i) (cos (((k:ℝ)+i+1)*θ)) := by
  induction ds generalizing k with
  | nil => simp [reward]
  | cons d ds ih =>
    rw [reward, List.map_cons, List.sum_cons, List.length_cons, sum_range_succ']
    have hp : ∀ i, weight (d::ds) (i+1) = weight ds i := by
      intro i; simp [weight]
    simp only [hp, Nat.cast_add, Nat.cast_one, Nat.cast_zero, add_zero,
      show ∀ y : ℝ, (k:ℝ)+(y+1) = k+1+y by intro; ring]
    specialize ih (k+1)
    push_cast at ih ⊢
    rw [mul_add (100000 * 100000^4), ← ih,
      show weight (d::ds) 0 = (d:ℝ)/100000 by simp [weight]]
    unfold line
    ring

/-- Dual certificate for the fourth Fourier moment on a semicircle. -/
theorem tangent : ∃ d : ℕ → ℝ, ∀ θ, 0 ≤ cos θ →
    7394/100000 ≤ ∑ i ∈ range 320, line (d i) (cos (((i:ℝ)+1)*θ)) := by
  refine ⟨weight data, fun θ hθ ↦ ?_⟩
  have h₁ := reward_bound θ hθ
  have h₂ := reward_sum θ 0 data
  unfold s₀ at h₁
  push_cast at h₁ h₂
  simp only [zero_add, show data.length = 320 by decide] at h₂
  linarith

theorem line_le (d b : ℝ) : line d b ≤ b^4 := by
  have h : 0 ≤ (b-d)^2*((b+d)^2+2*d^2) := by positivity
  unfold line
  linarith

end Erdos241.Dual
