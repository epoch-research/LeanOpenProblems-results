import FormalConjecturesUtil

/-!
# A finite cosine test on the half-circle

The 64 weights are cubes of rationals. They were found by minimizing the sum
of the `4/3` powers subject to the cosine constraints on a 691-point mesh,
then scaling and rounding the cube roots. No mesh or floating-point assertion
enters the proof. We clear denominators, put `u = cos x`, and check the signs
of integer Bernstein coefficients on seven subintervals of `[0,1]`.
`test_norm_exact` gives the exact value `(24098418455818051 / 10^16)^3`.
-/

namespace Erdos241.Green

/-- Numerators of the signed cube roots in frequency order, starting at 1. -/
def testRoots : List ℤ :=
  [11337, -7281, -6184, 5367, 4646, -4479, -3824, 3940,
   3285, -3569, -2890, 3291, 2581, -3072, -2325, 2893,
   2107, -2741, -1914, 2609, 1740, -2492, -1580, 2387,
   1428, -2290, -1283, 2201, 1142, -2118, -1002, 2040,
   862, -1966, -719, 1897, 571, -1832, -418, 1773,
   256, -1722, -87, 1679, -90, -1646, 274, 1625,
   -463, -1615, 653, 1609, -841, -1601, 1027, 1578,
   -1208, -1515, 1373, 1355, -1481, -884, 1419, -1124]

/-- The frequencies `1, …, 64`. -/
def testSupport : Finset ℕ := Finset.Ico 1 65

/-- Weight at each frequency (zero outside `testSupport`). -/
noncomputable def testWeight (j : ℕ) : ℝ :=
  (((0 :: testRoots).getD j 0 : ℤ) / (10000 : ℝ)) ^ 3

/- ### Integer polynomial arithmetic and its real interpretation -/

private noncomputable def val (t : ℝ) : List ℤ → ℝ
  | [] => 0
  | c :: p => c + t * val t p

private def plus : List ℤ → List ℤ → List ℤ
  | [], q => q
  | c :: p, [] => c :: p
  | c :: p, e :: q => (c + e) :: plus p q

private def scale (c : ℤ) (p : List ℤ) : List ℤ := p.map (c * ·)

private theorem val_plus (t : ℝ) (p q : List ℤ) :
    val t (plus p q) = val t p + val t q := by
  induction p generalizing q with
  | nil => simp [plus, val]
  | cons c p ih => cases q <;> simp [plus, val, ih, mul_add]; ring

private theorem val_scale (t : ℝ) (c : ℤ) (p : List ℤ) :
    val t (scale c p) = c * val t p := by
  induction p with
  | nil => simp [scale, val]
  | cons e p ih =>
    change (↑(c * e) : ℝ) + t * val t (scale c p) = _
    rw [Int.cast_mul, ih, val]; ring

private theorem val_nonneg (t : ℝ) (ht : 0 ≤ t) (p : List ℤ)
    (hp : p.all (fun c => decide (0 ≤ c)) = true) : 0 ≤ val t p := by
  induction p with
  | nil => simp [val]
  | cons c p ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hp
    exact add_nonneg (by exact_mod_cast hp.1) (mul_nonneg ht (ih hp.2))

private theorem val_cont (p : List ℤ) : Continuous (fun t => val t p) := by
  induction p with
  | nil => exact continuous_const
  | cons c p ih => exact continuous_const.add (continuous_id.mul ih)

/- ### The cosine recurrence -/

private def series : List ℤ → List ℤ → List ℤ → List ℤ
  | [], _, _ => []
  | c :: l, p, q => plus (scale (c ^ 3) p)
      (series l q (plus (0 :: scale 2 q) (scale (-1) p)))

private theorem cos_step (n : ℕ) (x : ℝ) :
    2 * Real.cos x * Real.cos ((n + 1 : ℕ) * x) - Real.cos (n * x) =
      Real.cos ((n + 2 : ℕ) * x) := by
  push_cast
  rw [mul_right_comm 2, Real.two_mul_cos_mul_cos]
  rw [show (↑n + 1) * x - x = (n : ℝ) * x by ring,
    show (↑n + 1) * x + x = ((n : ℝ) + 2) * x by ring]
  ring

private theorem val_series (l p q : List ℤ) (x : ℝ) (n : ℕ)
    (hp : val (Real.cos x) p = Real.cos (n * x))
    (hq : val (Real.cos x) q = Real.cos ((n + 1 : ℕ) * x)) :
    val (Real.cos x) (series l p q) = ∑ i ∈ Finset.range l.length,
      (l.getD i 0 : ℝ) ^ 3 * Real.cos ((n + i : ℕ) * x) := by
  induction l generalizing n p q with
  | nil => simp [series, val]
  | cons c l ih =>
    have hn : val (Real.cos x) (plus (0 :: scale 2 q) (scale (-1) p)) =
        Real.cos ((n + 2 : ℕ) * x) := by
      rw [val_plus, val, val_scale, val_scale, hp, hq, ← cos_step]
      push_cast; ring
    rw [series, val_plus, val_scale, hp, ih _ _ (n + 1) hq hn,
      List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.add_zero, Int.cast_pow]
    rw [add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [Nat.add_right_comm n 1 i, Nat.add_assoc]

private def testPoly : List ℤ :=
  plus [-(10000 ^ 3)] (series testRoots [0, 1] [-1, 0, 2])

/- ### Checking an interval in Bernstein coordinates

On `[a/d,b/d)` substitute `u = (a + b*z)/(d + d*z)`, with `z ≥ 0`.
`chart` returns integer numerator and denominator polynomials for `p(u)`.
The denominator is a power of `d + d*z`; hence nonnegative coefficients
of the numerator certify the whole interval, not just its endpoints.
-/

private def linMul (a b : ℤ) (q : List ℤ) : List ℤ :=
  plus (scale a q) (0 :: scale b q)

private theorem val_linMul (a b : ℤ) (q : List ℤ) (z : ℝ) :
    val z (linMul a b q) = (a + b * z) * val z q := by
  rw [linMul, val_plus, val, val_scale, val_scale]
  push_cast; ring

private def chart (a b d : ℤ) : List ℤ → List ℤ × List ℤ
  | [] => ([], [1])
  | c :: p =>
    let (q, r) := chart a b d p
    let s := linMul d d r
    (plus (scale c s) (linMul a b q), s)

private theorem chart_spec (a b d : ℤ) (p : List ℤ) (z u : ℝ)
    (hpos : 0 < (d : ℝ) + d * z) (hu : ((d : ℝ) + d * z) * u = a + b * z) :
    val z (chart a b d p).1 = val z (chart a b d p).2 * val u p ∧
      0 < val z (chart a b d p).2 := by
  induction p with
  | nil => norm_num [chart, val]
  | cons c p ih =>
    simp only [chart, val_plus, val_scale, val_linMul, val, ih.1, ← hu]
    exact ⟨by ring, mul_pos hpos ih.2⟩

private theorem on_interval (a b d : ℤ) (p : List ℤ) (u : ℝ) (hd : 0 < d)
    (hl : a ≤ d * u) (hr : d * u < b)
    (h : (chart a b d p).1.all (fun c => decide (0 ≤ c)) = true) :
    0 ≤ val u p := by
  let z := (d * u - a) / (b - d * u)
  have hz : 0 ≤ z := div_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hr.le)
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have hz' : ((d : ℝ) + d * z) * u = a + b * z := by
    dsimp [z]; field_simp [(sub_pos.mpr hr).ne']; ring
  have hs := chart_spec a b d p z u (by positivity) hz'
  exact nonneg_of_mul_nonneg_right (hs.1 ▸ val_nonneg _ hz _ h) hs.2

private def cover (d : ℤ) (p : List ℤ) (a : ℤ) : List ℤ → Bool
  | [] => decide (d ≤ a)
  | b :: bs => (chart a b d p).1.all (fun c => decide (0 ≤ c)) && cover d p b bs

private theorem cover_spec (d : ℤ) (hd : 0 < d) (p : List ℤ) (a : ℤ) (bs : List ℤ)
    (u : ℝ) (hl : a ≤ d * u) (hr : u < 1) (h : cover d p a bs = true) :
    0 ≤ val u p := by
  induction bs generalizing a with
  | nil =>
    have hda : d ≤ a := of_decide_eq_true h
    have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
    have hda' : (d : ℝ) ≤ a := by exact_mod_cast hda
    linarith [mul_lt_mul_of_pos_left hr hd']
  | cons b bs ih =>
    simp only [cover, Bool.and_eq_true] at h
    by_cases hb : d * u < b
    · exact on_interval a b d p u hd hl hb h.1
    · exact ih b (le_of_not_gt hb) h.2

-- Materialize the intermediate power-basis polynomial; the equality itself
-- is checked by the kernel, irrespective of how the proposed list was found.
private def powerCoeffs : List ℤ := eval% testPoly

private theorem to_power : testPoly = powerCoeffs := by decide +kernel

set_option maxHeartbeats 2000000 in
private theorem checked : cover 32 testPoly 0 [2, 5, 10, 17, 25, 31, 32] = true := by
  rw [to_power]
  simp only [cover, Bool.and_eq_true, decide_eq_true_eq]
  -- Separate kernel reductions keep the individual checks small.
  repeat' apply And.intro
  all_goals decide +kernel

private theorem testPoly_nonneg (u : ℝ) (hu : u ∈ Set.Icc 0 1) : 0 ≤ val u testPoly := by
  have h : Set.Ico (0 : ℝ) 1 ⊆ {t | 0 ≤ val t testPoly} := by
    intro t ht
    exact cover_spec _ (by decide) _ _ _ t (by push_cast; linarith [ht.1]) ht.2 checked
  have hc := closure_minimal h (isClosed_le continuous_const (val_cont testPoly))
  rw [closure_Ico (by norm_num : (0 : ℝ) ≠ 1)] at hc
  exact hc hu

/-- The finite test majorizes 1 on the entire closed half-circle. -/
theorem test_majorizes_one (x : ℝ) (hx : |x| ≤ Real.pi / 2) :
    1 ≤ ∑ j ∈ testSupport, testWeight j * Real.cos (j * x) := by
  have hp := testPoly_nonneg (Real.cos x)
    ⟨Real.cos_nonneg_of_mem_Icc (abs_le.mp hx), Real.cos_le_one x⟩
  have h₁ : val (Real.cos x) [0, 1] = Real.cos ((1 : ℕ) * x) := by simp [val]
  have h₂ : val (Real.cos x) [-1, 0, 2] = Real.cos ((1 + 1 : ℕ) * x) := by
    norm_num [val, Real.cos_two_mul]; ring
  rw [testPoly, val_plus, val_series _ _ _ x 1 h₁ h₂] at hp
  have h : 0 ≤ -(10000 : ℝ) ^ 3 + ∑ i ∈ Finset.range 64,
      (testRoots.getD i 0 : ℝ) ^ 3 * Real.cos ((1 + i : ℕ) * x) := by
    simpa only [val, Int.cast_neg, Int.cast_pow, Int.cast_ofNat, mul_zero, add_zero,
      show testRoots.length = 64 by rfl] using hp
  rw [testSupport, Finset.sum_Ico_eq_sum_range]
  simp only [testWeight, Nat.one_add, List.getD_cons_succ, div_pow, div_mul_eq_mul_div]
  rw [← Finset.sum_div]
  apply (le_div_iff₀ (by norm_num)).2
  simp only [Nat.one_add] at h
  linarith

private theorem cube_rpow (y : ℝ) : |y ^ 3| ^ (4 / 3 : ℝ) = y ^ 4 := by
  rw [abs_pow, ← Real.rpow_natCast_mul (abs_nonneg _) 3,
    show (3 : ℕ) * (4 / 3 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  exact (by decide : Even 4).pow_abs _

/-- Exact cubed sum of the `4/3` powers of the weights. -/
theorem test_norm_exact : (∑ j ∈ testSupport, |testWeight j| ^ (4 / 3 : ℝ)) ^ 3 =
    (24098418455818051 / 10000 ^ 4 : ℝ) ^ 3 := by
  have hm : ∑ i ∈ Finset.range 64, (testRoots.getD i 0) ^ 4 = (24098418455818051 : ℤ) := by
    decide +kernel
  have h : ∑ i ∈ Finset.range 64, (testRoots.getD i 0 : ℝ) ^ 4 = (24098418455818051 : ℝ) := by
    exact_mod_cast hm
  rw [testSupport, Finset.sum_Ico_eq_sum_range]
  simp only [testWeight, Nat.one_add, List.getD_cons_succ, cube_rpow]
  simp_rw [div_pow]
  rw [← Finset.sum_div, h, div_pow]

/-- A finite trigonometric dual certificate with norm cube at most 14. -/
theorem exists_test : ∃ (S : Finset ℕ) (w : ℕ → ℝ), (∀ j ∈ S, 0 < j) ∧
    (∀ x : ℝ, |x| ≤ Real.pi / 2 → 1 ≤ ∑ j ∈ S, w j * Real.cos (j * x)) ∧
    (∑ j ∈ S, |w j| ^ (4 / 3 : ℝ)) ^ 3 ≤ 14 := by
  refine ⟨testSupport, testWeight, fun j hj => (Finset.mem_Ico.mp hj).1,
    test_majorizes_one, ?_⟩
  rw [test_norm_exact]
  norm_num

end Erdos241.Green
