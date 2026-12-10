import Submission.UnitEdge

/-!
# A length-two edge forces at most seven points

Normalize the anchors to `(-1, 0)` and `(1, 0)`. For any other point, the
integer radii `r, s` satisfy `r - s ∈ {-1, 0, 1}` and `r + s ≥ 3`.
The perpendicular-bisector class contains at most one point: two distinct
points would make `s² - 1` a rational square, impossible for an integer `s ≥ 2`.
Each of the four nonzero-difference, fixed-height-sign classes also contains
at most one point. Its distance to the corresponding asymptote is less than
`1/2`, putting a chord strictly between two consecutive integers.

The remaining points therefore inject into `Option (Bool × Bool)`, a type
of cardinality five. Adding the two anchors gives the bound seven.

No hypothesis about four points on a circle is used. These are necessary
restrictions, not a proof of Erdős 213 and not a universal cardinality bound:
the cardinal bound requires an actual edge of length two.
-/

namespace Erdos213Certificates

open EuclideanGeometry

/-- For an integer `s ≥ 2`, the integer strictly between `(s - 1)²` and
`s²` cannot even be a rational square. -/
private theorem two_edge_rat_sq_ne (s : ℤ) (hs : 2 ≤ s) (q : ℚ) :
    q ^ 2 ≠ (s : ℚ) ^ 2 - 1 := by
  intro hq
  have his : IsSquare (s ^ 2 - 1) := by
    apply Rat.isSquare_intCast_iff.mp
    refine (isSquare_iff_exists_sq _).mpr ⟨q, ?_⟩
    push_cast
    exact hq.symm
  obtain ⟨k, hk⟩ := his
  have hlt : |k| < s := by
    apply (sq_lt_sq₀ (abs_nonneg k) (by omega : 0 ≤ s)).mp
    rw [sq_abs]
    nlinarith only [hk]
  have hle : |k| ≤ s - 1 := by omega
  have hsq : k ^ 2 ≤ (s - 1) ^ 2 := by
    rw [← sq_abs k]
    exact (sq_le_sq₀ (abs_nonneg k) (by omega : 0 ≤ s - 1)).mpr hle
  nlinarith only [hs, hk, hsq]

/-- Two different heights on the perpendicular bisector would give a
rational square root of `s² - 1`. Squaring avoids choosing a signed root. -/
private theorem two_edge_vertical_obstruction (r s t : ℤ) (hs : 2 ≤ s)
    (ht : t ≠ 0) (y z : ℝ)
    (hr : y ^ 2 + 1 = (r : ℝ) ^ 2)
    (hz : z ^ 2 + 1 = (s : ℝ) ^ 2)
    (hd : (y - z) ^ 2 = (t : ℝ) ^ 2) : False := by
  have hlin : (r : ℝ) ^ 2 - (s : ℝ) ^ 2 - (t : ℝ) ^ 2 = 2 * z * (y - z) := by
    nlinarith only [hr, hz, hd]
  have hid : ((r : ℝ) ^ 2 - (s : ℝ) ^ 2 - (t : ℝ) ^ 2) ^ 2 =
      (2 * (t : ℝ)) ^ 2 * ((s : ℝ) ^ 2 - 1) := by
    calc
      _ = (2 * z * (y - z)) ^ 2 := by rw [hlin]
      _ = (2 * (y - z)) ^ 2 * ((z ^ 2 + 1) - 1) := by ring
      _ = _ := by rw [mul_pow, hd, hz, mul_pow]
  have hidQ : ((r : ℚ) ^ 2 - (s : ℚ) ^ 2 - (t : ℚ) ^ 2) ^ 2 =
      (2 * (t : ℚ)) ^ 2 * ((s : ℚ) ^ 2 - 1) := by
    exact_mod_cast hid
  have htQ : (2 * (t : ℚ)) ≠ 0 := mul_ne_zero (by norm_num) (by exact_mod_cast ht)
  apply two_edge_rat_sq_ne s hs
    (((r : ℚ) ^ 2 - (s : ℚ) ^ 2 - (t : ℚ) ^ 2) / (2 * (t : ℚ)))
  rw [div_pow, hidQ, mul_div_cancel_left₀ _ (pow_ne_zero 2 htQ)]

/-- An upper half-hyperbola point with focal sum at least three is less
than `1/2` vertically from its asymptote. -/
private theorem two_edge_height_close {t y : ℝ} (ht : 3 ≤ t) (hy : 0 ≤ y)
    (hsq : y ^ 2 = 3 * (t ^ 2 - 4) / 16) :
    |y - Real.sqrt 3 * t / 4| < 1 / 2 := by
  let A := Real.sqrt 3 * t / 4
  have hsqrt : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsqrtpos : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg _
  have hsqrtgt : 4 / 3 < Real.sqrt 3 := by nlinarith only [hsqrt, hsqrtpos]
  have hA : 1 < A := by
    have hmul := mul_nonneg hsqrtpos (sub_nonneg.mpr ht)
    dsimp [A]
    nlinarith only [hsqrtgt, hmul]
  have hyA : y ^ 2 = A ^ 2 - 3 / 4 := by
    dsimp [A]
    rw [div_pow, mul_pow, hsqrt]
    nlinarith only [hsq]
  have hlt : y < A := by
    apply (sq_lt_sq₀ hy (by linarith : 0 ≤ A)).mp
    linarith only [hyA]
  have hgt : A - 1 / 2 < y := by
    apply (sq_lt_sq₀ (by linarith : 0 ≤ A - 1 / 2) hy).mp
    nlinarith only [hyA, hA]
  change |y - A| < 1 / 2
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-- The two focal distance equations determine the horizontal coordinate
and, for a radius difference of absolute value one, the squared height. -/
private theorem two_edge_coordinates {x y r s : ℝ}
    (ha : (x + 1) ^ 2 + y ^ 2 = r ^ 2)
    (hb : (x - 1) ^ 2 + y ^ 2 = s ^ 2) :
    x = (r - s) * (r + s) / 4 ∧
      ((r - s) ^ 2 = 1 → y ^ 2 = 3 * ((r + s) ^ 2 - 4) / 16) := by
  have hx : x = (r - s) * (r + s) / 4 := by nlinarith only [ha, hb]
  refine ⟨hx, ?_⟩
  intro hk
  have hxx : 16 * x ^ 2 = (r + s) ^ 2 := by
    rw [hx]
    calc
      _ = (r - s) ^ 2 * (r + s) ^ 2 := by ring
      _ = _ := by rw [hk, one_mul]
  nlinarith only [ha, hb, hk, hxx]

/-- Compare two upper half-hyperbola points through their asymptote
points, using the triangle inequality and the two errors of size `< 1/2`. -/
private theorem two_edge_half_branch_bound {k t u y z m : ℝ}
    (hk : k ^ 2 = 1) (ht : 3 ≤ t) (hu : 3 ≤ u) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hysq : y ^ 2 = 3 * (t ^ 2 - 4) / 16)
    (hzsq : z ^ 2 = 3 * (u ^ 2 - 4) / 16) (hm : 0 ≤ m)
    (hd : m ^ 2 = (k * t / 4 - k * u / 4) ^ 2 + (y - z) ^ 2) :
    m < |t - u| / 2 + 1 := by
  let P : Plane := WithLp.toLp 2 ![k * t / 4, y]
  let Q : Plane := WithLp.toLp 2 ![k * u / 4, z]
  let A : Plane := WithLp.toLp 2 ![k * t / 4, Real.sqrt 3 * t / 4]
  let B : Plane := WithLp.toLp 2 ![k * u / 4, Real.sqrt 3 * u / 4]
  have hPQ : dist P Q = m := by
    apply (sq_eq_sq₀ dist_nonneg hm).mp
    rw [dist_sq_coordinates]
    exact hd.symm
  have hPA : dist P A = |y - Real.sqrt 3 * t / 4| := by
    apply (sq_eq_sq₀ dist_nonneg (abs_nonneg _)).mp
    rw [dist_sq_coordinates, sq_abs]
    change (k * t / 4 - k * t / 4) ^ 2 + (y - Real.sqrt 3 * t / 4) ^ 2 = _
    ring
  have hBQ : dist B Q = |z - Real.sqrt 3 * u / 4| := by
    apply (sq_eq_sq₀ dist_nonneg (abs_nonneg _)).mp
    rw [dist_sq_coordinates, sq_abs]
    change (k * u / 4 - k * u / 4) ^ 2 + (Real.sqrt 3 * u / 4 - z) ^ 2 = _
    ring
  have hAB : dist A B = |t - u| / 2 := by
    apply (sq_eq_sq₀ dist_nonneg (div_nonneg (abs_nonneg _) (by norm_num))).mp
    rw [dist_sq_coordinates, div_pow, sq_abs]
    change (k * t / 4 - k * u / 4) ^ 2 +
      (Real.sqrt 3 * t / 4 - Real.sqrt 3 * u / 4) ^ 2 = (t - u) ^ 2 / 2 ^ 2
    calc
      _ = (k ^ 2 + Real.sqrt 3 ^ 2) * (t - u) ^ 2 / 16 := by ring
      _ = _ := by rw [hk, Real.sq_sqrt (by norm_num)]; ring
  have h := dist_triangle4 P A B Q
  rw [hPQ, hPA, hBQ, hAB] at h
  have hp := two_edge_height_close ht hy hysq
  have hq := two_edge_height_close hu hz hzsq
  linarith only [h, hp, hq]

/-- A same-bucket pair is impossible: use the rational-square obstruction
in the middle bucket, and consecutive integers in every signed outer bucket. -/
private theorem two_edge_bucket_obstruction {r s u v m x y z w : ℝ}
    (hrint : r ∈ Set.range (Int.cast : ℤ → ℝ))
    (huint : u ∈ Set.range (Int.cast : ℤ → ℝ))
    (hmint : m ∈ Set.range (Int.cast : ℤ → ℝ))
    (ha : (x + 1) ^ 2 + y ^ 2 = r ^ 2)
    (hb : (x - 1) ^ 2 + y ^ 2 = s ^ 2)
    (hc : (z + 1) ^ 2 + w ^ 2 = u ^ 2)
    (hd : (z - 1) ^ 2 + w ^ 2 = v ^ 2)
    (hm : (x - z) ^ 2 + (y - w) ^ 2 = m ^ 2)
    (htri : |r - u| < m)
    (hk : r - s = -1 ∨ r - s = 0 ∨ r - s = 1)
    (heq : r - s = u - v) (ht : 3 ≤ r + s) (hu : 3 ≤ u + v)
    (hsign : r - s ≠ 0 → (0 ≤ y ↔ 0 ≤ w)) : False := by
  obtain ⟨hx, hy⟩ := two_edge_coordinates ha hb
  obtain ⟨hz, hw⟩ := two_edge_coordinates hc hd
  obtain ⟨R, hR⟩ := hrint
  obtain ⟨U, hU⟩ := huint
  obtain ⟨M, hM⟩ := hmint
  by_cases hzero : r - s = 0
  · have hz0 : u - v = 0 := heq.symm.trans hzero
    rw [hzero, zero_mul, zero_div] at hx
    rw [hz0, zero_mul, zero_div] at hz
    have hU2 : (2 : ℤ) ≤ U := by
      have hR3 : (3 : ℝ) ≤ 2 * (U : ℝ) := by linarith only [hu, hz0, hU]
      have hZ3 : (3 : ℤ) ≤ 2 * U := by exact_mod_cast hR3
      omega
    have hM0 : M ≠ 0 := by
      intro he
      have hm0 : m = 0 := by simpa only [he, Int.cast_zero] using hM.symm
      have hn := abs_nonneg (r - u)
      linarith only [htri, hm0, hn]
    apply two_edge_vertical_obstruction R U M hU2 hM0 y w
    · rw [hR]
      nlinarith only [ha, hx]
    · rw [hU]
      nlinarith only [hc, hz]
    · rw [hM]
      nlinarith only [hm, hx, hz]
  · have hk1 : (r - s) ^ 2 = 1 := by
      rcases hk with hk | hk | hk
      · rw [hk]; norm_num
      · exact False.elim (hzero hk)
      · rw [hk]; norm_num
    have hkq : (u - v) ^ 2 = 1 := by rw [← heq]; exact hk1
    have habsq : (|y| - |w|) ^ 2 = (y - w) ^ 2 := by
      by_cases hypos : 0 ≤ y
      · rw [abs_of_nonneg hypos, abs_of_nonneg ((hsign hzero).mp hypos)]
      · have hwneg : ¬ 0 ≤ w := fun hwpos => hypos ((hsign hzero).mpr hwpos)
        rw [abs_of_neg (lt_of_not_ge hypos), abs_of_neg (lt_of_not_ge hwneg)]
        ring
    have hz' : z = (r - s) * (u + v) / 4 := by rw [heq]; exact hz
    have hmsq : m ^ 2 = ((r - s) * (r + s) / 4 - (r - s) * (u + v) / 4) ^ 2 +
        (|y| - |w|) ^ 2 := by
      rw [← hx, ← hz', habsq]
      exact hm.symm
    have hbound := two_edge_half_branch_bound hk1 ht hu (abs_nonneg y) (abs_nonneg w)
      (by simpa only [sq_abs] using hy hk1) (by simpa only [sq_abs] using hw hkq)
      ((abs_nonneg (r - u)).trans htri.le) hmsq
    have hdelta : (r + s) - (u + v) = 2 * (r - u) := by linarith only [heq]
    rw [hdelta, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hbound
    have hupper : m < |r - u| + 1 := by linarith only [hbound]
    rw [← hR, ← hU, ← hM] at hupper htri
    have hlowZ : |R - U| < M := by exact_mod_cast htri
    have huppZ : M < |R - U| + 1 := by exact_mod_cast hupper
    omega

/-- Translate and rotate a length-two edge to `(-1, 0), (1, 0)` without
changing any squared distance. -/
private theorem exists_two_edge_frame {a b : Plane} (hab : dist a b = 2) :
    ∃ X Y : Plane → ℝ,
      (∀ p, (X p + 1) ^ 2 + Y p ^ 2 = dist a p ^ 2) ∧
      (∀ p, (X p - 1) ^ 2 + Y p ^ 2 = dist b p ^ 2) ∧
      (∀ p q, (X p - X q) ^ 2 + (Y p - Y q) ^ 2 = dist p q ^ 2) := by
  let u := (b 0 - a 0) / 2
  let v := (b 1 - a 1) / 2
  let X := fun p : Plane => u * (p 0 - a 0) + v * (p 1 - a 1) - 1
  let Y := fun p : Plane => -v * (p 0 - a 0) + u * (p 1 - a 1)
  have huv : u ^ 2 + v ^ 2 = 1 := by
    have h := dist_sq_coordinates b a
    rw [dist_comm b a, hab] at h
    dsimp [u, v]
    nlinarith only [h]
  have hXa : X a = -1 := by simp [X]
  have hYa : Y a = 0 := by simp [Y]
  have hXb : X b = 1 := by
    dsimp [X, u, v]
    dsimp [u, v] at huv
    nlinarith only [huv]
  have hYb : Y b = 0 := by dsimp [Y, u, v]; ring
  have hsq (p q : Plane) :
      (X p - X q) ^ 2 + (Y p - Y q) ^ 2 = dist p q ^ 2 := by
    calc
      _ = (u ^ 2 + v ^ 2) * ((p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2) := by
        dsimp [X, Y]
        ring
      _ = _ := by rw [huv, one_mul, ← dist_sq_coordinates]
  refine ⟨X, Y, ?_, ?_, hsq⟩
  · intro p
    have h := hsq a p
    rw [hXa, hYa] at h
    nlinarith only [h]
  · intro p
    have h := hsq b p
    rw [hXb, hYb] at h
    nlinarith only [h]

/-- Strict triangle inequalities and integrality give the three possible
radius differences and the lower bound on the radius sum. -/
private theorem two_edge_radii {a b p : Plane} (hab : dist a b = 2)
    (htri : ¬ Collinear ℝ {a, b, p})
    (hap : dist a p ∈ Set.range (Int.cast : ℤ → ℝ))
    (hbp : dist b p ∈ Set.range (Int.cast : ℤ → ℝ)) :
    (dist a p - dist b p = -1 ∨ dist a p - dist b p = 0 ∨
      dist a p - dist b p = 1) ∧ 3 ≤ dist a p + dist b p := by
  obtain ⟨r, hr⟩ := hap
  obtain ⟨s, hs⟩ := hbp
  have h₁ : dist a p < dist a b + dist b p :=
    dist_lt_dist_add_dist_iff.mpr (fun h => htri h.collinear)
  have h₂ : dist b p < dist b a + dist a p :=
    dist_lt_dist_add_dist_iff.mpr (fun h => htri (by
      simpa only [Set.insert_comm] using h.collinear))
  have h₃ : dist a b < dist a p + dist p b :=
    dist_lt_dist_add_dist_iff.mpr (fun h => htri (by
      simpa only [Set.pair_comm] using h.collinear))
  rw [hab, ← hr, ← hs] at h₁
  rw [dist_comm b a, hab, ← hr, ← hs] at h₂
  rw [dist_comm p b, hab, ← hr, ← hs] at h₃
  have h₁Z : r < 2 + s := by exact_mod_cast h₁
  have h₂Z : s < 2 + r := by exact_mod_cast h₂
  have h₃Z : 2 < r + s := by exact_mod_cast h₃
  have hk : r - s = -1 ∨ r - s = 0 ∨ r - s = 1 := by omega
  have ht : 3 ≤ r + s := by omega
  rw [← hr, ← hs]
  constructor
  · exact_mod_cast hk
  · exact_mod_cast ht

/-- Noncollinearity makes the reverse triangle inequality strict. -/
private theorem strict_reverse_triangle {a p q : Plane}
    (htri : ¬ Collinear ℝ {a, p, q}) :
    |dist a p - dist a q| < dist p q := by
  have h₁ : dist a p < dist a q + dist q p :=
    dist_lt_dist_add_dist_iff.mpr (fun h => htri (by
      simpa only [Set.pair_comm] using h.collinear))
  have h₂ : dist a q < dist a p + dist p q :=
    dist_lt_dist_add_dist_iff.mpr (fun h => htri h.collinear)
  rw [dist_comm q p] at h₁
  exact abs_lt.mpr ⟨by linarith only [h₂], by linarith only [h₁]⟩

/-- A length-two edge forces at most seven points in a finite planar set with
no three collinear and pairwise integral distances. No circle hypothesis is
needed. This is a restriction conditional on an actual edge of length two,
not an absolute cardinality bound. -/
theorem ncard_le_seven_of_two_edge {S : Set Plane} (hfin : S.Finite)
    (htri : NonTrilinear S)
    (hdist : S.Pairwise (fun a b => dist a b ∈ Set.range (Int.cast : ℤ → ℝ)))
    {a b : Plane} (ha : a ∈ S) (hb : b ∈ S) (hab : dist a b = 2) :
    S.ncard ≤ 7 := by
  classical
  have habne : a ≠ b := by
    intro heq
    simp [heq] at hab
  obtain ⟨X, Y, hA, hB, hsq⟩ := exists_two_edge_frame hab
  let K := fun p : Plane => dist a p - dist b p
  have hdata (p : Plane) (hp : p ∈ S \ {a, b}) :
      (K p = -1 ∨ K p = 0 ∨ K p = 1) ∧ 3 ≤ dist a p + dist b p := by
    have hpnot : p ≠ a ∧ p ≠ b := by
      simpa only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] using hp.2
    exact two_edge_radii hab (htri ha hb hp.1 habne hpnot.2.symm hpnot.1.symm)
      (hdist ha hp.1 hpnot.1.symm) (hdist hb hp.1 hpnot.2.symm)
  -- The middle bucket ignores height sign; the four outer buckets retain it.
  let code : Plane → Option (Bool × Bool) := fun p =>
    if K p = 0 then none else some (decide (K p = 1), decide (0 ≤ Y p))
  have hinj : Set.InjOn code (S \ {a, b}) := by
    intro p hp q hq hcode
    by_contra hpq
    have hpnot : p ≠ a ∧ p ≠ b := by
      simpa only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] using hp.2
    have hqnot : q ≠ a ∧ q ≠ b := by
      simpa only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] using hq.2
    obtain ⟨hkp, htp⟩ := hdata p hp
    obtain ⟨hkq, htq⟩ := hdata q hq
    have hbuckets : K p = K q ∧ (K p ≠ 0 → (0 ≤ Y p ↔ 0 ≤ Y q)) := by
      by_cases hzp : K p = 0
      · have hzq : K q = 0 := by
          by_contra hzq
          simp [code, hzp, hzq] at hcode
        exact ⟨hzp.trans hzq.symm, fun h => False.elim (h hzp)⟩
      · have hzq : K q ≠ 0 := by
          intro hzq
          simp [code, hzp, hzq] at hcode
        have he : (K p = 1 ↔ K q = 1) ∧ (0 ≤ Y p ↔ 0 ≤ Y q) := by
          simpa only [code, if_neg hzp, if_neg hzq, Option.some.injEq,
            Prod.mk.injEq, decide_eq_decide] using hcode
        refine ⟨?_, fun _ => he.2⟩
        rcases hkp with hkp | hkp | hkp <;>
          rcases hkq with hkq | hkq | hkq <;> simp_all
    have hlow := strict_reverse_triangle
      (htri ha hp.1 hq.1 hpnot.1.symm hpq hqnot.1.symm)
    exact two_edge_bucket_obstruction
      (hdist ha hp.1 hpnot.1.symm) (hdist ha hq.1 hqnot.1.symm)
      (hdist hp.1 hq.1 hpq) (hA p) (hB p) (hA q) (hB q) (hsq p q)
      hlow hkp hbuckets.1 htp htq hbuckets.2
  have hrem : (S \ {a, b}).ncard ≤ 5 := by
    calc
      _ ≤ (Set.univ : Set (Option (Bool × Bool))).ncard :=
        Set.ncard_le_ncard_of_injOn code (fun _ _ => Set.mem_univ _) hinj
      _ = 5 := by simp
  have hcard := Set.ncard_sdiff_add_ncard_of_subset (Set.pair_subset ha hb) hfin
  rw [Set.ncard_pair habne] at hcard
  omega

/-- With at least eight points, every distance between distinct points is
at least three. Only no-three-collinear and integral distances are used. -/
theorem three_le_dist_of_eight_le_ncard {S : Set Plane} (hfin : S.Finite)
    (htri : NonTrilinear S)
    (hdist : S.Pairwise (fun a b => dist a b ∈ Set.range (Int.cast : ℤ → ℝ)))
    (hcard : 8 ≤ S.ncard) {a b : Plane} (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) :
    (3 : ℝ) ≤ dist a b := by
  have htwo := two_le_dist_of_four_le_ncard hfin htri hdist (by omega) ha hb hab
  obtain ⟨k, hk⟩ := hdist ha hb hab
  have hk2 : (2 : ℤ) ≤ k := by
    rw [← hk] at htwo
    exact_mod_cast htwo
  have hkne : k ≠ 2 := by
    intro heq
    have hedge : dist a b = 2 := by simpa only [heq, Int.cast_ofNat] using hk.symm
    have hbound := ncard_le_seven_of_two_edge hfin htri hdist ha hb hedge
    omega
  have hk3 : (3 : ℤ) ≤ k := by omega
  rw [← hk]
  exact_mod_cast hk3

/-- The minimum-distance conclusion in pairwise form. -/
theorem pairwise_three_le_dist_of_eight_le_ncard {S : Set Plane} (hfin : S.Finite)
    (htri : NonTrilinear S)
    (hdist : S.Pairwise (fun a b => dist a b ∈ Set.range (Int.cast : ℤ → ℝ)))
    (hcard : 8 ≤ S.ncard) : S.Pairwise (fun a b => (3 : ℝ) ≤ dist a b) := by
  intro a ha b hb hab
  exact three_le_dist_of_eight_le_ncard hfin htri hdist hcard ha hb hab

end Erdos213Certificates

-- Trust audit: only propext, Classical.choice, and Quot.sound are allowed.
#print axioms Erdos213Certificates.ncard_le_seven_of_two_edge
#print axioms Erdos213Certificates.three_le_dist_of_eight_le_ncard
#print axioms Erdos213Certificates.pairwise_three_le_dist_of_eight_le_ncard
