import Submission.Twin713

/-!
# Neighborhood ball sizes from twin moments at one vertex

`twin_ball_bounds` gives the two ball sizes used by `exists_packing`. All
hypotheses are local to one row of `T`; in particular, symmetry is not needed.
The small ball contains the strong twins left after removing degree outliers.
For the large ball, only the first moment and the palette inclusion are needed.
-/

namespace Erdos713.Compress

open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj] (T : V → Finset V)

/-- Exact neighborhood distance, using the actual codegree even on the diagonal. -/
theorem ndist_eq_degree_add_degree_sub_two_mul_satCodeg (x y : V) :
    ndist G x y = (G.degree x : ℝ) + G.degree y - 2 * satCodeg G x y := by
  have h (a b : V) : ((G.neighborFinset a \ G.neighborFinset b).card : ℝ) +
      satCodeg G a b = G.degree a := by
    rw [satCodeg, ← G.card_neighborFinset_eq_degree a]
    exact_mod_cast Finset.card_sdiff_add_card_inter (G.neighborFinset a) (G.neighborFinset b)
  have hy := h y x
  rw [satCodeg_comm G y x] at hy
  rw [ndist, Finset.card_union_of_disjoint disjoint_sdiff_sdiff, Nat.cast_add]
  linarith only [h x y, hy]

private theorem codeg_le_degree (x y : V) : (satCodeg G x y : ℝ) ≤ G.degree x := by
  rw [satCodeg, ← G.card_neighborFinset_eq_degree x]
  exact Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_left)

/-- Palette members that share at least a `1 - u` fraction of the neighbors of `x`. -/
noncomputable def twinStrong (u : ℝ) (x : V) : Finset V :=
  (T x).filter fun y => (1 - u) * G.degree x ≤ (satCodeg G x y : ℝ)

variable {G T} in
@[simp] theorem mem_twinStrong {u : ℝ} {x y : V} : y ∈ twinStrong G T u x ↔
    y ∈ T x ∧ (1 - u) * G.degree x ≤ (satCodeg G x y : ℝ) := Finset.mem_filter

/-- Only strong twins need a correction to the bound `c² ≤ (1-u) deg(x) c`.
On each such vertex the correction is at most `u deg(x)²`. -/
theorem twin_square_le_mass_add_strong (x : V) {u : ℝ} (hu : 0 ≤ u) :
    twinSquare G T x ≤ (1 - u) * G.degree x * twinMass G T x +
      u * (G.degree x : ℝ) ^ 2 * (twinStrong G T u x).card := by
  let D : ℝ := G.degree x
  let c (y : V) : ℝ := satCodeg G x y
  have hD : 0 ≤ D := Nat.cast_nonneg _
  have h (y : V) : c y ^ 2 ≤ (1 - u) * D * c y +
      (if (1 - u) * D ≤ c y then u * D ^ 2 else 0) := by
    have hc : 0 ≤ c y := Nat.cast_nonneg _
    have hle : c y ≤ D := codeg_le_degree G x y
    split_ifs with hstrong
    · linarith only [mul_le_mul_of_nonneg_right hle hc,
        mul_le_mul_of_nonneg_left hle (mul_nonneg hu hD)]
    · linarith only [mul_le_mul_of_nonneg_right (lt_of_not_ge hstrong).le hc]
  calc
    twinSquare G T x ≤ ∑ y ∈ T x, ((1 - u) * D * c y +
        if (1 - u) * D ≤ c y then u * D ^ 2 else 0) := Finset.sum_le_sum fun y _ => h y
    _ = _ := by
      simp only [D, c, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_filter,
        Finset.sum_const, nsmul_eq_mul, twinMass, twinStrong]
      ring

/-- Near saturation of both row moments forces at least `(1-22u)s` strong twins.
The target degree `d` is used here only through `d ≤ 2 deg(x)`. -/
theorem twinStrong_card_lower (x : V) {s d u : ℝ} (hs : 0 ≤ s) (hu : 0 < u) (hu₁ : u ≤ 1)
    (hD : 0 < (G.degree x : ℝ)) (hd₂ : d ≤ 2 * (G.degree x : ℝ))
    (hmass : twinMass G T x ≤ s * G.degree x + u ^ 2 * s * d)
    (hsquare : (1 - 20 * u ^ 2) * s * (G.degree x : ℝ) ^ 2 ≤ twinSquare G T x) :
    (1 - 22 * u) * s ≤ ((twinStrong G T u x).card : ℝ) := by
  let D : ℝ := G.degree x
  have hmass' : twinMass G T x ≤ (1 + 2 * u ^ 2) * s * D := calc
    _ ≤ s * D + u ^ 2 * s * d := hmass
    _ ≤ s * D + u ^ 2 * s * (2 * D) := add_le_add_right
      (mul_le_mul_of_nonneg_left hd₂ (mul_nonneg (sq_nonneg u) hs)) _
    _ = _ := by ring
  have htotal : (1 - 20 * u ^ 2) * s * D ^ 2 ≤ (1 - u) * D * ((1 + 2 * u ^ 2) * s * D) +
      u * D ^ 2 * (twinStrong G T u x).card :=
    hsquare.trans ((twin_square_le_mass_add_strong G T x hu.le).trans (add_le_add_left
      (mul_le_mul_of_nonneg_left hmass' (mul_nonneg (sub_nonneg.mpr hu₁) hD.le)) _))
  apply le_of_mul_le_mul_left (a := u * D ^ 2) _ (mul_pos hu (sq_pos_of_pos hD))
  linarith only [htotal, mul_nonneg (mul_nonneg (pow_nonneg hu.le 3) hs) (sq_nonneg D)]

/-- Every member of `A` contributes at least `t` to the codegree mass of `B`. -/
private theorem card_mul_le_codeg_mass (x : V) {A B : Finset V} {t : ℝ} (hAB : A ⊆ B)
    (hA : ∀ y ∈ A, t ≤ (satCodeg G x y : ℝ)) : (A.card : ℝ) * t ≤ ∑ y ∈ B, (satCodeg G x y : ℝ) :=
  calc
    _ = ∑ _y ∈ A, t := by simp
    _ ≤ ∑ y ∈ A, (satCodeg G x y : ℝ) := Finset.sum_le_sum hA
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hAB fun _ _ _ => Nat.cast_nonneg _

/-- Most strong twins are not degree outliers, and all of these lie in the small ball. -/
theorem twin_ball_lower (x : V) {s d u : ℝ}
    (hs : 0 ≤ s) (hd : 0 < d) (hu : 0 < u) (hu_small : u ≤ 1 / 1000)
    (hdeg : |(G.degree x : ℝ) - d| ≤ u * d)
    (hmass : twinMass G T x ≤ s * G.degree x + u ^ 2 * s * d)
    (hsquare : (1 - 20 * u ^ 2) * s * (G.degree x : ℝ) ^ 2 ≤ twinSquare G T x)
    (hbad : twinBad G T d (u * d) x ≤ u * s * d) :
    (1 - 30 * u) * s ≤ ((ball G x (5 * u * d)).card : ℝ) := by
  let D : ℝ := G.degree x
  let S := twinStrong G T u x
  let O := satDegreeOutliers G d (u * d)
  change |D - d| ≤ u * d at hdeg
  have hud : u * d ≤ 1 / 2 * d := mul_le_mul_of_nonneg_right (by linarith only [hu_small]) hd.le
  have hd₂ : d ≤ 2 * D := by linarith only [(abs_le.mp hdeg).1, hud]
  have hD : 0 < D := by linarith only [hd, hd₂]
  have hS : (1 - 22 * u) * s ≤ S.card := twinStrong_card_lower G T x hs hu
    (by linarith only [hu_small]) hD hd₂ hmass hsquare
  -- Each strong outlier costs at least `d/3` in the bad-degree mass.
  have hcut : d / 3 ≤ (1 - u) * D := calc
    _ ≤ 2 / 3 * D := by linarith only [hd₂]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [hu_small]) hD.le
  have hcharge : ((S ∩ O).card : ℝ) * (d / 3) ≤ twinBad G T d (u * d) x := by
    apply card_mul_le_codeg_mass G x
    · intro y hy
      obtain ⟨hyS, hyO⟩ := Finset.mem_inter.mp hy
      exact Finset.mem_inter.mpr ⟨(mem_twinStrong.mp hyS).1, hyO⟩
    · intro y hy
      exact hcut.trans (mem_twinStrong.mp (Finset.mem_inter.mp hy).1).2
  have hfew : ((S ∩ O).card : ℝ) ≤ 3 * u * s := by
    apply le_of_mul_le_mul_right (a := d / 3) _ (by positivity)
    linarith only [hcharge.trans hbad]
  have hnear : S \ O ⊆ ball G x (5 * u * d) := by
    intro y hy
    obtain ⟨hyS, hyO⟩ := Finset.mem_sdiff.mp hy
    have hc : (1 - u) * D ≤ (satCodeg G x y : ℝ) := (mem_twinStrong.mp hyS).2
    have hdy : |(G.degree y : ℝ) - d| < u * d := by simpa [O, satDegreeOutliers] using hyO
    have hDhi : D ≤ 3 / 2 * d := by linarith only [(abs_le.mp hdeg).2, hud]
    apply mem_ball.mpr
    rw [ndist_eq_degree_add_degree_sub_two_mul_satCodeg]
    change D + _ - _ ≤ _
    linarith only [hc, (abs_le.mp hdeg).1, (abs_le.mp hdy.le).2,
      mul_le_mul_of_nonneg_left hDhi hu.le]
  have hparts : ((S \ O).card : ℝ) + (S ∩ O).card = S.card := by
    exact_mod_cast Finset.card_sdiff_add_card_inter S O
  have hball : ((S \ O).card : ℝ) ≤ (ball G x (5 * u * d)).card :=
    Nat.cast_le.mpr (Finset.card_le_card hnear)
  linarith only [hparts, hS, hfew, hball, mul_nonneg hu.le hs]

/-- Every vertex of the large ball is in `T x` and contributes at least `deg(x) - 30ud`.
No second moment, outlier budget or typicality of the other vertices is needed. -/
theorem twin_ball_upper (x : V) {s d u : ℝ}
    (hs : 0 ≤ s) (hd : 0 < d) (hu : 0 ≤ u) (hu_small : u ≤ 1 / 1000)
    (hdeg : |(G.degree x : ℝ) - d| ≤ u * d)
    (hmem : ∀ y, d / 2 ≤ (satCodeg G x y : ℝ) → y ∈ T x)
    (hmass : twinMass G T x ≤ s * G.degree x + u ^ 2 * s * d) :
    ((ball G x (6 * (5 * u * d))).card : ℝ) ≤ (1 + 100 * u) * s := by
  let D : ℝ := G.degree x
  let B := ball G x (6 * (5 * u * d))
  change |D - d| ≤ u * d at hdeg
  have hud := mul_le_mul_of_nonneg_right hu_small hd.le
  have hhalf : d / 2 ≤ D - 30 * u * d := by linarith only [(abs_le.mp hdeg).1, hud, hd.le]
  have hc (y : V) (hy : y ∈ B) : D - 30 * u * d ≤ (satCodeg G x y : ℝ) := by
    have hxy : ndist G x y ≤ 6 * (5 * u * d) := mem_ball.mp hy
    rw [ndist_eq_degree_add_degree_sub_two_mul_satCodeg] at hxy
    change D + _ - _ ≤ _ at hxy
    have hcy := codeg_le_degree G y x
    rw [satCodeg_comm G y x] at hcy
    linarith only [hxy, hcy]
  have hBT : B ⊆ T x := fun y hy => hmem y (hhalf.trans (hc y hy))
  apply le_of_mul_le_mul_right (a := D - 30 * u * d) _ ((half_pos hd).trans_le hhalf)
  calc
    _ ≤ twinMass G T x := card_mul_le_codeg_mass G x hBT hc
    _ ≤ s * D + u ^ 2 * s * d := hmass
    _ ≤ _ := by
      have hcoef : (30 + u) * d ≤ 100 * (D - 30 * u * d) := by linarith only [hhalf, hud, hd.le]
      linarith only [mul_le_mul_of_nonneg_left hcoef (mul_nonneg hu hs)]

/-- Row-wise small- and large-ball estimates, in the radius convention of `exists_packing`. -/
theorem twin_ball_bounds (x : V) {s d u : ℝ}
    (hs : 0 < s) (hd : 0 < d) (hu : 0 < u) (hu_small : u ≤ 1 / 1000)
    (hdeg : |(G.degree x : ℝ) - d| ≤ u * d)
    (hmem : ∀ y, d / 2 ≤ (satCodeg G x y : ℝ) → y ∈ T x)
    (hmass : twinMass G T x ≤ s * G.degree x + u ^ 2 * s * d)
    (hsquare : (1 - 20 * u ^ 2) * s * (G.degree x : ℝ) ^ 2 ≤ twinSquare G T x)
    (hbad : twinBad G T d (u * d) x ≤ u * s * d) :
    (1 - 30 * u) * s ≤ ((ball G x (5 * u * d)).card : ℝ) ∧
      ((ball G x (6 * (5 * u * d))).card : ℝ) ≤ (1 + 100 * u) * s :=
  ⟨twin_ball_lower G T x hs.le hd hu hu_small hdeg hmass hsquare hbad,
    twin_ball_upper G T x hs.le hd hu.le hu_small hdeg hmem hmass⟩

end Erdos713.Compress
