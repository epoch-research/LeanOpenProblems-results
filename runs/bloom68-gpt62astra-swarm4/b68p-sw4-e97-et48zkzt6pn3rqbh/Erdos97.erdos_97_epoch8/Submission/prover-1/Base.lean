import Submission.Core

/-! The macrotriangle with a common normal for its two gain circles. -/

noncomputable section
open scoped ComplexConjugate

namespace E97

private lemma normal_mul_unit {u : ℂ} (hu : ‖u‖ = 1) (w : ℂ) :
    normal u (w * u) = w.re := by
  have h : conj u * u = 1 := by
    rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hu]
    norm_num
  rw [normal, show conj u * (w * u) = w * (conj u * u) by ring, h, mul_one]

/-- If `beta s` points along `u`, the two opposite edge ratios have normal
components `r * s.re` and `-r`. -/
private lemma aligned_outer {u s : ℂ} {r : ℝ} (hu : ‖u‖ = 1) (hs : s ≠ 0)
    (hr : 0 < r) (ha : beta s = (r : ℂ) * u) (hsr : s.re < 0) :
    normal u (s - 1) < 0 ∧ normal u (s⁻¹ - 1) < 0 := by
  have hp : s - 1 = s * beta s := by simp [beta, mul_sub, hs]
  have hn : s⁻¹ - 1 = -beta s := by unfold beta; ring
  constructor
  · rw [hp, ha, ← mul_assoc, normal_mul_unit hu]
    simpa [Complex.mul_re] using mul_neg_of_neg_of_pos hsr hr
  · rw [hn, ha, ← neg_mul, normal_mul_unit hu, Complex.neg_re, Complex.ofReal_re]
    exact neg_lt_zero.mpr hr

private lemma macro_outer {g u : ℂ} (hg : g ≠ 0)
    (hG : normal u (g - 1) < 0 ∧ normal u (g⁻¹ - 1) < 0)
    (hH : normal u ((g⁻¹) ^ 2 - 1) < 0 ∧ normal u (((g⁻¹) ^ 2)⁻¹ - 1) < 0) :
    ∀ l k : Layer, k ≠ l → normal u (macroPt g k / macroPt g l - 1) < 0 := by
  intro l k hkl
  cases l <;> cases k <;> try exact (hkl rfl).elim
  · simpa [macroPt] using hG.1
  · simpa [macroPt, sq, div_eq_mul_inv, mul_assoc, hg] using hG.2
  · simpa [macroPt] using hG.2
  · simpa [macroPt] using hH.1
  · simpa [macroPt, sq, div_eq_mul_inv, ← mul_assoc, hg] using hG.1
  · simpa [macroPt] using hH.2

/-- With `g.re = -1 / 2` the two circle normals are positive multiples of one
another: `beta ((g⁻¹) ^ 2) = m * beta g`, where `m = normSq g`. -/
private lemma base_of_gain {d m : ℝ} (hd : 0 < d) (hm : 100 < m) (hmd : 2 / d < m)
    (g : ℂ) (hgre : g.re = -1 / 2) (hgm : Complex.normSq g = m) : Nonempty (Base d) := by
  have hm0 : 0 < m := by linarith
  have hg : g ≠ 0 := Complex.normSq_pos.mp (hgm ▸ hm0)
  have hgneg : g.re < 0 := by rw [hgre]; norm_num
  let h := (g⁻¹) ^ 2
  have hh : h ≠ 0 := pow_ne_zero _ (inv_ne_zero hg)
  have hhneg : h.re < 0 := by
    change ((g⁻¹) ^ 2).re < 0
    rw [inv_pow, Complex.inv_re]
    apply div_neg_of_neg_of_pos _ (Complex.normSq_pos.mpr (pow_ne_zero _ hg))
    have hs := Complex.normSq_apply g
    rw [hgm, hgre] at hs
    rw [sq, Complex.mul_re, hgre]
    linarith
  have hconj : g + 1 = -conj g := by
    apply Complex.ext <;> norm_num [hgre]
  have hfac : (m : ℂ) = -(g * (g + 1)) := by
    rw [← hgm, Complex.normSq_eq_conj_mul_self, hconj]
    ring
  have hbeta : beta h = (m : ℂ) * beta g := by
    simp only [h, beta, ← inv_pow, inv_inv, hfac]
    field_simp [hg]; ring

  -- The two normal lengths are r and D. Comparing their squares avoids square roots.
  let r := ‖beta g‖
  let D := m * r
  have hrsq : r ^ 2 = (m + 2) / m := by
    rw [show r ^ 2 = Complex.normSq (beta g) from Complex.sq_norm _, beta,
      Complex.normSq_sub, Complex.normSq_one, Complex.normSq_inv, one_mul,
      Complex.conj_re, Complex.inv_re, hgre, hgm]
    field_simp; ring
  have hr : 0 < r := by
    have hr2 : 0 < r ^ 2 := by rw [hrsq]; positivity
    exact (norm_nonneg _).lt_of_ne' (sq_pos_iff.mp hr2)
  have hD : 0 < D := mul_pos hm0 hr
  have hDsq : D ^ 2 = m * (m + 2) := by
    dsimp only [D]
    rw [mul_pow, hrsq]
    field_simp
  have hlow : m < D := lt_of_pow_lt_pow_left₀ 2 hD.le (by rw [hDsq]; nlinarith only [hm0])
  have hhigh : D < m + 1 := lt_of_pow_lt_pow_left₀ 2 (by positivity) (by rw [hDsq]; nlinarith)
  have hnorm : ‖beta h‖ = D := by rw [hbeta, norm_mul, Complex.norm_of_nonneg hm0.le]

  let u := beta g / (r : ℂ)
  have hu : ‖u‖ = 1 := by
    dsimp only [u]
    rw [norm_div, Complex.norm_of_nonneg hr.le]
    exact div_self hr.ne'
  have hAg : beta g = (r : ℂ) * u := by dsimp only [u]; field_simp [hr.ne']
  have hAh : beta h = (‖beta h‖ : ℂ) * u := by
    rw [hnorm, hbeta, hAg]
    simp only [D, Complex.ofReal_mul, mul_assoc]
  have huRe : u.re = (m + 1 / 2) / D := by
    dsimp only [u, D]
    rw [Complex.div_ofReal_re, beta, Complex.sub_re, Complex.one_re, Complex.inv_re, hgm, hgre]
    field_simp; ring
  have hkG : kap u g = 1 / (4 * D) := by
    change (u.re - r⁻¹) / 2 = _
    rw [huRe]; dsimp only [D]; field_simp; ring
  have hkH : kap u h = (m - 1 / 2) / (2 * D) := by
    rw [kap, huRe, hnorm]; field_simp; ring
  have hgap : u.re / 2 - kap u h = 1 / (2 * D) := by
    rw [huRe, hkH]; field_simp; ring
  have houter := macro_outer hg (aligned_outer hu hg hr hAg hgneg)
    (aligned_outer hu hh (hnorm ▸ hD) hAh hhneg)
  refine ⟨{ g := g, u := u, gnz := hg, gone := ?_, hne := ?_, unit := hu,
            alignG := hAg, alignH := hAh, kGpos := ?_, kHpos := ?_, kGle := ?_,
            kHle := ?_, gap := ?_, cosine := ?_, outer := houter }⟩
  · intro e; rw [e, Complex.one_re] at hgneg; linarith
  · change h ≠ 1
    intro e; rw [e, Complex.one_re] at hhneg; linarith
  · rw [hkG]; positivity
  · change 1 / 4 ≤ kap u h
    rw [hkH, le_div_iff₀ (by positivity)]
    linarith
  · rw [hkG, div_le_iff₀ (by positivity)]
    nlinarith only [(div_lt_iff₀ hd).mp (hmd.trans hlow)]
  · change kap u h ≤ 1
    rw [hkH, div_le_iff₀ (by positivity)]
    linarith
  · rw [hgap]; positivity
  · rw [huRe, le_div_iff₀ hD]; linarith

/-- Choose a macrotriangle with arbitrarily small positive first curvature. -/
theorem exists_base (d : ℝ) (hd : 0 < d) : Nonempty (Base d) := by
  obtain ⟨m, hm⟩ := exists_gt (max 100 (2 / d))
  have hm' : 100 < m := (le_max_left ..).trans_lt hm
  let R := Real.sqrt (m - 1 / 4)
  have hR : R ^ 2 = m - 1 / 4 := Real.sq_sqrt (by linarith)
  refine base_of_gain hd hm' ((le_max_right ..).trans_lt hm) ⟨-1 / 2, R⟩ rfl ?_
  rw [Complex.normSq_mk]
  nlinarith only [hR]

end E97
