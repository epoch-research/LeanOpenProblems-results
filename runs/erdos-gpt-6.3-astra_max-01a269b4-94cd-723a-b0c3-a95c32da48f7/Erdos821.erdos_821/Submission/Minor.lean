import Submission.Cutoff
import Submission.Spacing

/-!
# A bilinear estimate away from the short-shift cutoff

The filter is a sum of normalized geometric progressions with well-separated rational
centres. The one possible resonant progression gives the pointwise bound, and recovers
`1` near every small-denominator rational. For the other Dirichlet approximants we
sample a trigonometric polynomial in blocks and use the large sieve.
-/

noncomputable section
namespace E821
open Finset Real

private lemma int_gap {t d : ℝ} {k : ℤ} (hd : 0 < d) (hk : k ≠ 0)
    (he : t * d = (k : ℝ)) : 1 / d ≤ |t| := by
  rw [div_le_iff₀ hd, ← abs_of_pos hd, ← abs_mul, he]
  exact_mod_cast Int.one_le_abs hk

/-- Distinct reduced fractions in the filter are separated modulo one. -/
private lemma freq_sep {Q : ℕ} {u v : ℕ × ℕ} (hu : u ∈ freq Q) (hv : v ∈ freq Q)
    (huv : u ≠ v) (a : ℤ) : 1 / (Q : ℝ)^2 ≤ |ratf u - ratf v - a| := by
  simp only [freq, mem_filter, mem_product, mem_Icc, mem_range] at hu hv
  obtain ⟨⟨⟨hu₀,huQ⟩,_⟩,hu₁,huc⟩ := hu
  obtain ⟨⟨⟨hv₀,hvQ⟩,_⟩,hv₁,hvc⟩ := hv
  have hpu : 0 < (u.1 : ℝ) := by exact_mod_cast hu₀
  have hpv : 0 < (v.1 : ℝ) := by exact_mod_cast hv₀
  have hne : ratf u - ratf v - a ≠ 0 := by
    intro h
    have hu' : ratf u < 1 := (div_lt_one hpu).mpr (by exact_mod_cast hu₁)
    have hv' : ratf v < 1 := (div_lt_one hpv).mpr (by exact_mod_cast hv₁)
    have hau : 0 ≤ ratf u := by unfold ratf; positivity
    have hav : 0 ≤ ratf v := by unfold ratf; positivity
    have ha : |(a : ℝ)| < 1 := by rw [abs_lt]; constructor <;> linarith
    have ha' : a = 0 := Int.abs_lt_one_iff.mp (by exact_mod_cast ha)
    rw [ha', Int.cast_zero, sub_zero, sub_eq_zero] at h
    have he : (↑(u.2 : ℤ) : ℚ) / ↑(u.1 : ℤ) = ↑(v.2 : ℤ) / ↑(v.1 : ℤ) := by
      apply Rat.cast_injective (α := ℝ)
      push_cast
      exact h
    obtain ⟨h₂,h₁⟩ := Rat.div_int_inj (by exact_mod_cast hu₀) (by exact_mod_cast hv₀)
      (by simpa) (by simpa) he
    exact huv (Prod.ext (by exact_mod_cast h₁) (by exact_mod_cast h₂))
  let k : ℤ := (u.2 : ℤ) * v.1 - (v.2 : ℤ) * u.1 - a * u.1 * v.1
  have he : (ratf u - ratf v - a) * ((u.1 : ℝ) * v.1) = k := by
    unfold ratf k
    push_cast
    field_simp
  have hk : k ≠ 0 := by
    intro hk
    rw [hk, Int.cast_zero] at he
    exact (mul_ne_zero hne (by positivity)) he
  refine le_trans (one_div_le_one_div_of_le (by positivity) ?_) (int_gap (by positivity) hk he)
  rw [sq]
  gcongr

private def phaseAvg (R : ℕ) (z : ℝ) : ℂ :=
  (∑ w ∈ Icc 1 R, e ((w : ℝ) * z)) / R

private lemma filtFT_sum (Q R : ℕ) (z : ℝ) :
    filtFT Q R z = ∑ u ∈ freq Q, phaseAvg R (ratf u + z) := by
  simp only [filtFT, filt, phaseAvg, div_mul_eq_mul_div, sum_mul, ← sum_div, mul_add, e_add]
  rw [sum_comm]

private lemma phaseAvg_bound (R : ℕ) (z : ℝ) : ‖phaseAvg R z‖ ≤ 1 := by
  rw [phaseAvg, norm_div, Complex.norm_natCast]
  refine (div_le_div_of_nonneg_right (norm_sum_le _ _) (by positivity)).trans ?_
  simpa using div_self_le_one (R : ℝ)

private lemma phaseAvg_far (R : ℕ) {z δ : ℝ} (hδ : 0 < δ)
    (hz : ∀ a : ℤ, δ ≤ |z - a|) : ‖phaseAvg R z‖ ≤ (1 / δ) / R := by
  rw [phaseAvg, norm_div, Complex.norm_natCast, ← Ico_add_one_right_eq_Icc,
    sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  simp only [Nat.cast_add, Nat.cast_one, add_mul, one_mul, e_add, ← mul_sum,
    norm_mul, norm_e]
  exact div_le_div_of_nonneg_right (geom_bound z δ hδ hz R) (by positivity)

private lemma phaseAvg_near {R : ℕ} (hR : 0 < R) (z : ℝ) (a : ℤ) :
    ‖1 - phaseAvg R z‖ ≤ 8 * R * |z - a| := by
  have hp : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  have he : 1 - phaseAvg R z = (∑ w ∈ Icc 1 R, (1 - e ((w : ℝ) * z))) / R := by
    rw [sum_sub_distrib, sub_div, phaseAvg]
    simp [hp]
  rw [he, norm_div, Complex.norm_natCast, div_le_iff₀ (by positivity : 0 < (R : ℝ))]
  calc
    _ ≤ ∑ _w ∈ Icc 1 R, 8 * R * |z - a| := by
      refine norm_sum_le_of_le _ fun w hw => ?_
      have hwa : e ((w : ℝ) * z) = e ((w : ℝ) * (z - a)) := by
        rw [mul_sub, e_sub, e_nat_mul (a : ℝ)]
        simp
      rw [hwa, norm_sub_rev, e, fourierChar_apply, mul_comm _ Complex.I]
      refine le_trans Real.norm_exp_I_mul_ofReal_sub_one_le ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π),
        abs_mul, Nat.abs_cast, ← mul_assoc]
      gcongr
      · linarith [pi_lt_four]
      · exact (mem_Icc.mp hw).2
    _ = _ := by simp [mul_comm]

/-- The combined contribution of any collection of nonresonant frequencies. -/
private lemma filt_tail {Q : ℕ} (hQ : 0 < Q) (R : ℕ) (z : ℝ)
    {s : Finset (ℕ × ℕ)} (hs : s ⊆ freq Q)
    (hfar : ∀ u ∈ s, ∀ a : ℤ, 1 / (2 * (Q : ℝ)^2) ≤ |ratf u + z - a|) :
    ‖∑ u ∈ s, phaseAvg R (ratf u + z)‖ ≤ 2 * (Q : ℝ)^4 / R := by
  calc
    _ ≤ ∑ _u ∈ s, (1 / (1 / (2 * (Q : ℝ)^2))) / R :=
      norm_sum_le_of_le _ fun u hu => phaseAvg_far R (by positivity) (hfar u hu)
    _ ≤ (Q : ℝ)^2 * (1 / (1 / (2 * (Q : ℝ)^2)) / R) := by
      rw [sum_const, nsmul_eq_mul]
      gcongr
      exact_mod_cast (card_le_card hs).trans (freq_card Q)
    _ = _ := by rw [one_div_one_div]; ring

/-- If one progression is resonant, all the others are in the tail. -/
private lemma filt_resonant {Q : ℕ} (hQ : 0 < Q) (R : ℕ) (z : ℝ)
    {u : ℕ × ℕ} (hu : u ∈ freq Q) {a : ℤ}
    (h : |ratf u + z - a| ≤ 1 / (2 * (Q : ℝ)^2)) :
    ‖filtFT Q R z - phaseAvg R (ratf u + z)‖ ≤ 2 * (Q : ℝ)^4 / R := by
  rw [filtFT_sum, ← sum_erase_eq_sub hu]
  refine filt_tail hQ R z (erase_subset _ _) ?_
  intro v hv b
  obtain ⟨hne,hv⟩ := mem_erase.mp hv
  have he := freq_sep hv hu hne (b - a)
  rw [Int.cast_sub, show ratf v - ratf u - ((b : ℝ) - a) =
    (ratf v + z - b) - (ratf u + z - a) by ring] at he
  have htwo : 1 / (Q : ℝ)^2 = 2 * (1 / (2 * (Q : ℝ)^2)) := by ring
  linarith only [htwo, h, he.trans (abs_sub _ _)]

/-- Pointwise bound for the cutoff multiplier once its length dominates `2 Q⁴`. -/
theorem filtFT_bound (Q R : ℕ) (hQR : 2 * Q^4 ≤ R) (z : ℝ) : ‖filtFT Q R z‖ ≤ 2 := by
  by_cases hQ : Q = 0
  · simp [filtFT_sum, hQ, freq]
  have hQ' : 0 < Q := Nat.pos_of_ne_zero hQ
  have hR : 0 < R := lt_of_lt_of_le (by positivity) hQR
  have htail : 2 * (Q : ℝ)^4 / R ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hQR)
  by_cases h : ∃ u ∈ freq Q, ∃ a : ℤ, |ratf u + z - a| ≤ 1 / (2 * (Q : ℝ)^2)
  · obtain ⟨u,hu,a,ha⟩ := h
    refine (norm_le_norm_sub_add _ (phaseAvg R (ratf u + z))).trans ?_
    exact (add_le_add ((filt_resonant hQ' R z hu ha).trans htail) (phaseAvg_bound _ _)).trans
      (by norm_num)
  · push Not at h
    rw [filtFT_sum]
    exact (filt_tail hQ' R z (Subset.refl _) (fun u hu a => (h u hu a).le)).trans
      (htail.trans (by norm_num))

private lemma freq_rep {Q : ℕ} (r : ℚ) (hr : r.den ≤ Q) :
    ∃ u ∈ freq Q, ∃ a : ℤ, ratf u + (r : ℝ) = a := by
  let q := Int.fract (-r)
  have hq : q.den ≤ Q := by simpa [q] using hr
  have hq₀ : 0 ≤ q.num := Rat.num_nonneg.mpr (Int.fract_nonneg _)
  have hn : (q.num.natAbs : ℤ) = q.num := by rw [Int.natCast_natAbs, abs_of_nonneg hq₀]
  have he : ratf (q.den, q.num.natAbs) = (q : ℝ) := by
    rw [ratf, Rat.cast_def]
    dsimp
    congr 1
    rw [← Int.cast_natCast, hn]
  have hd : q.num.natAbs < q.den := by
    have hq₁ : (q : ℝ) < 1 := by exact_mod_cast (show q < 1 from Int.fract_lt_one _)
    rw [← he, ratf, div_lt_one (by exact_mod_cast q.den_pos)] at hq₁
    exact_mod_cast hq₁
  refine ⟨(q.den,q.num.natAbs), ?_, -⌊-r⌋, ?_⟩
  · simp only [freq, mem_filter, mem_product, mem_Icc, mem_range]
    exact ⟨⟨⟨q.den_pos, hq⟩, hd.trans_le hq⟩, hd, q.reduced⟩
  · rw [he, show q = -r - (⌊-r⌋ : ℚ) from rfl]
    push_cast
    ring

private lemma freq_div {Q h : ℕ} (q : ℚ) (x : ℕ) (hh : 0 < h) (hq : q.den * h ≤ Q) :
    ∃ u ∈ freq Q, ∃ a : ℤ, ratf u + (q : ℝ) / h * x = a := by
  have h₁ : (q / h : ℚ).den ∣ q.den * h := by
    simpa only [div_eq_mul_inv, Rat.inv_natCast_den_of_pos hh] using Rat.mul_den_dvd q (h : ℚ)⁻¹
  have h₂ : (q / h * x : ℚ).den ∣ (q / h : ℚ).den := by
    simpa only [Rat.den_natCast, mul_one] using Rat.mul_den_dvd (q / h) x
  have hd : (q / h * x : ℚ).den ≤ Q :=
    (Nat.le_of_dvd (Nat.mul_pos q.den_pos hh) (h₂.trans h₁)).trans hq
  simpa only [Rat.cast_mul, Rat.cast_div, Rat.cast_natCast] using freq_rep _ hd

private lemma filter_length {B P R : ℕ} (hB : 1000 ≤ B) (hP : B^200 ≤ P)
    (hPR : P ≤ 2 * R * B^60) : 2 * (B^20)^4 * (2 * B) ≤ R := by
  have hB₀ : 0 < B := by omega
  have hP₀ : 0 < P := lt_of_lt_of_le (by positivity) hP
  have hR₀ : 0 < R := Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_right (hP₀.trans_le hPR))
  have hb : 2 ≤ (B : ℝ) := by exact_mod_cast (show 2 ≤ B by omega)
  have hp : (B : ℝ)^200 ≤ P := by exact_mod_cast hP
  have hr : (P : ℝ) ≤ 2 * R * B^60 := by exact_mod_cast hPR
  have h : 2 * ((B : ℝ)^20)^4 * (2 * B) ≤ R := by grow [hb, hp, hr]
  exact_mod_cast h

/-- Pointwise control for the scales used in the bilinear estimate. -/
theorem filtFT_dyadic_bound {B P R : ℕ} (hB : 1000 ≤ B) (hP : B^200 ≤ P)
    (hPR : P ≤ 2 * R * B^60) (z : ℝ) : ‖filtFT (B^20) R z‖ ≤ 2 := by
  apply filtFT_bound
  exact (Nat.le_mul_of_pos_right _ (by omega : 0 < 2 * B)).trans (filter_length hB hP hPR)

/-- On a major arc the rational part of `ζ x` is a filter frequency up to
sign and translation by an integer. The width makes its progression nearly constant. -/
private lemma major_multiplier {B P X R h : ℕ} (hB : 1000 ≤ B) (hh : 0 < h) (hhB : h ≤ B)
    (hP : B^200 ≤ P) (hX : 0 < X) (hPR : P ≤ 2 * R * B^60) (hRP : R * B^60 ≤ P)
    {ζ : ℝ} (q : ℚ) (hq : q.den ≤ B^6)
    (herr : |(h : ℝ) * ζ - q| ≤ 1 / ((P * (X : ℝ) / B^6) * q.den))
    (x : ℕ) (hx : x ∈ Ico X (2 * X)) : ‖1 - filtFT (B^20) R (ζ * x)‖ ≤ 1 / B := by
  have hB₀ : 0 < B := by omega
  have hP₀ : 0 < P := lt_of_lt_of_le (by positivity) hP
  have hR₀ : 0 < R := Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_right (hP₀.trans_le hPR))
  have hq₀ := q.den_pos
  have hb : 2 ≤ (B : ℝ) := by exact_mod_cast (show 2 ≤ B by omega)
  have hb' : 8 ≤ (B : ℝ) := by exact_mod_cast (show 8 ≤ B by omega)
  have hp : (B : ℝ)^200 ≤ P := by exact_mod_cast hP
  have hr : (R : ℝ) * B^60 ≤ P := by exact_mod_cast hRP
  have hden : q.den * h ≤ B^20 := by
    refine (Nat.mul_le_mul hq hhB).trans ?_
    rw [← pow_succ]
    exact Nat.pow_le_pow_right hB₀ (by decide)
  obtain ⟨u,hu,a,ha⟩ := freq_div q x hh hden
  have hdist : |ratf u + ζ * x - a| ≤ 2 * (B : ℝ)^6 / P := by
    have he : ratf u + ζ * x - a = ((h : ℝ) * ζ - q) * x / h := by
      rw [← ha]
      field_simp
      ring
    have hx' : (x : ℝ) ≤ 2 * X := by exact_mod_cast (mem_Ico.mp hx).2.le
    have hh' : (1 : ℝ) ≤ h := by exact_mod_cast hh
    have hq' : (1 : ℝ) ≤ q.den := by exact_mod_cast hq₀
    rw [he, abs_div, abs_mul, Nat.abs_cast, Nat.abs_cast]
    refine (div_le_div_of_nonneg_right (mul_le_mul herr hx' (by positivity) (by positivity))
      (by positivity : (0 : ℝ) ≤ h)).trans ?_
    grow [hh', hq']
  have hclose : |ratf u + ζ * x - a| ≤ 1 / (2 * (↑(B^20 : ℕ) : ℝ)^2) := by
    refine hdist.trans ?_
    push_cast
    grow [hb, hp]
  have hmain : 8 * R * |ratf u + ζ * x - a| ≤ 1 / (2 * (B : ℝ)) := by
    refine (mul_le_mul_of_nonneg_left hdist (by positivity : (0 : ℝ) ≤ 8 * R)).trans ?_
    grow [hb, hb', hr]
  have htail : 2 * (↑(B^20 : ℕ) : ℝ)^4 / R ≤ 1 / (2 * B) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    exact_mod_cast filter_length hB hP hPR
  calc
    _ ≤ ‖1 - phaseAvg R (ratf u + ζ * x)‖ +
        ‖phaseAvg R (ratf u + ζ * x) - filtFT (B^20) R (ζ * x)‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ 1 / (2 * (B : ℝ)) + 1 / (2 * B) := by
      rw [norm_sub_rev (phaseAvg _ _)]
      exact add_le_add ((phaseAvg_near hR₀ _ a).trans hmain)
        ((filt_resonant (by positivity) R _ hu hclose).trans htail)
    _ = _ := by ring

/-- A nonzero difference shorter than the reduced denominator cannot be
a period of the rational rotation. -/
private lemma rat_rotation_gap (q : ℚ) {i j : ℕ} (hne : i ≠ j)
    (hd : 2 * |(i : ℝ) - j| < q.den) (a : ℤ) :
    1 / (q.den : ℝ) ≤ |(q : ℝ) * ((i : ℝ) - j) - a| := by
  let m : ℤ := (i : ℤ) - j
  have hk : q.num * m - a * q.den ≠ 0 := by
    intro h
    have hdvd : (q.den : ℤ) ∣ q.num * m := by
      rw [sub_eq_zero.mp h]
      exact dvd_mul_left _ _
    have hm := q.isCoprime_num_den.symm.dvd_of_dvd_mul_left hdvd
    have hlt : m.natAbs < (q.den : ℤ).natAbs := by
      rw [Int.natAbs_natCast, ← Int.ofNat_lt, Int.natCast_natAbs]
      have hd' : |(i : ℝ) - j| < q.den := by linarith [abs_nonneg ((i : ℝ) - j)]
      unfold m
      exact_mod_cast hd'
    have he := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hm hlt
    unfold m at he
    omega
  have hs := q.den_pos
  refine int_gap (by positivity) hk ?_
  rw [Rat.cast_def]
  unfold m
  push_cast
  field_simp

private lemma rotation_gap (α : ℝ) (q : ℚ)
    (herr : |α - q| ≤ 1 / ((q.den : ℝ) * q.den)) {i j : ℕ} (hne : i ≠ j)
    (hd : 2 * |(i : ℝ) - j| < q.den) (a : ℤ) :
    1 / (2 * (q.den : ℝ)) ≤ |α * i - α * j - a| := by
  have hs := q.den_pos
  have hdist : |((q : ℝ) * ((i : ℝ) - j) - a) - (α * i - α * j - a)| ≤
      1 / (2 * (q.den : ℝ)) := by
    rw [show (q : ℝ) * ((i : ℝ) - j) - a - (α * i - α * j - a) =
      ((q : ℝ) - α) * (i - (j : ℝ)) by ring, abs_mul, abs_sub_comm (q : ℝ)]
    have hd' : |(i : ℝ) - j| ≤ (q.den : ℝ) / 2 := by linarith
    refine (mul_le_mul herr hd' (by positivity) (by positivity)).trans ?_
    field_simp
    exact le_rfl
  have htwo : 1 / (q.den : ℝ) = 2 * (1 / (2 * (q.den : ℝ))) := by ring
  linarith only [rat_rotation_gap q hne hd a, (abs_sub_abs_le_abs_sub _ _).trans hdist, htwo]

private def dyPoly (P : ℕ) (f : ℕ → ℂ) (t : ℝ) : ℂ :=
  ∑ p ∈ Ico P (2 * P), f p * e ((p : ℝ) * t)

/-- Shift the polynomial's support to start at zero before applying the large sieve. -/
private lemma dyadic_spacing (P : ℕ) (f : ℕ → ℂ) (s : Finset ℕ) (α δ : ℝ)
    (hδ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ a : ℤ, δ ≤ |α * i - α * j - a|) :
    ∑ x ∈ s, ‖dyPoly P f (α * x)‖^2 ≤
      ((P : ℝ) + 100 * (1 + log δ⁻¹) / δ) * ∑ p ∈ Ico P (2 * P), ‖f p‖^2 := by
  have hP : 2 * P - P = P := by omega
  have hid (t : ℝ) : dyPoly P f t = e (P * t) *
      ∑ n ∈ range P, f (P + n) * e ((n : ℝ) * t) := by
    rw [dyPoly, sum_Ico_eq_sum_range, hP, mul_sum]
    refine sum_congr rfl fun n _ => ?_
    rw [Nat.cast_add, add_mul, e_add]
    ring
  simp only [hid, norm_mul, norm_e, one_mul, sum_Ico_eq_sum_range, hP]
  exact spacing s (fun x => α * x) δ hδ hδ₁ hsep P (fun n => f (P + n))

/-- Group by `⌊2x / s⌋` so the separation lemma applies inside every block. -/
private lemma minor_sampling (P X : ℕ) (f : ℕ → ℂ) (α : ℝ) (q : ℚ)
    (herr : |α - q| ≤ 1 / ((q.den : ℝ) * q.den)) :
    ∑ x ∈ Ico X (2 * X), ‖dyPoly P f (α * x)‖^2 ≤
      (4 * (X : ℝ) / q.den + 1) * (P + 100 * (1 + log (2 * q.den)) * (2 * q.den)) *
        ∑ p ∈ Ico P (2 * P), ‖f p‖^2 := by
  have hs := q.den_pos
  have hs' : 0 < (q.den : ℝ) := by positivity
  let δ := 1 / (2 * (q.den : ℝ))
  have hδ : 0 < δ := by unfold δ; positivity
  have hδ₁ : δ ≤ 1 := (div_le_one (by positivity)).mpr
    (by linarith [show (1 : ℝ) ≤ q.den by exact_mod_cast hs])
  let k (i : ℕ) := ⌊2 * (i : ℝ) / q.den⌋₊
  have hmem : ∀ i ∈ Ico X (2 * X), k i ∈ range (⌊4 * (X : ℝ) / q.den⌋₊ + 1) := by
    intro i hi
    apply mem_range.mpr
    apply Nat.lt_succ_of_le
    apply Nat.floor_mono
    apply div_le_div_of_nonneg_right _ hs'.le
    linarith [show (i : ℝ) < 2 * X by exact_mod_cast (mem_Ico.mp hi).2]
  have hb (i : ℕ) : (k i : ℝ) * q.den ≤ 2 * i ∧ 2 * (i : ℝ) < (k i + 1 : ℝ) * q.den :=
    ⟨(le_div_iff₀ hs').mp (Nat.floor_le (by positivity)),
      (div_lt_iff₀ hs').mp (Nat.lt_floor_add_one _)⟩
  let block (m : ℕ) := (Ico X (2 * X)).filter fun i => k i = m
  have hsep (m : ℕ) : ∀ i ∈ block m, ∀ j ∈ block m, i ≠ j → ∀ a : ℤ,
      δ ≤ |α * i - α * j - a| := by
    intro i hi j hj hij a
    apply rotation_gap α q herr hij _ a
    have hi' := hb i
    have hj' := hb j
    rw [(mem_filter.mp hi).2] at hi'
    rw [(mem_filter.mp hj).2] at hj'
    rw [← abs_of_pos (by norm_num : (0 : ℝ) < 2), ← abs_mul, mul_sub, abs_sub_lt_iff]
    constructor <;> linarith
  rw [← sum_fiberwise_of_maps_to hmem]
  refine (sum_le_sum fun m _ => dyadic_spacing P f (block m) α δ hδ hδ₁ (hsep m)).trans ?_
  rw [sum_const, nsmul_eq_mul, card_range, Nat.cast_add, Nat.cast_one, ← mul_assoc]
  have hlog := log_nonneg ((one_le_inv₀ hδ).mpr hδ₁)
  rw [show δ⁻¹ = 2 * (q.den : ℝ) by simp [δ]] at hlog ⊢
  rw [div_eq_mul_inv _ δ, show δ⁻¹ = 2 * (q.den : ℝ) by simp [δ]]
  gcongr
  exact Nat.floor_le (by positivity)

/-- The block count and the cost per block together save enough to absorb the
square of the trivial multiplier bound `3`. -/
private lemma sample_constant {B P X s : ℝ} (hB : 1000 ≤ B) (hP : B^200 ≤ P)
    (hX : B^200 ≤ X) (hlP : log P ≤ B) (hlX : log X ≤ B)
    (hs₁ : B^6 ≤ s) (hs₂ : s ≤ P * X / B^6) :
    (4 * X / s + 1) * (P + 100 * (1 + log (2 * s)) * (2 * s)) * 3^2 ≤ P * X / B := by
  have hb : 0 < B := by linarith
  have hb₂ : 2 ≤ B := by linarith
  have hb₄ : 4 ≤ B := by linarith
  have hp : 0 < P := lt_of_lt_of_le (by positivity) hP
  have hx : 0 < X := lt_of_lt_of_le (by positivity) hX
  have hs : 0 < s := lt_of_lt_of_le (by positivity) hs₁
  have hlow : 1 ≤ 2 * s := by grow [hb₂, hs₁]
  have hlog₀ := log_nonneg hlow
  have hlog : log (2 * s) ≤ 3 * B := by
    have hs' : s ≤ P * X := by grow [hb₂, hs₂]
    have h := log_le_log hs hs'
    rw [log_mul hp.ne' hx.ne'] at h
    rw [log_mul (by norm_num) hs.ne']
    linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hc : 100 * (1 + log (2 * s)) * (2 * s) ≤ B^2 * s := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by nlinarith) hs.le
  calc
    _ ≤ (B * X / s + 1) * (P + B^2 * s) * B := by
      gcongr
      linarith
    _ ≤ _ := by
      have h₁ : (B * X / s) * P * B ≤ P * X / B^2 := by grow [hb₂, hs₁]
      have h₂ : (B * X / s) * (B^2 * s) * B ≤ P * X / B^2 := by grow [hb₂, hP]
      have h₃ : P * B ≤ P * X / B^2 := by grow [hb₂, hX]
      have h₄ : B^2 * s * B ≤ P * X / B^2 := by grow [hb₂, hs₂]
      have ht : 4 * (P * X / B^2) ≤ P * X / B := by grow [hb₂, hb₄]
      linarith only [h₁, h₂, h₃, h₄, ht]

private lemma trivial_sampling (P X : ℕ) (f : ℕ → ℂ) (α : ℝ) :
    ∑ x ∈ Ico X (2 * X), ‖dyPoly P f (α * x)‖^2 ≤
      (P : ℝ) * X * ∑ p ∈ Ico P (2 * P), ‖f p‖^2 := by
  have h (x : ℕ) : ‖dyPoly P f (α * x)‖^2 ≤
      (P : ℝ) * ∑ p ∈ Ico P (2 * P), ‖f p‖^2 := by
    simpa only [dyPoly, norm_mul, norm_e, mul_one, Nat.card_Ico, show 2 * P - P = P by omega]
      using cs_card (Ico P (2 * P)) (fun p => f p * e (p * (α * x)))
  refine (sum_le_sum fun x _ => h x).trans ?_
  rw [sum_const, nsmul_eq_mul, Nat.card_Ico, show 2 * X - X = X by omega, ← mul_assoc,
    mul_comm (X : ℝ)]

/-- Cauchy in the `x` variable separates sampling the exponential polynomial from
bounding the multiplier. -/
private lemma kernel_cs {B P X : ℕ} {α : ℝ} (f g W : ℕ → ℂ) {A C : ℝ}
    (hS : ∑ x ∈ Ico X (2 * X), ‖dyPoly P f (α * x)‖^2 ≤
      A * ∑ p ∈ Ico P (2 * P), ‖f p‖^2)
    (hW : ∀ x ∈ Ico X (2 * X), ‖W x‖ ≤ C) (hAC : A * C^2 ≤ (P : ℝ) * X / B) :
    ‖∑ p ∈ Ico P (2 * P), ∑ x ∈ Ico X (2 * X),
      f p * g x * e (α * p * x) * W x‖^2 ≤
      (P : ℝ) * X / B * (∑ p ∈ Ico P (2 * P), ‖f p‖^2) *
        (∑ x ∈ Ico X (2 * X), ‖g x‖^2) := by
  have he : (∑ p ∈ Ico P (2 * P), ∑ x ∈ Ico X (2 * X),
      f p * g x * e (α * p * x) * W x) =
      ∑ x ∈ Ico X (2 * X), dyPoly P f (α * x) * (g x * W x) := by
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [dyPoly, sum_mul]
    refine sum_congr rfl fun p _ => ?_
    rw [show α * p * x = (p : ℝ) * (α * x) by ring]
    ring
  have hg : (∑ x ∈ Ico X (2 * X), ‖g x * W x‖^2) ≤
      C^2 * (∑ x ∈ Ico X (2 * X), ‖g x‖^2) := by
    rw [mul_sum]
    refine sum_le_sum fun x hx => ?_
    rw [norm_mul, mul_pow, mul_comm]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hW x hx) _) (sq_nonneg _)
  rw [he]
  refine (ccs (Ico X (2 * X)) (fun x => dyPoly P f (α * x)) (fun x => g x * W x)).trans ?_
  refine (mul_le_mul hS hg (by positivity) (le_trans (by positivity) hS)).trans ?_
  calc
    _ = A * C^2 * (∑ p ∈ Ico P (2 * P), ‖f p‖^2) * (∑ x ∈ Ico X (2 * X), ‖g x‖^2) := by ring
    _ ≤ _ := by gcongr

private lemma dirichlet_real (α T : ℝ) (hT : 1 ≤ T) :
    ∃ q : ℚ, (q.den : ℝ) ≤ T ∧ |α - q| ≤ 1 / (T * q.den) := by
  have ht : 0 < T := by linarith
  obtain ⟨q, he, hd⟩ := Real.exists_rat_abs_sub_le_and_den_le α (Nat.floor_pos.mpr hT)
  refine ⟨q, (Nat.cast_le.mpr hd).trans (Nat.floor_le ht.le), he.trans ?_⟩
  have hs := q.den_pos
  exact one_div_le_one_div_of_le (by positivity)
    (mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one T).le (by positivity))

/-- Finite dyadic bilinear kernel estimate. Dirichlet approximation at scale
`P X / B⁶` gives either a major arc (the multiplier is small) or a minor arc
(the sampled polynomial has small energy). -/
theorem minor_bilinear (B P X R h : ℕ) (hB : 1000 ≤ B) (hh : 0 < h) (hhB : h ≤ B)
    (hP : B^200 ≤ P) (hX : B^200 ≤ X) (hlP : log (P : ℝ) ≤ B) (hlX : log (X : ℝ) ≤ B)
    (hPR : P ≤ 2 * R * B^60) (hRP : R * B^60 ≤ P) (ζ : ℝ) (f g : ℕ → ℂ) :
    ‖∑ p ∈ Ico P (2 * P), ∑ x ∈ Ico X (2 * X),
      f p * g x * e ((h : ℝ) * ζ * p * x) * (1 - filtFT (B^20) R (ζ * x))‖^2 ≤
      (P : ℝ) * X / B * (∑ p ∈ Ico P (2 * P), ‖f p‖^2) *
        (∑ x ∈ Ico X (2 * X), ‖g x‖^2) := by
  have hb₀ : 0 < B := by omega
  have hp₀ : 0 < P := lt_of_lt_of_le (by positivity) hP
  have hx₀ : 0 < X := lt_of_lt_of_le (by positivity) hX
  have hb : 2 ≤ (B : ℝ) := by exact_mod_cast (show 2 ≤ B by omega)
  have hp : (B : ℝ)^200 ≤ P := by exact_mod_cast hP
  have hx : (B : ℝ)^200 ≤ X := by exact_mod_cast hX
  have ht : 1 ≤ (P : ℝ) * X / B^6 := by grow [hb, hp, hx]
  obtain ⟨q,hd,herr⟩ := dirichlet_real ((h : ℝ) * ζ) _ ht
  let W (x : ℕ) := 1 - filtFT (B^20) R (ζ * x)
  by_cases hq : q.den ≤ B^6
  · refine kernel_cs f g W (trivial_sampling P X f (h * ζ))
      (major_multiplier hB hh hhB hP hx₀ hPR hRP q hq herr) ?_
    grow [hb]
  · have hW : ∀ x ∈ Ico X (2 * X), ‖W x‖ ≤ 3 := by
      intro x _
      refine (norm_sub_le _ _).trans ?_
      rw [norm_one]
      linarith [filtFT_dyadic_bound hB hP hPR (ζ * x)]
    have hs := q.den_pos
    have he : |(h : ℝ) * ζ - q| ≤ 1 / ((q.den : ℝ) * q.den) :=
      herr.trans (one_div_le_one_div_of_le (by positivity)
        (mul_le_mul_of_nonneg_right hd (by positivity)))
    exact kernel_cs f g W (minor_sampling P X f (h * ζ) q he) hW
      (sample_constant (by exact_mod_cast hB) hp hx hlP hlX (by exact_mod_cast le_of_not_ge hq) hd)

end E821
