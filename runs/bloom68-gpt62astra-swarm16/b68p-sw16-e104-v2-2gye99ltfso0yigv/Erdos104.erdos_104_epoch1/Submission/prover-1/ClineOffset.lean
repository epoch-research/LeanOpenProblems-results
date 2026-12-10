import Submission.ClineTypes
set_option autoImplicit false
namespace Erdos104.ClineFold
noncomputable section
open scoped ComplexConjugate
variable {K : Type*} [Field K] [Algebra ℂ K]
local notation "ι" => algebraMap ℂ K
private theorem exists_const {x : K} (hx : IsAlgebraic ℂ x) : ∃ k : ℂ, x = ι k := by
  have h := mem_algebraicClosure_iff.mpr hx
  rw [IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure ℂ K)] at h
  obtain ⟨k, hk⟩ := IntermediateField.mem_bot.mp h
  exact ⟨k, hk.symm⟩
private theorem quad_vanish {x : K} (hx : Transcendental ℂ x) {a b c : ℂ}
    (h : ι a*x^2 + ι b*x + ι c = 0) : a = 0 ∧ b = 0 ∧ c = 0 := by
  let p := Polynomial.C a * Polynomial.X^2 + Polynomial.C b * Polynomial.X + Polynomial.C c
  have hp : p = 0 := (transcendental_iff.mp hx) p (by simpa [p] using h)
  have he (i : ℕ) := congrArg (fun f : Polynomial ℂ => f.coeff i) hp
  refine ⟨?_, ?_, ?_⟩
  · simpa [p, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X, Polynomial.coeff_C] using he 2
  · simpa [p, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X, Polynomial.coeff_C] using he 1
  · simpa [p, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X, Polynomial.coeff_C] using he 0
private theorem linear_vanish {x : K} (hx : Transcendental ℂ x) {b c : ℂ}
    (h : ι b*x + ι c = 0) : b = 0 ∧ c = 0 :=
  (quad_vanish hx (a := 0) (by simpa using h)).2
private theorem affine_trans {t : K} (ht : Transcendental ℂ t) {a : ℂ} (ha : a ≠ 0) (b : ℂ) :
    Transcendental ℂ (ι a*t + ι b) := by
  intro h
  obtain ⟨k, hk⟩ := exists_const h
  exact ha (linear_vanish ht (b := a) (c := b-k) (by rw [map_sub]; linear_combination hk)).1
private theorem normal_ne_zero {n : ℂ} {d : ℝ} (hg : Good (.line n d)) : n ≠ 0 := by
  have hn := hg.1
  intro h
  simp [h] at hn
private theorem slope_ne_zero {n : ℂ} {d : ℝ} (hg : Good (.line n d)) : lineM n ≠ 0 := by
  simp [lineM, normal_ne_zero hg]
private theorem outer_ne_zero {R : ℝ} (hR : 0 < R) : (R : ℂ) + 1 ≠ 0 := by
  exact_mod_cast (show R+1 ≠ 0 by linarith)
theorem offZ_transcendental {C : Cline} (hC : Good C) {t : K} (ht : Transcendental ℂ t) :
    Transcendental ℂ (offZ C t) := by
  cases C with
  | line => exact ht
  | circle o R => simpa only [offZ, add_comm] using affine_trans ht (outer_ne_zero hC) o
theorem offW_transcendental {C : Cline} (hC : Good C) (sg : ℝ) {t : K} (ht : Transcendental ℂ t) :
    Transcendental ℂ (offW C sg t) := by
  cases C with
  | line n d => exact affine_trans ht (slope_ne_zero hC) _
  | circle o R =>
    have ht' : Transcendental ℂ t⁻¹ := fun h => ht (IsAlgebraic.inv_iff.mp h)
    simpa only [offW, div_eq_mul_inv, add_comm] using affine_trans ht' (outer_ne_zero hC) (conj o)
theorem offset_coeff_ne_zero {C D : Cline} (hC : Good C) (hD : Good D) (sg : ℝ) {t : K}
    (ht : Transcendental ℂ t) :
    (coeff D (offZ C t) (offW C sg t)).1 ≠ 0 ∧ (coeff D (offZ C t) (offW C sg t)).2.2 ≠ 0 := by
  cases D with
  | line n d => exact ⟨(map_ne_zero ι).mpr (slope_ne_zero hD), neg_ne_zero.mpr one_ne_zero⟩
  | circle o S =>
    have ne {x : K} (hx : Transcendental ℂ x) (a : ℂ) : x - ι a ≠ 0 := fun h =>
      hx ((sub_eq_zero.mp h) ▸ isAlgebraic_algebraMap a)
    exact ⟨ne (offW_transcendental hC sg ht) _, ne (offZ_transcendental hC ht) _⟩
private theorem circle_offset_eq (o : ℂ) (R sg : ℝ) {t : K} (ht : Transcendental ℂ t) :
    (offZ (.circle o R) t - ι o) * (offW (.circle o R) sg t - ι (conj o)) = ι (((R : ℂ)+1)^2) := by
  have ht0 : t ≠ 0 := fun h => ht (h ▸ isAlgebraic_zero)
  simp only [offZ, offW, add_sub_cancel_left, map_pow]
  field_simp
private theorem line_not_circle {q r : K} (hq : Transcendental ℂ q) {m b : ℂ} (hm : m ≠ 0)
    (hr : r = ι m*q + ι b) (z w k : ℂ) : (q-ι z)*(r-ι w) ≠ ι k := by
  intro h
  rw [hr] at h
  apply hm
  exact (quad_vanish hq (a := m) (b := b-w-z*m) (c := z*(w-b)-k) (by
    simp only [map_sub, map_mul]; linear_combination h)).1
private theorem circle_unique {q r : K} (hq : Transcendental ℂ q) {o u a z w k : ℂ} (ha : a ≠ 0)
    (h₁ : (q-ι o)*(r-ι u) = ι a) (h₂ : (q-ι z)*(r-ι w) = ι k) :
    o = z ∧ u = w ∧ a = k := by
  obtain ⟨hW, hB, hE⟩ := quad_vanish hq (a := u-w) (b := a-k-(u-w)*(o+z))
    (c := (u-w)*o*z-a*z+k*o) (by
      simp only [map_sub, map_mul, map_add]
      linear_combination (q-ι o)*h₂ - (q-ι z)*h₁)
  have hu := sub_eq_zero.mp hW
  have hk : a = k := sub_eq_zero.mp (by simpa [hW] using hB)
  refine ⟨?_, hu, hk⟩
  apply mul_left_cancel₀ ha
  linear_combination (norm := ring_nf) (by simpa [hW, ← hk] using hE : -(a*z)+a*o = 0)
private theorem offset_circle_id {C : Cline} (hC : Good C) {sg : ℝ} {t : K} (ht : Transcendental ℂ t)
    {z w k : ℂ} (h : (offZ C t - ι z)*(offW C sg t - ι w) = ι k) :
    ∃ o R, C = .circle o R ∧ o = z ∧ conj o = w ∧ ((R : ℂ)+1)^2 = k := by
  cases C with
  | line n d => exact (line_not_circle ht (slope_ne_zero hC) (b := lineB n (d+sg)) rfl z w k h).elim
  | circle o R => exact ⟨o, R, rfl, circle_unique (offZ_transcendental hC ht)
      (pow_ne_zero _ (outer_ne_zero hC)) (circle_offset_eq o R sg ht) h⟩
theorem offset_no_fixed_contact {C : Cline} (hC : Good C) (sg : ℝ) {t : K}
    (ht : Transcendental ℂ t) (z w : ℂ) :
    (offZ C t - ι z)*(offW C sg t - ι w) ≠ 1 := by
  intro h
  obtain ⟨o, R, rfl, _, _, he⟩ := offset_circle_id hC ht (k := 1) (by simpa using h)
  have he' : (R+1)^2 = 1 := by exact_mod_cast he
  change 0 < R at hC
  nlinarith [sq_nonneg R]
private theorem normal_eq_of_slope_eq {n m : ℂ} {d e : ℝ} (hn : Good (.line n d))
    (hm : Good (.line m e)) (h : lineM n = lineM m) : n = m := by
  have hsq : n^2 = m^2 := by simpa only [lineM, neg_inj, inv_inj] using h
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with he | he
  · exact he
  · have ho := hn.2
    rw [he] at ho
    simp only [Complex.neg_re, Complex.neg_im] at ho
    rcases ho with ho | ⟨hr, hi⟩ <;> rcases hm.2 with ho' | ⟨hr', hi'⟩ <;> linarith
private theorem offset_line_id {C : Cline} (hC : Good C) {n : ℂ} {b : ℝ}
    (hn : Good (.line n b)) {sg : ℝ} {t : K} (ht : Transcendental ℂ t)
    (h : offW C sg t = ι (lineM n)*offZ C t + ι (lineB n b)) :
    ∃ d, C = .line n d ∧ d+sg = b := by
  cases C with
  | line m d =>
    change ι (lineM m)*t + ι (lineB m (d+sg)) = ι (lineM n)*t + ι (lineB n b) at h
    obtain ⟨hM, hB⟩ := linear_vanish ht (b := lineM m - lineM n) (c := lineB m (d+sg) - lineB n b)
      (by simp only [map_sub]; linear_combination h)
    obtain rfl := normal_eq_of_slope_eq hC hn (sub_eq_zero.mp hM)
    have he := (div_left_inj' (normal_ne_zero hn)).mp (sub_eq_zero.mp hB : lineB m (d+sg) = lineB m b)
    exact ⟨d, rfl, Complex.ofReal_injective (mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) he)⟩
  | circle o R => exact (line_not_circle (offZ_transcendental hC ht) (slope_ne_zero hn) h
      o (conj o) _ (circle_offset_eq o R sg ht)).elim
theorem disc_line_factor (n : ℂ) (d : ℝ) (q r : K) :
    disc (.line n d) q r = (r - (ι (lineM n)*q + ι (lineB n (d+1)))) *
      (r - (ι (lineM n)*q + ι (lineB n (d-1)))) := by
  simp only [disc, coeff, lineM, lineB, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_one,
    map_add, map_sub, map_one, map_mul, map_neg, map_inv₀, map_pow, map_ofNat,
    div_eq_mul_inv, ← inv_pow]
  ring
theorem disc_circle_factor (o : ℂ) (s : ℝ) (q r : K) :
    disc (.circle o s) q r = ((q-ι o)*(r-ι (conj o)) - ι (((s+1)^2 : ℝ) : ℂ)) *
      ((q-ι o)*(r-ι (conj o)) - ι (((s-1)^2 : ℝ) : ℂ)) := by
  simp only [disc, coeff, Complex.ofReal_pow, Complex.ofReal_add, Complex.ofReal_sub,
    Complex.ofReal_one, map_pow, map_add, map_sub, map_one]
  ring
theorem offset_disc_ne_zero {C D : Cline} (hC : Good C) (hD : Good D) {sg : ℝ}
    (hsep : Separate C sg D) {t : K} (ht : Transcendental ℂ t) :
    disc D (offZ C t) (offW C sg t) ≠ 0 := by
  cases D with
  | line n d =>
    have avoid (b : ℝ) (hb : b = d+1 ∨ b = d-1) :
        offW C sg t - (ι (lineM n)*offZ C t + ι (lineB n b)) ≠ 0 := by
      intro he
      obtain ⟨e, rfl, heq⟩ := offset_line_id hC (b := b) hD ht (sub_eq_zero.mp he)
      rcases hsep with hn | ⟨hplus, hminus⟩
      · exact hn rfl
      · exact hb.elim (fun h => hplus (heq.trans h)) (fun h => hminus (heq.trans h))
    rw [disc_line_factor]
    exact mul_ne_zero (avoid _ (Or.inl rfl)) (avoid _ (Or.inr rfl))
  | circle o s =>
    have avoid (b : ℝ) (hb : b = s+1 ∨ b = s-1) :
        (offZ C t-ι o)*(offW C sg t-ι (conj o)) - ι ((b^2 : ℝ) : ℂ) ≠ 0 := by
      intro he
      obtain ⟨a, R, rfl, rfl, _, hR⟩ := offset_circle_id hC ht (sub_eq_zero.mp he)
      have heq : (R+1)^2 = b^2 := by exact_mod_cast hR
      rcases hsep with hn | ⟨hplus, hminus⟩
      · exact hn rfl
      · rcases hb with rfl | rfl
        · exact hplus heq
        · exact hminus heq
    rw [disc_circle_factor]
    exact mul_ne_zero (avoid _ (Or.inl rfl)) (avoid _ (Or.inr rfl))
private def splitOn (D : Cline) (z w : K) : Prop :=
  match D with
  | .line n d => w = ι (lineM n)*z + ι (lineB n d)
  | .circle o s => (z-ι o)*(w-ι (conj o)) = ι (s : ℂ)^2
private theorem splitOn_of_root {D : Cline} {q r h : K} (hh : h ≠ 0)
    (hquad : (coeff D q r).1*h^2 + (coeff D q r).2.1*h + (coeff D q r).2.2 = 0) :
    splitOn D (q+h) (r+1/h) := by
  cases D with
  | line n d =>
    simp only [coeff] at hquad
    change r+1/h = ι (lineM n)*(q+h) + ι (lineB n d)
    field_simp
    linear_combination -hquad
  | circle o s =>
    simp only [coeff] at hquad
    change (q+h-ι o)*(r+1/h-ι (conj o)) = ι (s : ℂ)^2
    field_simp
    linear_combination hquad
private theorem const_coords_of_readout {D : Cline} {z w : K} (hsite : splitOn D z w)
    {α β : ℂ} (hs : ScalarGood α β D) {k : ℂ} (hk : ι α*z + ι β*w = ι k) :
    ∃ z₀ w₀ : ℂ, z = ι z₀ ∧ w = ι w₀ := by
  cases D with
  | line n d =>
    change w = ι (lineM n)*z + ι (lineB n d) at hsite
    change α+β*lineM n ≠ 0 at hs
    let z₀ := (k-β*lineB n d)/(α+β*lineM n)
    have hz : z = ι z₀ := by
      dsimp only [z₀]
      rw [map_div₀]
      apply (eq_div_iff ((map_ne_zero ι).mpr hs)).mpr
      simp only [map_add, map_mul, map_sub]
      rw [hsite] at hk
      linear_combination hk
    exact ⟨z₀, lineM n*z₀ + lineB n d, hz, by simpa [hz] using hsite⟩
  | circle o s =>
    change (z-ι o)*(w-ι (conj o)) = ι (s : ℂ)^2 at hsite
    let x := z - ι o
    have qx : ι α*x^2 + ι (α*o + β*conj o - k)*x + ι (β*(s : ℂ)^2) = 0 := by
      simp only [x, map_sub, map_add, map_pow, map_mul]
      linear_combination (z-ι o)*hk - ι β*hsite
    have hx : IsAlgebraic ℂ x := by
      by_contra htr
      exact hs.1 (quad_vanish htr qx).1
    obtain ⟨x₀, he⟩ := exists_const hx
    have hz : z = ι (x₀+o) := by rw [map_add, ← he]; exact (sub_add_cancel z _).symm
    refine ⟨x₀+o, (k-α*(x₀+o))/β, hz, ?_⟩
    rw [map_div₀]
    apply (eq_div_iff ((map_ne_zero ι).mpr hs.2)).mpr
    simp only [map_sub, map_mul, ← hz]
    linear_combination hk
theorem offset_scalar_transcendental {C D : Cline} (hC : Good C) {sg : ℝ} {t : K}
    (ht : Transcendental ℂ t) {h : K} (hh : h ≠ 0)
    (hquad : let v := coeff D (offZ C t) (offW C sg t); v.1*h^2 + v.2.1*h + v.2.2 = 0)
    {α β : ℂ} (hs : ScalarGood α β D) :
    Transcendental ℂ (ι α*(offZ C t+h) + ι β*(offW C sg t+1/h)) := by
  intro ha
  obtain ⟨k, hk⟩ := exists_const ha
  obtain ⟨z, w, hz, hw⟩ := const_coords_of_readout (splitOn_of_root (D := D) hh hquad) hs hk
  apply offset_no_fixed_contact hC sg ht z w
  rw [← hz, ← hw]
  simp [hh]
end
end Erdos104.ClineFold
