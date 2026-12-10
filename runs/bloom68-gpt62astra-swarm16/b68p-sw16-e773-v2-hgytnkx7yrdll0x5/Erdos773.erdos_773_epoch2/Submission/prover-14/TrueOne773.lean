import Submission.QuadBlur773
import Submission.BilinLift773
import Submission.SplitSelect773

/-! # Unrestricted true single-side major arc test

First detect the pure and mixed quadratic coefficients on the integer box. The product
of their denominators is a common period of the rational quadratic part. Translations
by this period test *both* linear coefficients without restricting the box to a mesh.
-/
namespace Erdos773.TrueOne

open Filter SplitPhase SplitMajor SplitSelect MajorScale Weyl

/-- The internal detection exponent is smaller than both requested exponents. -/
noncomputable def margin (a b : ℝ) : ℝ := min (min a b) 1 / 16
noncomputable def save (a b : ℝ) : ℝ := min (QuadBlur.blurGain (margin a b)) (Bilin.gain (margin a b))

theorem margin_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : 0 < margin a b :=
  div_pos (lt_min (lt_min ha hb) zero_lt_one) (by norm_num)

theorem margin_le {a b : ℝ} : 16 * margin a b ≤ a ∧ 16 * margin a b ≤ b ∧ 16 * margin a b ≤ 1 := by
  have e : 16 * margin a b = min (min a b) 1 := by unfold margin; ring
  rw [e]
  exact ⟨(min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _), min_le_right _ _⟩

theorem save_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : 0 < save a b :=
  lt_min (QuadBlur.blurGain_pos (margin_pos ha hb)) (Bilin.gain_pos (margin_pos ha hb))

/-- The tests use exactly the true `Coeff.atom`, with no extra unit prefactor. -/
theorem avg_atom (R V : ℕ) (c : Coeff) :
    QuadShift.avg R V c.C c.C c.D c.A c.E 0 = boxMean R (fun x => boxMean V (c.atom x)) := by
  apply boxMean_congr
  intro x _
  apply boxMean_congr
  intro y _
  congr 1
  unfold QuadShift.phase Coeff.eval
  ring

private theorem two_common {N e C D : ℝ} (hn : 0 < N) (hC : Major N 2 e C) (hD : Major N 2 e D) :
    ∃ q : ℕ, 0 < q ∧ (q:ℝ) ≤ N^(2*e) ∧ ∃ z v : ℤ,
      |(q:ℝ)*C-z| ≤ N^(-2+3*e) ∧ |(q:ℝ)*D-v| ≤ N^(-2+3*e) := by
  obtain ⟨z,r,hr,hsr,heC⟩ := hC
  obtain ⟨v,s,hs,hss,heD⟩ := hD
  have hz : (0:ℝ) < r := by exact_mod_cast hr
  have hv : (0:ℝ) < s := by exact_mod_cast hs
  have hq : ((r*s:ℕ):ℝ) ≤ N^(2*e) := by
    rw [Nat.cast_mul, two_mul e, Real.rpow_add hn]
    exact mul_le_mul hsr hss hv.le (Real.rpow_nonneg hn.le _)
  have hmul {β : ℝ} (h : |β| ≤ N^(-2+e)) : |((r*s:ℕ):ℝ)*β| ≤ N^(-2+3*e) := by
    rw [abs_mul, Nat.abs_cast]
    calc
      _ ≤ N^(2*e)*N^(-2+e) := mul_le_mul hq h (abs_nonneg _) (Real.rpow_nonneg hn.le _)
      _ = _ := by rw [← Real.rpow_add hn]; ring_nf
  refine ⟨r*s,mul_pos hr hs,hq,z*s,v*r,?_,?_⟩
  · have eqn : ((r*s:ℕ):ℝ)*C-(z*s:ℤ) = ((r*s:ℕ):ℝ)*(C-z/r) := by push_cast; field_simp
    rw [eqn]; exact hmul heC
  · have eqn : ((r*s:ℕ):ℝ)*D-(v*r:ℤ) = ((r*s:ℕ):ℝ)*(D-v/s) := by push_cast; field_simp
    rw [eqn]; exact hmul heD

/-- A deliberately uniform translated-bias constant; both box radii lie between `N` and `4N`. -/
private theorem scaled_error {N R V q W : ℝ} (hn : 0<N) (hR : N ≤ R) (hR' : R ≤ 4*N)
    (hV : V ≤ 4*N) (_hq : 0 ≤ q) (hqN : q ≤ N) (hqw : q ≤ W) (hw : 0 ≤ W) :
    2*q/(2*R+1) + 2*Real.pi*((W/N^2)*(2*R+q)+(W/N^2)*V) ≤ 106*W/N := by
  have hu : 2*R+q ≤ 9*N := by linarith only [hR', hqN]
  have hv : (W/N^2)*(2*R+q) + (W/N^2)*V ≤ (W/N^2)*(13*N) := by
    rw [← mul_add]; exact mul_le_mul_of_nonneg_left (by linarith only [hu,hV]) (by positivity)
  apply (add_le_add (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hqw (by norm_num : (0:ℝ)≤2))
    hn (by linarith only [hR, hn])) ((mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ 2*Real.pi)).trans
      (mul_le_mul_of_nonneg_right (show (2:ℝ)*Real.pi ≤ 8 by linarith only [Real.pi_lt_four]) (by positivity)))).trans_eq
  field_simp
  ring

private theorem major_linear_of_round {q : ℕ} {θ N a : ℝ} (hq : 0 < q) (hden : (q:ℝ) ≤ N^a)
    (he : |(q:ℝ)*θ-round ((q:ℝ)*θ)| ≤ N^(-1+a)) : Major N 1 a θ := by
  have hq₀ : (0:ℝ) < q := by exact_mod_cast hq
  have hq₁ : (1:ℝ) ≤ q := by exact_mod_cast hq
  refine ⟨round ((q:ℝ)*θ), q, hq, hden, ?_⟩
  rw [show θ - (round ((q:ℝ)*θ):ℝ)/q = ((q:ℝ)*θ - round ((q:ℝ)*θ))/q by field_simp,
    abs_div, abs_of_pos hq₀, Nat.cast_one]
  exact (div_le_self (abs_nonneg _) hq₁).trans he

/-- For all sufficiently large heights, the same gain works on every true box and every
real coefficient tuple (including arbitrary coefficients/twists depending on the height). -/
theorem inverse (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : ∀ᶠ N : ℕ in atTop,
    ∀ R V : ℕ, N ≤ R → N ≤ V → R ≤ 4*N → V ≤ 4*N → ∀ c : Coeff,
      (N:ℝ)^(-save a b) ≤ ‖boxMean R (fun x => boxMean V (c.atom x))‖ →
      Ret N a c ∧ Major N 2 b c.D := by
  let e := margin a b
  let g := save a b
  have hep : 0 < e := margin_pos ha hb
  obtain ⟨hea,heb,heu⟩ := margin_le (a := a) (b := b)
  change 16*e ≤ a at hea; change 16*e ≤ b at heb; change 16*e ≤ 1 at heu
  have hgc : g ≤ QuadBlur.blurGain e := min_le_left _ _
  have hgd : g ≤ Bilin.gain e := min_le_right _ _
  have hge : g ≤ e := hgd.trans ((min_le_left (e/16) _).trans (by linarith only [hep] : e/16 ≤ e))
  have hga : 3*e+g < a := by linarith only [hge,hea,hep]
  have hlim : Tendsto (fun N:ℕ => (N:ℝ)^(a-(3*e+g))) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr hga)).comp tendsto_natCast_atTop_atTop
  filter_upwards [QuadBlur.detect_C e hep, Bilin.eventually_rectMinor e hep,
      hlim.eventually_ge_atTop 106, eventually_ge_atTop (1:ℕ)] with N hblur hbil hconst hN
  have hn : (0:ℝ)<N := by exact_mod_cast hN
  have hn1 : (1:ℝ)≤N := by exact_mod_cast hN
  intro R V hR hV hR' hV' c hbig
  change (N:ℝ)^(-g) ≤ _ at hbig
  have hC := hblur R V hR c ((Real.rpow_le_rpow_of_exponent_le hn1 (neg_le_neg hgc)).trans hbig)
  have hD : Major N 2 e c.D := by
    by_contra h
    have hsmall := (hbil R V (hR.trans (Nat.le_self_pow (by decide) _))
      (hV.trans (Nat.le_self_pow (by decide) _)) (by simpa only [sq] using Nat.mul_le_mul hR hV)).2.2 c h
    exact (hsmall.trans_le ((Real.rpow_le_rpow_of_exponent_le hn1 (neg_le_neg hgd)).trans hbig)).false
  obtain ⟨q,hq,hqc,z,v,hz,hv⟩ := two_common hn hC hD
  have hqc' : (q:ℝ) ≤ (N:ℝ)^(3*e) := hqc.trans (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith only [hep]))
  have hqN : (q:ℝ) ≤ N := by simpa using hqc.trans (Real.rpow_le_rpow_of_exponent_le hn1
    (by linarith only [heu,hep] : 2*e ≤ 1))
  have hden : (q:ℝ) ≤ (N:ℝ)^a := hqc.trans (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith only [hea,hep]))
  have hδ : 0 < (N:ℝ)^(-g) := Real.rpow_pos_of_pos hn _
  rw [← avg_atom R V] at hbig
  have eβ : (N:ℝ)^(-2+3*e) = (N:ℝ)^(3*e)/(N:ℝ)^2 := by
    rw [show -2+3*e = 3*e-(2:ℕ) by norm_num; ring, Real.rpow_sub hn, Real.rpow_natCast]
  have bound {r w : ℕ} (hr : N ≤ r) (hr' : r ≤ 4*N) (hw : w ≤ 4*N) :
      (2*(q:ℝ)/(2*(r:ℝ)+1) + 2*Real.pi*((N:ℝ)^(-2+3*e)*(2*(r:ℝ)+q)+(N:ℝ)^(-2+3*e)*w))/(N:ℝ)^(-g) ≤
        (N:ℝ)^(-1+a) := by
    rw [eβ]
    calc
      _ ≤ (106*(N:ℝ)^(3*e)/N)/(N:ℝ)^(-g) := div_le_div_of_nonneg_right
        (scaled_error hn (by exact_mod_cast hr) (by exact_mod_cast hr') (by exact_mod_cast hw)
          q.cast_nonneg hqN hqc' (Real.rpow_nonneg hn.le _)) hδ.le
      _ ≤ ((N:ℝ)^(a-(3*e+g))*(N:ℝ)^(3*e)/N)/(N:ℝ)^(-g) := by gcongr
      _ = _ := by
        rw [← Real.rpow_add hn, ← Real.rpow_sub_one hn.ne', ← Real.rpow_sub hn]
        congr 1; ring
  refine ⟨⟨hC.mono hn1 (by linarith only [hea,hep]), ?_, ?_⟩, hD.mono hn1 (by linarith only [heb,hep])⟩
  · exact major_linear_of_round hq hden ((QuadShift.detect_A hq hδ hbig hz hv).trans (bound hR hR' hV'))
  · exact major_linear_of_round hq hden ((QuadShift.detect_E hq hδ hbig hz hv).trans (bound hV hV' hR'))

set_option exponentiation.threshold 2048 in
/-- Powers specialized to the original law; the returned strict saving is simultaneous in every
prime, every eligible signed atom, and every profile depending on the height. -/
theorem dropped (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : ∀ᶠ M : ℕ in atTop,
    let N := M^1000; let S := 2*M*N; let V := M^999
    ∀ {p : ℕ}, M ≤ p → p ≤ 2*M → ∀ c : Coeff, ¬(Ret N a c ∧ Major N 2 b c.D) →
      ‖boxMean (S/p) (fun u => boxMean (p*V) (c.atom u))‖ < (N:ℝ)^(-save a b) := by
  have hlim : Tendsto (fun M:ℕ => M^1000) atTop atTop :=
    tendsto_atTop_mono (fun i => Nat.le_self_pow (by decide) i) tendsto_id
  filter_upwards [hlim.eventually (inverse a b ha hb), eventually_ge_atTop (1:ℕ)] with M h hM
  dsimp only
  intro p hp hp' c hd
  have hn : M^1000 = M*M^999 := pow_succ' M 999
  obtain ⟨hu,hu'⟩ := u_bounds (N := M^1000) hM hp hp'
  obtain ⟨hw,hw'⟩ := w_bounds hp hp' hn.le (show M*M^999 ≤ 2*M^1000 by rw [← hn]; omega)
  apply lt_of_not_ge
  exact fun hlarge => hd (h _ _ hu hw (by omega) hw' c hlarge)

end Erdos773.TrueOne
