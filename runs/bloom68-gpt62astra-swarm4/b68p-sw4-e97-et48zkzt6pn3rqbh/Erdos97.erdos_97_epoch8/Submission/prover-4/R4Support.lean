import Submission.R4Products

/-! Strictly exposing the moving points: macroscopic gaps between layers and
quadratic gaps inside each layer. -/

noncomputable section
open Filter
open scoped Topology ComplexConjugate

namespace E97.R4

variable {ι σ : Type} [DecidableEq ι] (D : Pattern ι σ) {P : Params ι} (M : Motion P)

/-- The normal in the original coordinates, tilted through first order in `e`. -/
def direction (m : σ → ℝ) (s : σ) (n : ℕ) : ℂ :=
  macroPt P.g (D.layer s) * P.u * (1 + Complex.I * ((m s * M.e n : ℝ) : ℂ))

private lemma tilted_normal (b u z : ℂ) (a : ℝ) :
    normal (b*u*(1 + Complex.I*(a:ℂ))) (b*z) =
      Complex.normSq b * (normal u z + a * tangent u z) := by
  unfold normal tangent
  simp only [map_mul, map_add, map_one, Complex.conj_I, Complex.conj_ofReal]
  have he : conj b * conj u * (1 + -Complex.I * (a:ℂ)) * (b*z) =
      (conj b * b) * (conj u*z - (a:ℂ)*(Complex.I*(conj u*z))) := by ring
  rw [he, ← Complex.normSq_eq_conj_mul_self, Complex.re_ofReal_mul, Complex.sub_re,
      Complex.re_ofReal_mul, Complex.I_mul_re]
  ring

/-- Difference in the multiplicative coordinates of the source layer. -/
private def gap (s t : σ) (n : ℕ) : ℂ :=
  (macroPt P.g (D.layer t) / macroPt P.g (D.layer s)) * frame D M t n - frame D M s n

private lemma point_sub (s t : σ) (n : ℕ) :
    point D M t n - point D M s n = macroPt P.g (D.layer s) * gap D M s t n := by
  rw [point_eq, point_eq, gap, mul_sub, ← mul_assoc]
  field_simp [macro_ne_zero (P := P)]

private def score (m : σ → ℝ) (s t : σ) (n : ℕ) : ℝ :=
  normal P.u (gap D M s t n) + (m s * M.e n) * tangent P.u (gap D M s t n)

private lemma gap_same {s t : σ} (hl : D.layer t = D.layer s) (n : ℕ) :
    gap D M s t n = (frame D M t n - 1) - (frame D M s n - 1) := by
  rw [gap, hl, div_self (macro_ne_zero (P := P) _), one_mul]
  ring

private lemma score_same (m : σ → ℝ) (hs : GoodSlope D P m) (J : JetRules)
    {s t : σ} (hl : D.layer t = D.layer s) (hne : t ≠ s) :
    ∀ᶠ n in atTop, score D M m s t n < 0 := by
  have ht := (frame_tangent D M J t).sub (frame_tangent D M J s)
  have hn := (frame_normal D M J t).sub (frame_normal D M J s)
  have h : Tendsto (fun n => score D M m s t n / M.e n^2) atTop
      (𝓝 (((offset P (D.layer t) - height D P t) - (offset P (D.layer s) - height D P s)) +
        m s * (phase D P t - phase D P s))) := by
    apply (hn.add (ht.const_mul (m s))).congr
    intro n
    unfold score
    rw [gap_same D M hl]
    simp only [normal, tangent, mul_sub, Complex.sub_re, Complex.sub_im]
    field_simp [(M.epos n).ne']
  have hneg : ((offset P (D.layer t) - height D P t) - (offset P (D.layer s) - height D P s)) +
        m s * (phase D P t - phase D P s) < 0 := by
    rw [hl]
    linarith only [hs s t hl hne]
  filter_upwards [h.eventually_lt_const hneg] with n hn'
  simpa only [zero_mul] using (div_lt_iff₀ (pow_pos (M.epos n) 2)).mp hn'

private lemma score_other (m : σ → ℝ) (J : JetRules) {s t : σ} (hl : D.layer t ≠ D.layer s) :
    ∀ᶠ n in atTop, score D M m s t n < 0 := by
  have hg : Tendsto (gap D M s t) atTop (𝓝 (macroPt P.g (D.layer t) / macroPt P.g (D.layer s) - 1)) := by
    unfold gap
    simpa only [mul_one] using
      ((frame_tendsto D M J t).const_mul (macroPt P.g (D.layer t) / macroPt P.g (D.layer s))).sub
        (frame_tendsto D M J s)
  have hw := hg.const_mul (conj P.u)
  have hn := (Complex.continuous_re.tendsto _).comp hw
  have ht := (Complex.continuous_im.tendsto _).comp hw
  have h : Tendsto (score D M m s t) atTop
      (𝓝 (normal P.u (macroPt P.g (D.layer t) / macroPt P.g (D.layer s) - 1))) := by
    unfold score
    simpa only [normal, tangent, Function.comp_def, mul_zero, zero_mul, add_zero] using
      hn.add ((M.elim0.const_mul (m s)).mul ht)
  exact h.eventually_lt_const (P.outer _ _ hl)

/-- Since there are only finitely many pairs, a common time exposes all points strictly. -/
lemma supported_time [Finite σ] (m : σ → ℝ) (hs : GoodSlope D P m) (J : JetRules) :
    ∃ n : ℕ, ∀ s t, t ≠ s → normal (direction D M m s n) (point D M t n - point D M s n) < 0 := by
  apply Eventually.exists (f := atTop)
  apply eventually_all.mpr
  intro s
  apply eventually_all.mpr
  intro t
  by_cases hne : t = s
  · exact Eventually.of_forall fun _ h => (h hne).elim
  have hev : ∀ᶠ n in atTop, score D M m s t n < 0 := by
    by_cases hl : D.layer t = D.layer s
    · exact score_same D M m hs J hl hne
    · exact score_other D M m J hl
  filter_upwards [hev] with n hn
  intro _
  rw [point_sub, direction, tilted_normal]
  exact mul_neg_of_pos_of_neg (Complex.normSq_pos.mpr (macro_ne_zero (P := P) _)) hn

end E97.R4
