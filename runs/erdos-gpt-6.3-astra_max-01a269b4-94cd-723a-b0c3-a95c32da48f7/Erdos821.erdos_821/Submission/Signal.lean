import Submission.Signed
import Submission.Ram
import Submission.SampleAvg
import Submission.Pressure

/-! The nonempty subsets contribute a single common background. -/
noncomputable section
namespace E821.Band
open Finset Real
open scoped Classical
variable (b : Band) {ι : Type} [Fintype ι] [DecidableEq ι]
  {P : ℝ} {l m B h Z x y : ℕ} {F G v w : ℕ → ℂ}

lemma freq_cost (ok : b.RiskOK ι P l B h Z) : ((freq (B^20)).card : ℝ) ≤ P := by
  refine (Nat.cast_le.mpr (freq_card (B^20))).trans ?_
  rw [Nat.cast_pow,Nat.cast_pow,← pow_mul]
  exact (le_add_of_nonneg_right zero_le_one).trans ok.hcoef

lemma read_error (ok : b.RiskOK ι P l B h Z) (hfc : b.Forecast P l m B Z x y F G v w)
    (hx : Z ≤ x) (hy : y ≤ 2*Z) (L : ℕ) (hL : Z < 2^L) (hlp : (L:ℝ) ≤ P)
    (I : Finset ι) (hi : I.Nonempty) (him : I.card ≤ m) :
    (∑ u ∈ Ico x y, ‖b.reading B h l G I u - predict (B^20) w (u+h)‖) ≤ (Z:ℝ)/P^57 := by
  have hz : 0 < Z := ok.hZ
  have hp : 0 < P := by linarith [ok.big]
  let E (z : ℕ × ℕ) r a := ‖sample r z (b.field (l+I.card) G) a - w z.1‖
  let H (s : b.Labels ι) (u : ℕ) := ∑ z ∈ freq (B^20),
      E z (rad B (b.prod I s)) (b.prod I s * (u+h))
  have he (u : ℕ) : ‖b.reading B h l G I u - predict (B^20) w (u+h)‖ ≤
      (b.labels ι).r (fun s => H s u) := by
    unfold reading
    rw [← (b.labels ι).c_const (predict ..), ← Law.c_sub]
    refine (Law.norm_c ..).trans (Law.mono _ fun s => ?_)
    simp only [coeff, shifts, if_neg hi.ne_empty, dest]
    rw [sample_filt, ← predict_mul _ _ _ _ (b.risk_prime ok s I), predict, ← sum_sub_distrib]
    refine norm_sum_le_of_le _ fun z _ => ?_
    simp only [E, ← mul_sub, norm_mul, ph, norm_e, one_mul,le_refl]
  refine (sum_le_sum (s := Ico x y) fun u _ => he u).trans ?_
  unfold H
  simp only [Law.r_sum]
  rw [sum_comm]
  refine le_trans (b:=∑ _z ∈ freq (B^20), (Z:ℝ)/P^58) ?_ ?_
  simp only [← Law.r_sum _ (Ico x y)]
  · exact sum_le_sum fun z hz => b.sample_avg ok L hL hlp I hi (Ico x y)
      (Ico_subset_Ico hx hy) (E z) (fun _ _ => norm_nonneg _)
      (fun R hr hrz hl => hfc.right _ him R hr hrz hl z hz)
  · rw [sum_const,nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right (b.freq_cost ok) (by positivity)).trans_eq ?_
    field_simp

lemma read_pole (ok : b.RiskOK ι P l B h Z) (hfc : b.Forecast P l m B Z x y F G v w)
    (hx : Z ≤ x) (hy : y ≤ 2*Z) (L : ℕ) (hL : Z < 2^L) (hlp : (L:ℝ) ≤ P)
    (I : Finset ι) (hi : I.Nonempty) (him : I.card ≤ m) :
    ‖(∑ u ∈ Ico x y, b.field l F u * b.reading B h l G I u) -
      ((y-x:ℕ):ℂ) * pole (B^20) h v w‖ ≤ (Z:ℝ)/P^40 := by
  have hp : 0 < P := by linarith [ok.big]
  have hp' : 2 ≤ P := by linarith [ok.big]
  have hz : 0 < Z := ok.hZ
  refine (norm_sub_le_norm_sub_add_norm_sub _
    (∑ u ∈ Ico x y, b.field l F u * predict (B^20) w (u+h)) _).trans ?_
  refine (add_le_add (b := (Z:ℝ)/P^51) (d := Z/P^51) ?_ ?_).trans ?_
  · rw [← sum_sub_distrib]
    refine (norm_sum_le ..).trans ?_
    refine le_trans ?_ (le_trans (mul_le_mul_of_nonneg_left
      (b.read_error ok hfc hx hy L hL hlp I hi him) (by positivity : 0 ≤ P*P^4)) (by grow [hp']))
    rw [mul_sum]
    refine sum_le_sum fun u _ => ?_
    rw [← mul_sub, norm_mul, field, norm_mul, Complex.norm_real, Real.norm_of_nonneg (b.mark_nn _ _)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (hfc.mark _) (hfc.f _) (norm_nonneg _) hp.le)
      (norm_nonneg _)
  · simp only [predict, pole, mul_sum]
    rw [sum_comm, ← sum_sub_distrib]
    refine (norm_sum_le_of_le _ (n:=fun _ => (Z:ℝ)/P^60*P) ?_).trans ?_
    · intro z hz
      have he : (∑ u ∈ Ico x y, b.field l F u * (ph z (u+h)*w z.1)) -
          ((y-x:ℕ):ℂ)*(ph z h*(v z.1*w z.1)) =
           ((∑ u ∈ Ico x y, ph z u * b.field l F u) - ((y-x:ℕ):ℂ)*v z.1) * (ph z h*w z.1) := by
        rw [sub_mul,sum_mul]
        congr 1
        · refine sum_congr rfl fun u _ => ?_; rw [ph_add]; ring
        · ring
      rw [he,norm_mul,norm_mul,show ‖ph z h‖=1 from norm_e _,one_mul]
      exact mul_le_mul (hfc.left z hz) (hfc.w0 z hz) (norm_nonneg _) (by positivity)
    · rw [sum_const,nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_right (b.freq_cost ok) (by positivity)).trans (by grow [hp'])
  · rw [← two_mul]; grow [hp']

theorem signal {a : ℝ} {N : ℕ} (ok : b.RiskOK ι P l B h Z) (ho : b.Pressure ι l m B h Z N (P^4) a)
    (hfc : b.Forecast P l m B Z x y F G v w) (hm : 0 < m) (hc : l+m ≤ Fintype.card ι)
    (hs : (2:ℝ)^m ≤ P) (hx : Z ≤ x) (hxy : x ≤ y) (hy : y ≤ 2*Z)
    (L : ℕ) (hL : Z < 2^L) (hlp : (L:ℝ) ≤ P) (hf : b.invariant F) (hg : b.invariant G)
    (M : ℝ) (hM : 1 ≤ M)
    (hF : ∀ n ≤ 4*(2^N*Z), (∑ u ∈ Icc 1 n, ‖F u‖^2) ≤ n*M)
    (hG : ∀ n ≤ 4*(2^N*Z), (∑ u ∈ Icc 1 n, ‖G u‖^2) ≤ n*M) :
    ‖(∑ u ∈ Ico x y, b.field l F u * b.field l G (u+h)) -
      ((y-x:ℕ):ℂ) * pole (B^20) h v w‖ ≤
    (Z:ℝ)/P^38 + 10000 * (1+Real.log ((2^N*Z:ℕ):ℝ)) * y * ((N:ℝ) * (4*a*M)) := by
  have hh := b.pressure ho x y hx hxy hy F G hf hg hfc.g M hM hF hG
  refine le_trans (norm_le_norm_sub_add _ _) (add_le_add ?_ hh)
  exact b.signed_flow ok hm hc hs _ (Ico_subset_Ico hx hy) F G hfc.f hfc.g _
    (fun I hi him => b.read_pole ok hfc hx hy L hL hlp I hi him)
end E821.Band
