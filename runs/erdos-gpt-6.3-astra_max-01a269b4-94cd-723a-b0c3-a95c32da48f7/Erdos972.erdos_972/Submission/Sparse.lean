import Submission.LogMultiples
import Submission.Mellin

/-!
# Restriction to sparse sets of Mellin frequencies

A quadratic large sieve for the prime polynomial. Frequencies may include
nearby points on the Fourier grid, not just far-separated ordinates. The
loss is independent of the length of the logarithmic prime band at fixed
ratio. The slack in the inequality also controls a quadratic integral on
semiprimes, since the harmonic Selberg majorant has explicit values there.
-/
noncomputable section
namespace Erdos972.Spectral
open Erdos972.Analytic Erdos972.Selberg Finset Complex
open scoped ComplexConjugate
namespace Sparse

variable {b X P r z : ℕ} {S : Finset ℝ} {T C L : ℝ} {a : ℝ → ℂ}

/-- All pairwise frequency differences are either large or orthogonal
on the log interval. -/
def Good (b : ℕ) (T L : ℝ) (S : Finset ℝ) : Prop :=
  ∀ s ∈ S, ∀ t ∈ S, VDC.separated b T (s-t) ∧ |s-t| ≤ L

def square (S : Finset ℝ) (a : ℝ → ℂ) := ∑ t ∈ S, ‖a t‖^2

def test (S : Finset ℝ) (a : ℝ → ℂ) (n : ℕ) := ∑ t ∈ S, a t * osc (t*Real.log n)

def amplitude (S : Finset ℝ) (a : ℝ → ℂ) (n : ℕ) := ‖test S a n‖^2 / n

lemma square_nn (S : Finset ℝ) (a : ℝ → ℂ) : 0 ≤ square S a := sum_nonneg fun _ _ => sq_nonneg _

lemma amplitude_nn (S : Finset ℝ) (a : ℝ → ℂ) (n : ℕ) : 0 ≤ amplitude S a n := by
  unfold amplitude; positivity

private lemma expand (S : Finset ℝ) (a : ℝ → ℂ) (n : ℕ) :
    (amplitude S a n : ℂ) = ∑ s ∈ S, ∑ t ∈ S, a s * conj (a t) * VDC.unit (s-t) n := by
  rw [amplitude,ofReal_div,← normSq_eq_norm_sq,← mul_conj,test,map_sum,sum_mul_sum,sum_div]
  refine sum_congr rfl fun s _ => ?_
  rw [sum_div]
  refine sum_congr rfl fun t _ => ?_
  rw [VDC.unit,sub_mul,VDC.osc_sub,ofReal_natCast,map_mul]; ring

private lemma expand_main (S : Finset ℝ) (a : ℝ → ℂ) (b : ℕ) :
    (↑(Real.log b * square S a):ℂ) = ∑ s ∈ S, ∑ t ∈ S,
     a s * conj (a t) * (if s-t = 0 then (Real.log b:ℂ) else 0) := by
  simp only [square,ofReal_mul,ofReal_sum,mul_sum,← normSq_eq_norm_sq,← mul_conj,sub_eq_zero]
  refine sum_congr rfl fun s hs => ?_
  simp [hs,mul_comm]

private lemma expand_mult (S : Finset ℝ) (a : ℝ → ℂ) (b X d : ℕ) :
    (↑((∑ n ∈ Icc X (b*X), amplitude S a n * hit d n) * d):ℂ) =
    ∑ s ∈ S, ∑ t ∈ S, a s * conj (a t) *
      (d * ∑ n ∈ Icc X (b*X), hit d n * VDC.unit (s-t) n) := by
  simp only [ofReal_mul,ofReal_sum,expand,ofReal_natCast,sum_mul,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun t _ => sum_congr rfl fun n _ => ?_
  ring

structure Frame (r b X z P : ℕ) (T C L : ℝ) : Prop where
  width : 1 ≤ b
  pos : 1 ≤ z
  cut : z < X
  scale : 16 ≤ T
  size : VDC.threshold (b+1) r ≤ T
  shifts : T^(6^(r+1)) ≤ (P:ℝ)
  length : (P:ℝ)^5 ≤ X / (z:ℝ)^2
  height : L * P ≤ X / (z:ℝ)^2 * P^r
  cost : RangeBound z C
  cost_nn : 0 ≤ C

/-- Allow finitely many frequencies with nonzero cross terms from the log integral. -/
private def form (S : Finset ℝ) (a : ℝ → ℂ) (b X P : ℕ) :=
  ∑ s ∈ S, ∑ t ∈ S, a s * conj (a t) * VDC.center b X P (s-t)

private lemma gram_err {e : ℝ} (he : 0 ≤ e) (S : Finset ℝ) (a : ℝ → ℂ) (U V : ℝ → ℂ)
    (hu : ∀ s ∈ S, ∀ t ∈ S, ‖U (s-t) - V (s-t)‖ ≤ e) :
    ‖(∑ s ∈ S, ∑ t ∈ S, a s * conj (a t) * U (s-t)) -
      (∑ s ∈ S, ∑ t ∈ S, a s * conj (a t) * V (s-t))‖ ≤ e * #S * square S a := by
  rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ s ∈ S, ∑ t ∈ S, e * ‖a s‖ * ‖a t‖ := by
      refine (norm_sum_le ..).trans (sum_le_sum fun s hs => ?_)
      rw [← sum_sub_distrib]
      refine (norm_sum_le ..).trans (sum_le_sum fun t h₁ => ?_)
      rw [← mul_sub,norm_mul,norm_mul,norm_conj,mul_assoc e, mul_comm e]
      exact mul_le_mul_of_nonneg_left (hu s hs t h₁) (by positivity)
    _ = e * (∑ t ∈ S, ‖a t‖)^2 := by
      rw [sq,sum_mul_sum,mul_sum]
      refine sum_congr rfl fun s _ => ?_
      simp only [mul_sum,mul_assoc]
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left sq_sum_le_card_mul_sum_sq he

private lemma distribution_center (h : Frame r b X z P T C L)
    (g : ∀ s ∈ S, ∀ t ∈ S, |s-t| ≤ L) (a : ℝ → ℂ) :
    Approx (Icc X (b*X)) (amplitude S a) z (form S a b X P).re
      (8/T * #S * square S a) := by
  intro d hd hd'
  have ht : 1 ≤ T := by linarith [h.scale]
  have hz := h.pos
  have hd₀ : 0 < (d:ℝ) := by positivity
  have hd₁ : X/(z:ℝ)^2 ≤ X/(d:ℝ) := by
    apply div_le_div_of_nonneg_left (by positivity) hd₀
    exact_mod_cast hd'
  rw [← ofReal_re ((∑ n ∈ Icc X (b*X), amplitude S a n * hit d n) * d), ← sub_re,
    expand_mult,form]
  refine (abs_re_le_norm _).trans <| gram_err (by positivity) S a (fun t =>
    (d:ℂ) * ∑ n ∈ Icc X (b*X), hit d n * VDC.unit t n) (VDC.center b X P) ?_
  intro s hs t h₁
  exact VDC.log_spectral hd (hz.trans h.cut.le) h.width ht h.size h.shifts
    (h.length.trans hd₁) ((mul_le_mul_of_nonneg_right (g s hs t h₁) (by positivity : 0 ≤ (P:ℝ))).trans
      (h.height.trans (mul_le_mul_of_nonneg_right hd₁ (by positivity))))

private lemma center_error (h : Frame r b X z P T C L) (hn : #S ≤ 3)
    (hg : ∀ s ∈ S, ∀ t ∈ S, s ≠ t → 10000 ≤ Real.log b * |s-t|) (a : ℝ → ℂ) :
    |(form S a b X P).re - Real.log b * square S a| ≤ (Real.log b * square S a)/1000 := by
  have hw := Real.log_nonneg (by exact_mod_cast h.width : (1:ℝ) ≤ b)
  rw [← ofReal_re (Real.log b * square S a),← sub_re,expand_main,form]
  refine (abs_re_le_norm _).trans <| le_trans (gram_err
    (by positivity : 0 ≤ Real.log b/5000) S a (VDC.center b X P)
      (fun t => if t = 0 then (Real.log b:ℂ) else 0) ?_) ?_
  · intro s hs t ht
    by_cases he : s = t
    · simp [he,VDC.center]; positivity
    have hd := sub_ne_zero.mpr he
    rw [if_neg hd,sub_zero]
    refine (VDC.center_bound b X P hd).trans ?_
    rw [div_le_div_iff₀ (abs_pos.mpr hd) (by norm_num)]
    linarith only [hg s hs t ht he]
  · have hu := mul_le_mul_of_nonneg_left (show (#S:ℝ) ≤ 3 by exact_mod_cast hn)
      (mul_nonneg hw (square_nn S a))
    rw [← expand_main,ofReal_re]
    linarith only [hu,mul_nonneg hw (square_nn S a)]

private lemma distribution (h : Frame r b X z P T C L) (g : Good b T L S) (a : ℝ → ℂ) :
    Approx (Icc X (b*X)) (amplitude S a) z (Real.log b * square S a)
      (8/T * #S * square S a) := by
  intro d hd hd'
  have ht : 0 < T := by linarith [h.scale]
  have hz := h.pos
  have hd₀ : 0 < (d:ℝ) := by positivity
  have hd₁ : X/(z:ℝ)^2 ≤ X/(d:ℝ) := by
    apply div_le_div_of_nonneg_left (by positivity) hd₀
    exact_mod_cast hd'
  rw [← Real.norm_eq_abs,← norm_real,ofReal_sub,expand_main,expand_mult]
  refine gram_err (by positivity) S a (fun t =>
    (d:ℂ) * ∑ n ∈ Icc X (b*X), hit d n * VDC.unit t n)
    (fun t => if t = 0 then (Real.log b:ℂ) else 0) ?_
  intro s hs t h₁
  obtain ⟨h₂,h₃⟩ := g s hs t h₁
  exact VDC.log_multiples hd (hz.trans h.cut.le) h.width h.size h.shifts
    (h.length.trans hd₁) h₂ ((mul_le_mul_of_nonneg_right h₃ (by positivity : 0 ≤ (P:ℝ))).trans
      (h.height.trans (mul_le_mul_of_nonneg_right hd₁ (by positivity))))

/-- Selberg mass on the ambient integers. -/
def rate (b X z : ℕ) := Real.log (b*(X:ℝ)) / H z ^ 2

def value (b X z : ℕ) (S : Finset ℝ) (a : ℝ → ℂ) (n : ℕ) :=
  amplitude S a n * root z n ^ 2 * rate b X z

def bound (b X z : ℕ) (T C K : ℝ) := Real.log (b*(X:ℝ)) / H z * (Real.log b + 8/T * K * C^3 * H z)

lemma Frame.rate_nn (h : Frame r b X z P T C L) : 0 ≤ rate b X z := by
  refine div_nonneg (Real.log_nonneg ?_) (sq_nonneg _)
  exact_mod_cast Nat.mul_pos h.width (h.pos.trans h.cut.le)

lemma Frame.val_nn (h : Frame r b X z P T C L) (S : Finset ℝ) (a : ℝ → ℂ) (n : ℕ) :
    0 ≤ value b X z S a n :=
  mul_nonneg (mul_nonneg (amplitude_nn ..) (sq_nonneg _)) h.rate_nn

lemma Frame.main (h : Frame r b X z P T C L) (g : Good b T L S) (a : ℝ → ℂ) :
    (∑ n ∈ Icc X (b*X), value b X z S a n) ≤ bound b X z T C #S * square S a := by
  have ht := h.scale
  have hw := h.width
  have hn := square_nn S a
  have h₀ := Selberg.quadratic (distribution h g a)
    (mul_nonneg (Real.log_nonneg (by exact_mod_cast hw)) hn) (by positivity) h.cost
  unfold value
  rw [← sum_mul]
  refine (mul_le_mul_of_nonneg_right h₀ h.rate_nn).trans (le_of_eq ?_)
  have hz := H_pos h.pos
  unfold rate bound
  field_simp

private lemma on_prime (h : Frame r b X z P T C L) (a : ℝ → ℂ) (S : Finset ℝ)
    {p : ℕ} (hp : p ∈ band b X) : w p * ‖test S a p‖^2 ≤ value b X z S a p := by
  obtain ⟨⟨h₁,h₂⟩,hp⟩ := mem_band.mp hp
  have hz := H_pos h.pos
  have hp' : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  simp only [w,coeff,if_pos hp,value,amplitude,rate,root_prime hp (h.cut.trans_le h₁)]
  rw [show ∀ x y z : ℝ, y ≠ 0 → x * y^2 * (z / y^2) = x * z by
    intros; field_simp, mul_comm _ (Real.log _),mul_div_assoc',div_mul_eq_mul_div]
  · gcongr
    exact_mod_cast h₂
  exact hz.ne'

def dualAt (b B X : ℕ) (t : ℝ) := if t = 0 then (↑(Real.log b):ℂ) else conj (poly B X t)

abbrev dual (b X : ℕ) := dualAt b b X

/-- Total contribution of the specified (nonzero) frequencies. -/
def score (b X : ℕ) (S : Finset ℝ) := ∑ t ∈ S, energy b X t

lemma score_nn (b X : ℕ) (S : Finset ℝ) : 0 ≤ score b X S := sum_nonneg fun _ _ => sq_nonneg _

lemma test_zero (h : 0 ∉ S) (b B X n : ℕ) :
    test (insert 0 S) (dualAt b B X) n = ↑(Real.log b) +
    ∑ t ∈ S, conj (poly B X t) * osc (t*Real.log n) := by
  rw [test,sum_insert h,show dualAt b B X 0 = ↑(Real.log b) by simp [dualAt],zero_mul,
    show osc 0 = 1 by simp [osc],mul_one]
  exact congrArg (((Real.log b):ℂ)+·) (sum_congr rfl fun i hi => by
    have : i ≠ 0 := ne_of_mem_of_not_mem hi h
    simp [dualAt,this])

lemma square_dual (h : 0 ∉ S) (b B X : ℕ) :
    square (insert 0 S) (dualAt b B X) = (Real.log b)^2 + score B X S := by
  rw [square,sum_insert h,show dualAt b B X 0 = ↑(Real.log b) by simp [dualAt],
    norm_real,Real.norm_eq_abs,sq_abs]
  exact congrArg ((Real.log b)^2+·) (sum_congr rfl fun i hi => by
    have : i ≠ 0 := ne_of_mem_of_not_mem hi h
    simp [dualAt,this,energy])

lemma tangent (x : ℂ) (a : ℝ) : 2*a*x.re-a^2 ≤ ‖x‖^2 := by
  nlinarith only [sq_nonneg (x.re - a), sq_nonneg x.im, normSq_eq_norm_sq x,
    Complex.normSq_apply x]

private lemma weighted_test (S : Finset ℝ) (b X : ℕ) :
    ∑ p ∈ band b X, w p * (∑ t ∈ S, conj (poly b X t)*osc (t*Real.log p)).re =
      score b X S := by
  simp only [← re_ofReal_mul, ← re_sum,mul_sum]
  rw [sum_comm]
  unfold score energy
  simp only [← normSq_eq_norm_sq]
  rw [re_sum]
  refine sum_congr rfl fun t _ => ?_
  have he : ∑ p ∈ band b X, (w p:ℂ)*(conj (poly b X t)*osc (t*Real.log p)) =
      ↑(normSq (poly b X t)) := by
    rw [← mul_conj]
    simp_rw [mul_left_comm (↑(w _):ℂ) (conj (poly b X t)),← mul_sum]
    exact mul_comm ..
  rw [he,ofReal_re]

private lemma lower {B : ℕ} (hB : B ≤ b) (h : Frame r b X z P T C L) (h₀ : 0 ∉ S) :
    4 * Real.log b * score B X S ≤
      ∑ p ∈ band b X, value b X z (insert 0 S) (dualAt b B X) p := by
  have hs : band B X ⊆ band b X := by
    intro p hp
    obtain ⟨⟨hl,hu⟩,hp⟩ := mem_band.mp hp
    exact mem_band.mpr ⟨⟨hl,hu.trans (Nat.mul_le_mul_right X hB)⟩,hp⟩
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs (fun n _ _ => h.val_nn _ _ n))
  rw [← weighted_test, mul_sum]
  refine sum_le_sum fun p hp => le_trans ?_ (on_prime h _ _ (hs hp))
  rw [test_zero h₀,mul_left_comm]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (tangent _ (2*Real.log b))) (w_nonneg _)
  rw [add_re,ofReal_re]; exact le_of_eq (by ring)

def slack (b B X z : ℕ) (S : Finset ℝ) :=
  ∑ n ∈ Icc X (b*X) with ¬n.Prime, value b X z (insert 0 S) (dualAt b B X) n

lemma Frame.slack_nn (B : ℕ) (h : Frame r b X z P T C L) (S : Finset ℝ) : 0 ≤ slack b B X z S :=
  sum_nonneg fun _ _ => h.val_nn ..

theorem Frame.duality {B : ℕ} (hB : B ≤ b) (h : Frame r b X z P T C L) (g : Good b T L (insert 0 S)) (h₀ : 0 ∉ S) :
    4 * Real.log b * score B X S + slack b B X z S ≤
      bound b X z T C (#S+1) * ((Real.log b)^2 + score B X S) := by
  refine le_trans (add_le_add (lower hB h h₀) le_rfl) ?_
  unfold slack band
  rw [sum_filter_add_sum_filter_not]
  simpa only [square_dual h₀,card_insert_of_notMem h₀,Nat.cast_add,Nat.cast_one] using
    h.main g (dualAt b B X)

lemma score_upto {B : ℕ} (hB : B ≤ b) {e : ℝ} (he : 0 ≤ e) (he₀ : e ≤ 1) (h : Frame r b X z P T C L)
    (g : Good b T L (insert 0 S)) (h₀ : 0 ∉ S) (hb : 1 < b)
    (hu : bound b X z T C (#S+1) ≤ (2+e)*Real.log b) :
    score B X S ≤ (1+2*e)*(Real.log b)^2 := by
  have hh := h.main g (dualAt b B X)
  rw [square_dual h₀,card_insert_of_notMem h₀,Nat.cast_add,Nat.cast_one] at hh
  have hd := (lower hB h h₀).trans ((sum_le_sum_of_subset_of_nonneg
    (show band b X ⊆ Icc X (b*X) from filter_subset _ _) (fun n _ _ => h.val_nn _ _ n)).trans
    (hh.trans (mul_le_mul_of_nonneg_right hu (add_nonneg (sq_nonneg _) (score_nn ..)))))
  have hl := Real.log_pos (by exact_mod_cast hb : (1:ℝ) < b)
  apply le_of_mul_le_mul_left _ (show 0 < (2-e)*Real.log b from mul_pos (by linarith) hl)
  linarith only [hd,mul_nonneg (mul_nonneg he (sub_nonneg.mpr he₀)) (pow_pos hl 3).le]

lemma score_margin {e : ℝ} (he : 0 ≤ e) (he₀ : e ≤ 1) (h : Frame r b X z P T C L)
    (g : Good b T L (insert 0 S)) (h₀ : 0 ∉ S) (hb : 1 < b)
    (hu : bound b X z T C (#S+1) ≤ (2+e)*Real.log b) :
    score b X S ≤ (1+2*e)*(Real.log b)^2 := by
  exact score_upto le_rfl he he₀ h g h₀ hb hu

private lemma off_grid (h : Frame r b X z P T C L) (hn : #S ≤ 3)
    (hg : ∀ s ∈ S, ∀ t ∈ S, |s-t| ≤ L ∧ (s ≠ t → 10000 ≤ Real.log b * |s-t|)) (a : ℝ → ℂ) :
    (∑ n ∈ Icc X (b*X), value b X z S a n) ≤ 1001/1000 * bound b X z T C #S * square S a := by
  obtain ⟨hl,hu⟩ := abs_le.mp (center_error h hn (fun s hs t ht => (hg s hs t ht).2) a)
  have ht := h.scale
  have hw := h.width
  have he := square_nn S a
  have h₁ := mul_nonneg (Real.log_nonneg (by exact_mod_cast hw : (1:ℝ) ≤ b)) he
  have h₀ := Selberg.quadratic (distribution_center h (fun s hs t ht => (hg s hs t ht).1) a)
    (by linarith) (by positivity) h.cost
  unfold value
  rw [← sum_mul]
  have hz := H_pos h.pos
  refine le_trans (b := H z * (1001/1000 * ((Real.log b + 8/T * #S * C^3 * H z)*square S a)) * rate b X z)
    (mul_le_mul_of_nonneg_right (h₀.trans ?_) h.rate_nn) (le_of_eq ?_)
  · have hc := h.cost_nn
    refine mul_le_mul_of_nonneg_left ?_ hz.le
    linarith only [hu,show 0 ≤ 8/T * #S * square S a * C^3 * H z by positivity]
  unfold rate bound
  field_simp

theorem few (h : Frame r b X z P T C L) (hn : #(insert 0 S) ≤ 3) (h₀ : 0 ∉ S)
    (hg : ∀ s ∈ insert 0 S, ∀ t ∈ insert 0 S, |s-t| ≤ L ∧ (s ≠ t → 10000 ≤ Real.log b * |s-t|))
    (hb : 1 < b) (hu : bound b X z T C #(insert 0 S) ≤ 2001/1000 * Real.log b) :
    score b X S ≤ 103/100 * (Real.log b)^2 := by
  have hh := off_grid h hn hg (dual b X)
  rw [dual,square_dual h₀] at hh
  have hd := (lower (le_refl b) h h₀).trans ((sum_le_sum_of_subset_of_nonneg
    (show band b X ⊆ Icc X (b*X) from filter_subset _ _) (fun n _ _ => h.val_nn _ _ n)).trans
    (hh.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 1001/1000))
      (add_nonneg (sq_nonneg _) (score_nn ..)))))
  have hl := Real.log_pos (by exact_mod_cast hb : (1:ℝ) < b)
  apply le_of_mul_le_mul_left _ hl
  linarith only [hd,pow_pos hl 3]

end Sparse
end Erdos972.Spectral
