import Submission.Free
import Submission.Alloc
import Submission.Arc
import Submission.Pay

/-! Combining the free and interaction terms. -/
noncomputable section
namespace E821.Band
open Finset
open scoped ComplexConjugate BigOperators Classical
variable (b : Band) {ι : Type} [Fintype ι] [DecidableEq ι]

private lemma goodCS (A : Finset ι) (l : ℕ) {Y : ℝ} (hY : 0 < Y)
    (hmin : ∀ p ∈ b.P, Y ≤ (p:ℝ)) (a c : b.Labels ι → ℂ)
    (ha : ∀ s, ¬ b.generic l s → a s = 0) (hc : ∀ s, ¬ b.generic l s → c s = 0) :
    let p := b.labels ι
    p.r (fun s => p.r fun z => |b.join l A s z - b.link A s z| * ‖a s‖ * ‖c z‖) ≤
      (Fintype.card ι:ℝ)^2 / Y * Real.sqrt (p.ms a * p.ms c) := by
  intro p
  let W (s z : b.Labels ι) := p.w s * p.w z * (if b.allowed s z A then 0 else b.link A s z)
  let D := (Fintype.card ι:ℝ)^2/Y
  have Wn (s z) : 0 ≤ W s z := mul_nonneg (mul_nonneg (p.pos s) (p.pos z)) (by split; exact le_rfl; exact b.link_nn _ _ _)
  have H (f : b.Labels ι → ℂ) (hf : ∀ s, ¬ b.generic l s → f s = 0) :
      ∑ s, ∑ z, W s z * ‖f s‖ ^ 2 ≤ D * p.ms f := by
    rw [Law.ms, Law.r, mul_sum]
    refine sum_le_sum fun s _ => ?_
    by_cases hs : b.generic l s
    · have hh (z) : W s z * ‖f s‖ ^ 2 = p.w s *
          (p.w z * (if b.allowed s z A then 0 else b.link A s z)) * ‖f s‖ ^ 2 := by
        simp only [W, mul_assoc]
      simp_rw [hh]
      rw [← sum_mul, ← mul_sum]
      have he := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Links.collision_le b s A hY hmin hs.1) (p.pos s)) (sq_nonneg ‖f s‖)
      simpa only [D, Law.r, mul_left_comm, mul_comm, mul_assoc] using he
    · simp [hf s hs]
  have Hc : ∑ s, ∑ z, W s z * ‖c z‖^2 ≤ D * p.ms c := by
    rw [sum_comm]; refine le_trans (le_of_eq ?_) (H c hc)
    refine sum_congr rfl fun z _ => sum_congr rfl fun s _ => ?_; simp only [W, b.link_symm A s z]
    rw [show b.allowed s z A = b.allowed z s A from propext and_comm, mul_comm (p.w s)]
  let u (f : b.Labels ι → ℂ) (sz : b.Labels ι × b.Labels ι) := Real.sqrt (W sz.1 sz.2) * ‖f sz.1‖
  have hw (s z) : Real.sqrt (W s z) ^ 2 = W s z := Real.sq_sqrt (Wn s z)
  have h := sum_mul_sq_le_sq_mul_sq univ (u a) (fun z => Real.sqrt (W z.1 z.2) * ‖c z.2‖)
  simp only [Fintype.sum_prod_type, u, mul_mul_mul_comm (Real.sqrt _) _ (Real.sqrt _),
    ← sq, mul_pow, hw] at h
  have hn := mul_nonneg (p.ms_nonneg a) (p.ms_nonneg c)
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt hn, sq ((Fintype.card ι : ℝ)^2 / Y), mul_mul_mul_comm]
  refine le_trans ?_ (h.trans (mul_le_mul (H a ha) Hc
    (sum_nonneg fun s _ => sum_nonneg fun z _ => mul_nonneg (Wn s z) (sq_nonneg _))
    (mul_nonneg (by positivity) (p.ms_nonneg a))))
  apply le_of_eq; congr 1
  simp only [Law.r, mul_sum]
  refine (sum_congr rfl fun s _ => sum_congr rfl fun z _ => ?_)
  by_cases hs : b.generic l s
  · by_cases hz : b.generic l z
    · by_cases h : b.allowed s z A <;>
        simp [W, join, cool, hs, hz, h, abs_of_nonneg (b.link_nn _ _ _), mul_assoc]
    · simp [hc z hz]
  · simp [ha s hs]

private lemma simple_expand (l m B h : ℕ) (θ t : ℝ)
    (J : Finset ι → b.Labels ι → b.Labels ι → ℝ) (a c : b.Labels ι → ℂ) :
    let p := b.labels ι
    b.applyEdges l m B h θ t J (b.simple a c) = block (ι:=ι) l m fun T I =>
      p.c fun s => p.c fun z => ↑(J (T ∪ I) s z) * b.color B h θ t T I s * (conj (a s)*c z) := by
  simp only [applyEdges, block, Law.c_ex, Law.c_sum, Law.c_mul _ ((-1:ℂ)^_),
    simple, sum_mul, mul_assoc, color, amp]

private lemma simple_un (l m B h : ℕ) (θ t : ℝ) (a c : b.Labels ι → ℂ) :
    b.applyEdges l m B h θ t b.link (b.simple a c) =
      (b.labels ι).dot a (Tensor.step b.law (b.charM h θ t) (b.charL B θ) l m c) := by
  rw [simple_expand]
  simp only [Law.dot, Tensor.step, block, mul_expect, mul_sum, Law.c_ex, Law.c_sum, color_eq]
  refine expect_congr rfl fun T _ => expect_congr rfl fun U _ => sum_congr rfl fun I _ => ?_
  rw [← Law.c_mul]
  refine congrArg (b.labels ι).c (funext fun s => ?_)
  change _ = _ * (_ * (b.labels ι).P _ _ _)
  rw [← Links.c_link]
  simp only [← Law.c_mul]
  exact congrArg (b.labels ι).c (funext fun z => by ring)

lemma color_bd {B n d : ℕ} (hok : b.RangeOK B n d) (h : ℕ) (θ t : ℝ)
    (T I : Finset ι) (s : b.Labels ι) : ‖b.color B h θ t T I s‖ ≤ 2 := by
  rw [color_eq, norm_mul, charM, norm_mul, norm_e, norm_e, mul_one, one_mul, charL]
  split
  · norm_num
  exact filtFT_rad hok.big (b.prod_min hok (nonempty_iff_ne_empty.mpr (by assumption)) s) _

lemma simple_diff (l m B h n d : ℕ) (θ t : ℝ) (a c : b.Labels ι → ℂ)
    (ha : ∀ s, ¬ b.generic l s → a s = 0) (hc : ∀ s, ¬ b.generic l s → c s = 0)
    (hlm : l+m ≤ Fintype.card ι) (hok : b.RangeOK B n d) :
    let p := b.labels ι
    ‖b.applyEdges l m B h θ t (b.join l) (b.simple a c) -
      b.applyEdges l m B h θ t b.link (b.simple a c)‖ ≤
      2^m * (2*((Fintype.card ι:ℝ)^2 / B^201)) * Real.sqrt (p.ms a * p.ms c) := by
  intro p
  rw [simple_expand, simple_expand, block, block]
  simp only [← expect_sub_distrib, ← sum_sub_distrib, ← mul_sub, ← Law.c_sub]
  refine (RCLike.norm_expect_le (K:=ℝ)).trans (expect_le (slots_ne ι (by omega)) fun T hT => ?_)
  refine (RCLike.norm_expect_le (K:=ℝ)).trans (expect_le (avoid_ne T (m:=m)
    (by rwa [mem_slots.mp hT])) fun U hU => ?_)
  rw [mul_assoc ((2:ℝ)^m), ← (mem_avoid.mp hU).2, ← Nat.cast_ofNat (R:=ℝ) (n:=2), ← Nat.cast_pow,
      ← card_powerset, ← nsmul_eq_mul, ← sum_const]
  refine (norm_sum_le _ _).trans (sum_le_sum fun I _ => ?_)
  rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, mul_assoc]
  have hB : 0 < B := lt_of_lt_of_le (by decide) hok.big
  have hy (p) (hp : p ∈ b.P) : (B:ℝ)^201 ≤ (p:ℝ) := by exact_mod_cast hok.hmin p hp
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (b.goodCS (T∪I) l (by positivity) hy a c ha hc) zero_le_two)
  rw [← Law.r_mul]
  refine (Law.norm_c _ _).trans (Law.mono _ fun s => ?_)
  rw [← Law.r_mul]
  refine (Law.norm_c _ _).trans (Law.mono _ fun z => ?_)
  rw [← sub_mul, ← sub_mul, ← Complex.ofReal_sub, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    norm_mul, RCLike.norm_conj]
  calc
    _ ≤ |b.join l (T∪I) s z - b.link (T∪I) s z| * 2 * (‖a s‖ * ‖c z‖) := by
      gcongr; exact b.color_bd hok h θ t T I s
    _ = _ := by ring

def unpinBound (l m B n d N : ℕ) : ℝ :=
    2^m * (2*((N:ℝ)^2 / B^201)) + Real.sqrt (stepLoss B n d N l m)
lemma simple_bound (l m B h n d : ℕ) (θ t : ℝ) (a c : b.Labels ι → ℂ)
    (ha : ∀ s, ¬ b.generic l s → a s = 0) (hc : ∀ s, ¬ b.generic l s → c s = 0)
    (hl : 0 < l) (hm : 0 < m) (hlm : l+m ≤ Fintype.card ι) (hd : l+m ≤ d)
    (hok : b.RangeOK B n d) (hh : 0 < h) (hhB : h ≤ B) :
    let p := b.labels ι
    ‖b.applyEdges l m B h θ t (b.join l) (b.simple a c)‖^2 ≤
      unpinBound l m B n d (Fintype.card ι)^2 * p.ms a * p.ms c := by
  intro p
  let N := Fintype.card ι
  have hx := p.ms_nonneg a
  have hy := p.ms_nonneg c
  rw [mul_assoc, ← Real.sq_sqrt (mul_nonneg hx hy), ← mul_pow]
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  unfold unpinBound
  rw [add_mul]
  refine (norm_le_norm_sub_add _ _).trans (add_le_add
    (b.simple_diff l m B h n d θ t a c ha hc hlm hok) ?_)
  rw [simple_un]
  have h0 : 0 ≤ stepLoss B n d (Fintype.card ι) l m := by unfold stepLoss thetaErr; positivity
  rw [← Real.sqrt_mul h0]
  apply Real.le_sqrt_of_sq_le
  rw [mul_left_comm]
  exact (p.dot_cs _ _).trans (mul_le_mul_of_nonneg_left
    (b.step_bound hok hh hhB θ t hl hm hlm (by omega) (by omega) c) hx)

lemma incident (l m B h : ℕ) (θ t : ℝ) (f g : b.Labels ι → b.Res → ℂ)
    (v K u u' : ℝ) (hK : 1 ≤ K) (hB : 1 ≤ B) (hv : 1 ≤ v) (hv' : v ≤ 2)
    (hu : 1/2 ≤ u) (hu' : 1/2 ≤ u') (huu : v^2 ≤ u*u') :
    ‖b.applyEdges l m B h θ t (b.join l) (b.paired l f g) -
      b.applyEdges l m B h θ t (b.join l) (b.loose l f g)‖ ≤
      b.alloc false l m B h v K u f + b.alloc true l m B h v K u' g := by
  unfold alloc
  conv_rhs => rhs; rw [Law.r_comm]
  unfold applyEdges block
  simp only [← Law.r_add, ← expect_add_distrib, ← sum_add_distrib, ← Law.c_sub,
    ← expect_sub_distrib, ← sum_sub_distrib, ← mul_sub]
  refine (Law.norm_c _ _).trans (Law.mono _ fun s => ?_)
  refine (Law.norm_c _ _).trans (Law.mono _ fun z => ?_)
  refine (RCLike.norm_expect_le (K:=ℝ)).trans (expect_le_expect fun T _ => ?_)
  refine (RCLike.norm_expect_le (K:=ℝ)).trans (expect_le_expect fun U _ => ?_)
  refine (norm_sum_le _ _).trans (sum_le_sum fun I _ => ?_)
  unfold share
  rw [b.join_symm l (T ∪ I) z s]
  by_cases hh : b.cool l (T ∪ I) s z
  · simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (b.join_nn _ _ _ _), send,
      Bool.false_eq_true, if_false, if_true, ← mul_add, mul_assoc (b.join _ _ _ _),
      ← sum_add_distrib, mul_sum]
    refine (norm_sum_le _ _).trans (sum_le_sum fun w _ => ?_)
    simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (b.join_nn _ _ _ _), amp, norm_e,
      wave, mul_one]
    apply mul_le_mul_of_nonneg_left _ (b.join_nn _ _ _ _)
    rw [mul_left_comm ((4:ℝ)^_)]
    have hk : 1 ≤ fee B K I := by
      unfold fee; split; exact hK; exact one_le_pow₀ (by exact_mod_cast hB)
    exact mul_le_mul_of_nonneg_left
      (b.pair_payment hh (b.move h T I s w) (f s) (g z) hk hv hv' hu hu' huu) (norm_nonneg _)
  · simp [join, hh]

def residueBound (L J K : ℝ) (l m B n d N : ℕ) : ℝ := 2 * Real.exp (10*L) *
    (billBound l m B d N J K + unpinBound l m B n d N)

theorem crt_bound (l m B h n d D : ℕ) (θ t J K : ℝ)
    (hD : ∀ (s : b.Labels ι) (T I : Finset ι) (w : ℕ), w ∈ b.shifts B I s → b.move h T I s w < D)
    (hJ : 1 ≤ J) (hK : 1 ≤ K)
    (hl : 0 < l) (hm : 0 < m) (hc : l + m ≤ Fintype.card ι) (hd : l + m ≤ d) (hh : 0 < h)
    (hhB : h ≤ B) (hok : b.RangeOK B n d)
    (f g : b.Labels ι → b.Res → ℂ) {u v : ℝ}
    (hu : 1/2 ≤ u) (hu' : u ≤ 2) (hv : 1/2 ≤ v) (hv' : v ≤ 2)
    (hN : 1 ≤ 2 * u ^ Fintype.card ι) (hN' : 1 ≤ 2 * v ^ Fintype.card ι)
    (huv : (1+1/J)^2 ≤ u*v) :
    ‖b.crtTest l m B h D θ t f g‖ ≤ residueBound b.L J K l m B n d (Fintype.card ι) *
      (b.energy u f + b.energy v g) := by
  have hj := zero_lt_one.trans_le hJ
  have h1 : 1 ≤ 1+1/J := by simp [hj.le]
  have h2 : 1+1/J ≤ 2 := by linarith [(div_le_one hj).mpr hJ]
  have hfree := b.loose_bound l m B h θ t f g
    (C:=unpinBound l m B n d (Fintype.card ι)) (by unfold unpinBound; positivity)
    hu hu' hv hv' ((one_le_pow₀ h1 (n:=2)).trans huv) hN hN'
    (fun y a c ha hb => b.simple_bound l m B h n d y t a c ha hb hl hm hc hd hok hh hhB)
  rw [crtTest_pair _ _ _ _ _ _ _ _ _ _ hD, norm_mul, norm_pow, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg b.Lpos.le, residueBound, mul_add (2 * Real.exp (10*b.L)) (billBound l m B d (Fintype.card ι) J K), add_mul]
  refine le_trans (mul_le_mul_of_nonneg_left (norm_le_norm_sub_add _ (b.applyEdges l m B h θ t (b.join l) (b.loose l f g))) (by have := b.Lpos; positivity)) ?_
  rw [mul_add]
  refine add_le_add ?_ hfree
  refine (mul_le_mul_of_nonneg_left (b.incident l m B h θ t f g _ K u v hK
    (by have := hok.big; omega) h1 h2 hu hv huv) (pow_nonneg b.Lpos.le _)).trans ?_
  rw [mul_add, mul_add]
  exact add_le_add (b.alloc_bound false l m B h n d J K u f hJ hK hu hu' hN hl hc hd hh hhB hok)
    (b.alloc_bound true l m B h n d J K v g hJ hK hv hv' hN' hl hc hd hh hhB hok)
end E821.Band
