import Submission.Stage
import Submission.AmbPacketFourier

/-! # Extracting a packet from a near-linear ambiguity assignment

Instead of averaging and then interpolating, synthesize a short Fourier sum on
ℝ. Its Lipschitz cost is at most quadratic in the window size. Dual Parseval
controls the cost of clipping this sum to a bounded envelope.
-/

noncomputable section
open Filter Finset
namespace E773
namespace AmbPacket
open Minimize

variable {n m J r : ℕ} {g : Fn} {B T : ℝ}

/-! ## A bounded Lipschitz truncation -/

private def clip (T : ℝ) (z : ℂ) : ℂ := T * z / ((T + ‖z‖ : ℝ) : ℂ)

private lemma clip_eq (hT : 0 < T) (z : ℂ) :
    ((T + ‖z‖ : ℝ) : ℂ) * clip T z = T * z :=
  mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (by positivity))

private lemma clip_le (hT : 0 < T) (z : ℂ) : ‖clip T z‖ ≤ T := by
  have he := congrArg norm (clip_eq hT z)
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_pos (by positivity), abs_of_pos hT] at he
  apply le_of_mul_le_mul_left _ (show 0 < T + ‖z‖ by positivity)
  rw [he]; nlinarith

private lemma clip_err (hT : 0 < T) (z : ℂ) : T * ‖z - clip T z‖ ≤ ‖z‖^2 := by
  have he : ((T + ‖z‖ : ℝ) : ℂ) * (z - clip T z) = (‖z‖:ℂ) * z := by
    rw [mul_sub, clip_eq hT, Complex.ofReal_add]; ring
  calc
    _ ≤ (T + ‖z‖) * ‖z - clip T z‖ := by gcongr; simp
    _ = _ := by
      have h := congrArg norm he
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_of_pos (by positivity), abs_norm, ← sq] at h
      exact h

private lemma clip_lip (hT : 0 < T) (z w : ℂ) : ‖clip T z - clip T w‖ ≤ 2 * ‖z - w‖ := by
  have he : ((T + ‖z‖ : ℝ) : ℂ) * (clip T z - clip T w) =
      T * (z-w) - ((‖z‖ - ‖w‖ : ℝ) : ℂ) * clip T w := by
    rw [mul_sub, clip_eq hT]
    have hw := clip_eq hT w
    push_cast at hw ⊢
    linear_combination -hw
  apply le_of_mul_le_mul_left _ hT
  calc
    _ ≤ (T + ‖z‖) * ‖clip T z - clip T w‖ := by gcongr; simp
    _ = ‖T * (z-w) - ((‖z‖ - ‖w‖ : ℝ) : ℂ) * clip T w‖ := by
      rw [← he, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    _ ≤ ‖(T:ℂ) * (z-w)‖ + ‖((‖z‖ - ‖w‖ : ℝ) : ℂ) * clip T w‖ := norm_sub_le _ _
    _ ≤ T * ‖z-w‖ + ‖z-w‖ * T := by
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_of_pos hT]
      exact add_le_add le_rfl (mul_le_mul (abs_norm_sub_norm_le _ _) (clip_le hT _)
        (norm_nonneg _) (norm_nonneg _))
    _ = _ := by ring

/-! ## Dual Parseval for synthesizing a short Fourier sum -/

private def sample (n : ℕ) (F : ℝ → ℂ) : Fn := fun x => F ((x:ℝ) / n)

private def synth (m J : ℕ) (c : ℕ → ℂ) (x : ℝ) : ℂ :=
  ∑ j ∈ range J, c j * e (node m j * x)

private lemma inn_synth (n m J : ℕ) (g : Fn) (c : ℕ → ℂ) :
    inn (bs n) n g (sample n (synth m J c)) =
      ∑ j ∈ range J, ft n g (node (m*n) j) * star (c j) := by
  have term (x : ℤ) (j : ℕ) : g x * star (c j * e (node m j * ((x:ℝ)/n))) =
      g x * e (-(node (m*n) j * x)) * star (c j) := by
    rw [star_mul, ← e_neg, ← mul_assoc,
      show node m j * ((x:ℝ)/n) = node (m*n) j * x by unfold node; push_cast; ring]
  simp only [inn, sample, synth, Complex.ofReal_natCast, star_sum, mul_sum, term]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [ft, mul_assoc (n:ℂ)⁻¹, sum_mul, mul_sum]

private lemma synth_norm (hn : 0 < n) (hm : 5 ≤ m) (hJ : J ≤ m*n) (c : ℕ → ℂ) :
    normSq (bs n) n (sample n (synth m J c)) ≤ (m:ℝ) * ∑ j ∈ range J, ‖c j‖^2 := by
  let q := sample n (synth m J c)
  rcases (normSq_nat_nonneg (bs n) n q).eq_or_lt with hq | hq
  · rw [← hq]; positivity
  apply le_of_mul_le_mul_left _ hq
  calc
    _ = ‖inn (bs n) n q q‖^2 := by
      rw [inn_self, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq, sq]
    _ ≤ (∑ j ∈ range J, ‖ft n q (node (m*n) j)‖ * ‖c j‖)^2 := by
      rw [show inn (bs n) n q q = _ from inn_synth n m J q c]
      refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans ?_) _
      simp only [norm_mul, norm_star, le_refl]
    _ ≤ (∑ j ∈ range J, ‖ft n q (node (m*n) j)‖^2) * ∑ j ∈ range J, ‖c j‖^2 :=
      sum_mul_sq_le_sq_mul_sq _ _ _
    _ ≤ (∑ j ∈ range (m*n), ‖ft n q (node (m*n) j)‖^2) * ∑ j ∈ range J, ‖c j‖^2 :=
      mul_le_mul_of_nonneg_right
        (sum_le_sum_of_subset_of_nonneg (range_mono hJ) fun _ _ _ => sq_nonneg _)
        (sum_nonneg fun _ _ => sq_nonneg _)
    _ = _ := by rw [ft_parseval hn hm, mul_assoc, mul_left_comm]

private lemma clip_cost (hb : Bounded B g) (hB : 0 < B) (hm : 5 ≤ m) (n : ℕ) (q : Fn) :
    (2*(m:ℝ)) * ‖inn (bs n) n g q - inn (bs n) n g (fun x => clip (2*m*B) (q x))‖ ≤
      normSq (bs n) n q := by
  have hm' : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  rw [inn, inn, ← mul_sub, ← sum_sub_distrib, norm_mul, norm_inv, Complex.ofReal_natCast,
    Complex.norm_natCast, normSq, mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [← mul_sub, ← star_sub, norm_mul, norm_star, ← mul_assoc]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hb x) (by positivity))
    (norm_nonneg _)).trans (clip_err (by positivity) _)

private def envelope (n m J : ℕ) (B : ℝ) (g : Fn) (x : ℝ) : ℂ :=
  clip (2*m*B) (synth m J (fun j => ft n g (node (m*n) j)) x)

/-- The unclipped pairing equals the mass. The clipping cost is at most half
of it, since the squared norm of the synthesis costs only a factor `m`. -/
private lemma corr (hn : 0 < n) (hm : 5 ≤ m) (hJ : J ≤ m*n)
    (hb : Bounded B g) (hB : 0 < B) :
    (∑ j ∈ range J, ‖ft n g (node (m*n) j)‖^2) ≤
      2 * ‖inn (bs n) n g (sample n (envelope n m J B g))‖ := by
  let c j := ft n g (node (m*n) j)
  let q := sample n (synth m J c)
  let v := sample n (envelope n m J B g)
  let M := ∑ j ∈ range J, ‖c j‖^2
  have he : ‖inn (bs n) n g q‖ = M := by
    have hc : inn (bs n) n g q = (M:ℂ) := by
      rw [show inn (bs n) n g q = _ from inn_synth n m J g c]
      simp only [M, c, Complex.ofReal_sum, sq_cast]
    rw [hc, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by dsimp [M]; positivity)]
  have herr : 2 * ‖inn (bs n) n g q - inn (bs n) n g v‖ ≤ M := by
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < m by exact_mod_cast (show 0 < m by omega))
    rw [← mul_assoc, mul_comm (m:ℝ)]
    exact (clip_cost hb hB hm n q).trans (synth_norm hn hm hJ c)
  change M ≤ 2 * ‖inn (bs n) n g v‖
  linarith only [he, herr, norm_sub_norm_le (inn (bs n) n g q) (inn (bs n) n g v)]

/-! ## The Lipschitz cost of the synthesis -/

private lemma ft_le (hn : 0 < n) (hb : Bounded B g) (u : ℝ) : ‖ft n g u‖ ≤ 3 * B := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  rw [ft, norm_mul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ hn']
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ bs n, B := sum_le_sum fun x _ => by rw [norm_mul, norm_e, mul_one]; exact hb x
    _ ≤ (3*(n:ℝ))*B := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_bs_le hn) hb.nonneg
    _ = _ := by ring

private lemma synth_lip (hm : 5 ≤ m) (J : ℕ) (hB : 0 < B) {c : ℕ → ℂ}
    (hc : ∀ j, ‖c j‖ ≤ 3 * B) (x y : ℝ) :
    ‖synth m J c x - synth m J c y‖ ≤ 6 * Real.pi * B * (J:ℝ)^2 * |x-y| := by
  rw [synth, synth, ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ range J, (3*B) * (2*Real.pi*((J:ℝ)*|x-y|)) := by
      refine sum_le_sum fun j hj => ?_
      rw [← mul_sub, norm_mul]
      refine mul_le_mul (hc j) ((norm_e_sub_le _ _).trans ?_) (norm_nonneg _) (by positivity)
      rw [← mul_sub, abs_mul, abs_of_nonneg (show 0 ≤ node m j by unfold node; positivity)]
      have hle : node m j ≤ J := (div_le_self (Nat.cast_nonneg j)
        (show (1:ℝ) ≤ m by exact_mod_cast (show 1 ≤ m by omega))).trans
          (Nat.cast_le.mpr (mem_range.mp hj).le)
      gcongr
    _ = _ := by rw [sum_const, nsmul_eq_mul, card_range]; ring

private def budget (m : ℕ) (B : ℝ) : ℝ := 1 + 2*m*B + 12*Real.pi*B*(4*m)^2

/-- Remodulate the clipped synthesis of the spectral window. -/
private lemma mass_packet (hn : 0 < n) (hm : 5 ≤ m) (hr : 0 < r) (hsize : 4*r^13 ≤ n)
    (hb : Bounded B g) (hB : 0 < B) (a t : ℝ) :
    ∃ p, Packet r n 30 (budget m B) p ∧
      mass n (m*n) (4*m*r^13) (peel g a) t ≤ 2 * ‖inn (bs n) n g p‖ := by
  let J := 4*m*r^13
  have hJ : J ≤ m*n := by dsimp [J]; rw [mul_comm 4, mul_assoc]; exact Nat.mul_le_mul_left _ hsize
  let v : Fn := fun x => peel g a x * e (-(t*x))
  have hv : Bounded B v := by
    intro x
    dsimp [v]; rw [norm_mul, norm_e, mul_one]; exact peel_bdd hb _ x
  let F := envelope n m J B v
  let p := cut n (fun x => e (a/2 * (x:ℝ)^2 + t*x) * F ((x:ℝ)/n))
  have hm' : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have h0 : 0 < 2 * (m:ℝ) * B := by positivity
  have h1 : 0 ≤ 12 * Real.pi * B * (4*(m:ℝ))^2 := by positivity
  refine ⟨p, ⟨by unfold budget; linarith, a/2, t, F, ?_, ?_, rfl⟩, ?_⟩
  · intro x
    exact (clip_le h0 _).trans (by unfold budget; linarith)
  · intro x y
    refine (clip_lip h0 _ _).trans ((mul_le_mul_of_nonneg_left
      (synth_lip hm J hB (fun j => ft_le hn hv (node (m*n) j)) x y)
        (by norm_num : (0:ℝ) ≤ 2)).trans ?_)
    calc
      _ = 12 * Real.pi * B * (4*(m:ℝ))^2 * (r:ℝ)^26 * |x-y| := by dsimp [J]; push_cast; ring
      _ ≤ _ := by
        have hs : 12 * Real.pi * B * (4*(m:ℝ))^2 ≤ budget m B := by unfold budget; linarith
        have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
        exact mul_le_mul_of_nonneg_right (mul_le_mul hs (pow_le_pow_right₀ hr' (by decide))
          (by positivity) (h1.trans hs)) (abs_nonneg _)
  · have hft (j : ℕ) : ft n (peel g a) (t + node (m*n) j) = ft n v (node (m*n) j) := by
      rw [ft, ft]
      refine congrArg (_ * ·) (sum_congr rfl fun x _ => ?_)
      dsimp [v]; rw [mul_assoc, ← e_add]; congr 2; ring
    have hpair : inn (bs n) n g p = inn (bs n) n v (sample n F) := by
      dsimp only [p]
      rw [inn_cut_right, inn, inn]
      refine congrArg (_ * ·) (sum_congr rfl fun x _ => ?_)
      simp only [sample, v, peel, e_add, e_neg, star_mul]
      ring
    rw [hpair, mass]
    simp_rw [hft]
    exact corr hn hm hJ hv hB

/-! ## Passage to the scale -/

private lemma width [Scale] {c K : ℕ → ℝ} (hc : val c ≪ₛ rH^12 / nH) (hK : Mild (val K)) :
    ∀ᶠ i in U, |c i| + |K i| / N i ≤ ((R i ^ 13 : ℕ) : ℝ) / N i := by
  have hpow : 1 ≤ rH^12 := one_le_pow₀ rH_gt_one.le
  have hw : |val c| + |val K| / nH ≪ₛ rH^12 / nH :=
    hc.abs.add ((hK.abs.sle.trans (SLe.of_le zero_le_one hpow)).div_right nH)
  obtain ⟨k, hk, h⟩ := hw
  have hw' := (le_abs_self _).trans (h.trans (mul_le_mul_of_nonneg_right hk.lt_rH.le (abs_nonneg _)))
  rw [abs_of_nonneg (div_nonneg (zero_le_one.trans hpow) nH_pos.le), ← mul_div_assoc,
    ← pow_succ'] at hw'
  simpa only [Function.comp_apply, Nat.cast_pow, ← abs_eq_max_neg] using vle.mp hw'

private lemma long_enough [Scale] : ∀ᶠ i in U, 4 * R i ^ 13 ≤ N i := by
  filter_upwards [R_atTop 4] with i hi
  calc
    4 * R i ^ 13 ≤ R i * R i ^ 13 := Nat.mul_le_mul_right _ hi
    _ = R i ^ 14 := (pow_succ' _ _).symm
    _ ≤ R i ^ (2*D) := Nat.pow_le_pow_right (by omega) (by have := D_big; omega)
    _ = N i := pow_mul _ _ _

end AmbPacket

open AmbPacket in
/-- A dense set of large ambiguity coefficients on a near-linear assignment
forces non-tiny correlation with one packet of bandwidth `R^30`. -/
theorem detect_from_line [Scale] {f : Fam} (hf : Bdd f) {F : TF} (h : NearAmb f F)
    (hl : Lin (rH^12/nH) bN F) : Detect 30 f := by
  obtain ⟨hsupp, b, hb, hb'⟩ := hf
  obtain ⟨S, K, hd, hK, hs⟩ := h
  obtain ⟨γ, c, A, hc, hA, ha⟩ := hl
  let B i := |b i| + 1
  have hB : Mild (val B) := by
    rw [show val B = |val b| + 1 by to_ev; exact .of_forall fun _ => rfl]
    exact hb.abs.add mild_one
  have hπ := (mild_num 12).mul (mild_const Real.pi)
  have hmesh : Mild (5 + 12 * rc Real.pi * |val K| * val B^2) :=
    (mild_num 5).add ((hπ.mul hK.abs).mul (hB.pow 2))
  obtain ⟨m, hm, hm'⟩ := mild_majorant hmesh
  have hme : ∀ᶠ i in U, 5 + 12 * Real.pi * |K i| * B i ^ 2 ≤ (m i : ℝ) := by
    simpa only [Function.comp_apply, Pi.natCast_apply, Nat.cast_ofNat, ← abs_eq_max_neg]
      using vle.mp ((le_abs_self _).trans hm')
  have hev : ∀ᶠ i in U, ∃ p : Fn, Packet (R i) (N i) 30 (budget (m i) (B i)) p ∧
      ((S i).card:ℝ) ≤ ((2*|K i|)^2 * (A i).card * (6 * B i ^ 2)) *
        (‖Minimize.inn (bs (N i)) (N i) (f i) p‖ * N i) := by
    filter_upwards [hsupp, hb', hs, ha, R_pos, N_pos, width hc hK, long_enough, hme]
      with i hgi hbi hsi hai hr hn hwi hlen hmi
    have h0 : 0 < B i := by dsimp [B]; positivity
    have hbi' : Bounded (B i) (f i) :=
      hbi.mono ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))
    have hm5 : 5 ≤ m i := by
      have hq : (5:ℝ) ≤ m i := (le_add_of_nonneg_right (by positivity)).trans hmi
      exact_mod_cast hq
    obtain ⟨a, t, ht⟩ := mass_of_line (γ := γ i) hn hm5 (pow_pos hr 13) hgi hbi'
      ((le_add_of_nonneg_left (by norm_num)).trans hmi) hwi hsi hai
    obtain ⟨p, hp, he⟩ := mass_packet hn hm5 hr hlen hbi' h0 a t
    refine ⟨p, hp, ht.trans ?_⟩
    calc
      _ ≤ (2 * |K i|)^2 * (A i).card * ((N i:ℝ) * (3 * B i ^ 2) *
          (2 * ‖Minimize.inn (bs (N i)) (N i) (f i) p‖)) := by gcongr
      _ = _ := by ring
  obtain ⟨p, hp⟩ := ev_ex.mp hev
  refine ⟨p, ⟨fun i => budget (m i) (B i), ?_, hp.mono fun _ h => h.1⟩, ?_⟩
  · change Mild (1 + 2*vn m*val B + 12*rc Real.pi*val B*(4*vn m)^2)
    exact (mild_one.add (((mild_num 2).mul hm).mul hB)).add
      ((hπ.mul hB).mul (((mild_num 4).mul hm).pow 2))
  · have hmul : Mild ((2*|val K|)^2 * sz A * (6 * val B ^ 2)) :=
      ((((mild_num 2).mul hK.abs).pow 2).mul hA).mul ((mild_num 6).mul (hB.pow 2))
    have hcard : sz S ≤ ((2*|val K|)^2 * sz A * (6 * val B ^ 2)) * (vc (pair f p) * nH) := by
      to_ev
      exact hp.mono fun _ h => h.2
    have hlarge := hd.trans (SLe.intro hmul (sz_nonneg _) hcard)
    have hinv : (1:H) ≪ₛ vc (pair f p) := by
      simpa only [div_self nH_pos.ne', mul_div_cancel_right₀ _ nH_pos.ne'] using hlarge.div_right nH
    exact hinv.not_tiny not_tiny_one

end E773
