import Submission.Proof.Near3.Global
import Submission.Proof.Near3.Euler

/-! Renewal and factorial estimates for the normalized global linear-sieve gaps. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

noncomputable section
namespace LSGlob
open MeasureTheory intervalIntegral Set Filter
open scoped Topology

def gap (s : ℝ) := s*(F s-f s)
lemma cont_gap : Continuous gap := continuous_id.mul (cont_F.sub cont_f)
private lemma primD {g : ℝ→ℝ} (hg : Continuous g) (a x : ℝ) :
    HasDerivAt (fun t => ∫v in a..t, g v) (g x) x :=
  integral_hasDerivAt_right (hg.intervalIntegrable ..) (hg.stronglyMeasurableAtFilter ..) hg.continuousAt

lemma dde_deriv {s:ℝ} (hs : 2 < s) :
    HasDerivAt (fun t => t*F t) (f (s-1)) s ∧ HasDerivAt (fun t => t*f t) (F (s-1)) s := by
  have h {g : ℝ→ℝ} (hg : Continuous g) : HasDerivAt (fun t:ℝ => ∫x in (1:ℝ)..t-1, g x) (g (s-1)) s := by
    simpa [Function.comp_def] using (primD hg 1 (s-1)).comp s ((hasDerivAt_id s).sub_const 1)
  constructor
  · apply ((h cont_f).const_add 2).congr_of_eventuallyEq; filter_upwards [Ioi_mem_nhds hs] with t ht using (dde ht.le).2
  · apply (h cont_F).congr_of_eventuallyEq; filter_upwards [Ioi_mem_nhds hs] with t ht using (dde ht.le).1
lemma gap_deriv {s:ℝ} (hs : 2 < s) : HasDerivAt gap (f (s-1)-F (s-1)) s := by
  have ⟨h,h'⟩ := dde_deriv hs
  change HasDerivAt (fun t => t*(F t-f t)) _ s
  simpa only [mul_sub,Pi.sub_def] using h.sub h'
private lemma gap_base {s:ℝ} (hs : 1≤ s) (hs' : s≤2) : gap s = 2 := by
  obtain ⟨h1,h2⟩ := base (s:=s) (by linarith) hs'; rw [gap,h1,sub_zero,h2]

lemma renewal {s:ℝ} (hs : 2≤ s) : (s-1)*gap s = ∫v in s-1..s,gap v := by
  let P t := ∫v in (1:ℝ)..t, gap v
  let E (t:ℝ) := (t-1)*gap t - (P t-P (t-1))
  have hPc : Continuous P := (differentiable_integral_of_continuous cont_gap).continuous
  have hc : Continuous E := ((continuous_id.sub continuous_const).mul cont_gap).sub (hPc.sub (hPc.comp (continuous_id.sub continuous_const)))
  have h2 : E 2=0 := by
    dsimp only [E,P]; norm_num only [(by norm_num : (2:ℝ)-1=1),one_mul,integral_same,sub_zero]
    rw [gap_base (by norm_num) le_rfl,intervalIntegral.integral_congr (g := fun _ => (2:ℝ)) (fun v hv => by
      rw [uIcc_of_le (by norm_num : (1:ℝ) ≤ 2)] at hv; exact gap_base hv.1 hv.2)]; norm_num
  have hder (t:ℝ) (ht : t∈Ioo 2 s) : HasDerivAt E 0 t := by
    have hpd : HasDerivAt P (gap t) t := primD cont_gap _ _
    have hpd' : HasDerivAt (fun t => P (t-1)) (gap (t-1)) t := by
      simpa only [P,Function.comp_def,mul_one,id_eq] using (primD cont_gap 1 (t-1)).comp t ((hasDerivAt_id t).sub_const 1)
    convert (((hasDerivAt_id t).sub_const 1).mul (gap_deriv ht.1)).sub (hpd.sub hpd') using 1
    all_goals first | rfl | (dsimp [gap]; ring)
  have hE : E s = 0 := by
    rcases eq_or_lt_of_le hs with rfl|h
    · exact h2
    obtain ⟨v,_,hd⟩ := exists_hasDerivAt_eq_slope E (fun _ => 0) h hc.continuousOn hder
    rw [eq_div_iff (show s-2≠0 by linarith),h2] at hd; linarith only [hd]
  have hP : P s-P (s-1) = ∫t in s-1..s,gap t := by
    dsimp [P]; linarith only [integral_add_adjacent_intervals (cont_gap.intervalIntegrable 1 (s-1)) (cont_gap.intervalIntegrable (s-1) s) (μ:=volume)]
  exact (sub_eq_zero.mp hE).trans hP

lemma gap_le_two {s:ℝ} (hs:2≤ s) : gap s≤2 := by simpa [gap,mul_comm] using (le_div_iff₀ (by linarith : 0< s)).mp (gap_bound hs)

/-- Factorial decay, uniform on the whole half-line to the right of the indicated input. -/
theorem gap_factorial (n : ℕ) {s:ℝ} (hs : n+2 ≤ s) : gap s ≤ 2/((n+1).factorial : ℝ) := by
  induction n generalizing s with
  | zero => simpa using gap_le_two (by simpa using hs)
  | succ n ih =>
    push_cast at hs
    have h2 : 2≤ s := by linarith only [hs, Nat.cast_nonneg (α:=ℝ) n]
    have hr := renewal h2
    have hI : (∫v in s-1..s, gap v) ≤ ∫_ in s-1..s, (2:ℝ)/(n+1).factorial := by
      apply integral_mono_on (μ:=volume) (by linarith) (cont_gap.intervalIntegrable ..) (continuous_const.intervalIntegrable ..)
      intro v hv; exact ih (by linarith only [hs,hv.1])
    rw [intervalIntegral.integral_const,smul_eq_mul] at hI
    rw [←hr] at hI
    have hs0 : 0≤gap s := mul_nonneg (by linarith) (sub_nonneg.mpr (ordered (by linarith : 1/2≤ s)).le)
    have hden := Nat.factorial_pos (n+1)
    have hfac : 0<((n+1).factorial:ℝ) := by exact_mod_cast hden
    rw [Nat.factorial_succ,Nat.cast_mul]; push_cast
    apply (le_div_iff₀ (mul_pos (by positivity) hfac)).mpr
    have := (le_div_iff₀ hfac).mp (show (s-1)*gap s≤2/(n+1).factorial by linarith only [hI])
    nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (show (n:ℝ)+1+1≤ s-1 by linarith) hs0) hfac.le,this]

lemma gap_tendsto : Tendsto gap atTop (𝓝 0) := by
  apply squeeze_zero' (g:=fun s:ℝ => 2 / (s-1))
  · filter_upwards [eventually_ge_atTop (2:ℝ)] with s hs; exact mul_nonneg (by linarith) (sub_nonneg.mpr (ordered (by linarith : 1/2≤ s)).le)
  · filter_upwards [eventually_ge_atTop (3:ℝ)] with s hs
    have hh := integral_mono_on (μ:=volume) (f:=gap) (g:=fun _ => (2:ℝ)) (show s-1≤ s by linarith) (cont_gap.intervalIntegrable ..) (continuous_const.intervalIntegrable ..)
      (fun t ht => gap_le_two (by linarith only [hs,ht.1]))
    rw [←renewal (by linarith),intervalIntegral.integral_const, smul_eq_mul] at hh
    apply (le_div_iff₀ (show 0< s-1 by linarith)).mpr; linarith
  · exact (tendsto_atTop_add_const_right atTop (-1:ℝ) tendsto_id).const_div_atTop 2

/-- Positive tail identities on the stable region, in unnormalized `f,F` units. -/
theorem centered_tail {s : ℝ} (hs:2≤ s) :
    s*(F s-constant) = ∫t in Ioi (s-1), constant - f t ∧
    s*(constant-f s) = ∫t in Ioi (s-1), F t - constant := by
  let gf x := x*(f x-constant)
  let gF x := x*(constant-F x)
  have hL {x:ℝ} (hx : 2<x) : HasDerivAt gf (F (x-1)-constant) x := by
    simpa only [gf,mul_sub,one_mul,Pi.sub_def,id_eq] using (dde_deriv hx).2.sub ((hasDerivAt_id x).mul_const constant)
  have hU {x:ℝ} (hx : 2<x) : HasDerivAt gF (constant-f (x-1)) x := by
    simpa only [gF,mul_sub,one_mul,Pi.sub_def,id_eq] using ((hasDerivAt_id x).mul_const constant).sub (dde_deriv hx).1
  have hll : Tendsto gf atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (show Tendsto (fun t:ℝ => -gap t) atTop (𝓝 0) by simpa only [neg_zero] using gap_tendsto.neg) tendsto_const_nhds
    · filter_upwards [eventually_ge_atTop (2:ℝ)] with t ht
      obtain ⟨_,hC⟩ := lim_sandwich (s:=t) (by linarith); dsimp [gf,gap]; nlinarith only [mul_le_mul_of_nonneg_left hC (show 0≤t by linarith)]
    · filter_upwards [eventually_ge_atTop (2:ℝ)] with t ht
      obtain ⟨hC,_⟩ := lim_sandwich (s:=t) (by linarith); exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (sub_nonpos.mpr hC)
  have hlu : Tendsto gF atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (show Tendsto (fun t:ℝ => -gap t) atTop (𝓝 0) by simpa only [neg_zero] using gap_tendsto.neg) tendsto_const_nhds
    · filter_upwards [eventually_ge_atTop (2:ℝ)] with t ht
      obtain ⟨hC,_⟩ := lim_sandwich (s:=t) (by linarith); dsimp [gF,gap]; nlinarith only [mul_le_mul_of_nonneg_left hC (show 0≤t by linarith)]
    · filter_upwards [eventually_ge_atTop (2:ℝ)] with t ht
      obtain ⟨_,hC⟩ := lim_sandwich (s:=t) (by linarith); exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (sub_nonpos.mpr hC)
  have shift (g:ℝ→ℝ) : (∫t in Ioi s,g (t-1)) = ∫t in Ioi (s-1),g t := by
    have hh := (measurePreserving_add_right volume (-1:ℝ)).setIntegral_preimage_emb (measurableEmbedding_addRight _) g (Ioi (s-1))
    have hp : (fun x:ℝ => x+ -1) ⁻¹' Ioi (s-1) = Ioi s := by ext x; change s-1<x+ -1 ↔ s<x; constructor <;> intro <;> linarith
    rw [hp] at hh; simpa only [sub_eq_add_neg] using hh
  have h1 := integral_Ioi_of_hasDerivAt_of_nonneg (g:=gf) (g':=fun x=>F (x-1)-constant) (a:=s)
    ((continuous_id.mul (cont_f.sub continuous_const)).continuousWithinAt) (fun _ ht => hL (hs.trans_lt ht))
    (fun _ ht => sub_nonneg.mpr (lim_sandwich (by linarith only [hs,ht.out])).2) hll
  have h2 := integral_Ioi_of_hasDerivAt_of_nonneg (g:=gF) (g':=fun x=>constant-f (x-1)) (a:=s)
    ((continuous_id.mul (continuous_const.sub cont_F)).continuousWithinAt) (fun _ ht => hU (hs.trans_lt ht))
    (fun _ ht => sub_nonneg.mpr (lim_sandwich (by linarith only [hs,ht.out])).1) hlu
  rw [shift (fun t => F t-constant)] at h1; rw [shift (fun t => constant-f t)] at h2
  dsimp [gf,gF] at h1 h2; constructor <;> linarith

end LSGlob
#print axioms LSGlob.gap_factorial
#print axioms LSGlob.centered_tail
