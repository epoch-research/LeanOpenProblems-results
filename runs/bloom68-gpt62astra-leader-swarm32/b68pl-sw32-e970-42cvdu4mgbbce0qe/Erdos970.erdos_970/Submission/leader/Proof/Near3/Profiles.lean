import FormalConjecturesUtil
import Submission.Proof.ArmSource20

/-!
# Unnormalized Rosser--Jurkat--Richert linear-sieve comparison profiles

A finite Picard iterate suffices on any specified bounded range. This avoids giving the
piecewise-defined functions an artificial singularity at s=0 or proving large-s asymptotics.
-/

set_option autoImplicit true
set_option relaxedAutoImplicit true

noncomputable section
namespace LSProfile
open MeasureTheory intervalIntegral Set Filter
open scoped Topology

private def tmax (x : ℝ) := max (1/2) x
private def tprev (x : ℝ) := max 1 (x-1)
private lemma tmax_pos (x : ℝ) : 0 < tmax x := lt_of_lt_of_le (by norm_num) (le_max_left ..)
private lemma tmax_cont : Continuous tmax := continuous_const.max continuous_id
private lemma tprev_cont : Continuous tprev := continuous_const.max (continuous_id.sub continuous_const)

/-- Pair of lower and upper sieve profiles after `n` Picard steps. Exactly stable for `s≤n+2`. -/
def profiles : ℕ → ℝ → ℝ × ℝ
  | 0, x => (0, 2 / tmax x)
  | n+1, x => ((∫ t in (1:ℝ)..tprev x, (profiles n t).2)/tmax x,
      (2+∫ t in (1:ℝ)..tprev x, (profiles n t).1)/tmax x)

def lo (n : ℕ) (x : ℝ) := (profiles n x).1
def hi (n : ℕ) (x : ℝ) := (profiles n x).2

private lemma cont_prim {f : ℝ → ℝ} (hf : Continuous f) (a : ℝ) : Continuous (fun x => ∫ t in a..x, f t) :=
  (differentiable_integral_of_continuous hf).continuous
lemma cont_profiles (n : ℕ) : Continuous (profiles n) := by
  induction n with
  | zero => exact continuous_const.prodMk (continuous_const.div tmax_cont (fun x => (tmax_pos x).ne'))
  | succ n ih =>
    exact (((cont_prim ih.snd 1).comp tprev_cont).div tmax_cont (fun x => (tmax_pos x).ne')).prodMk
      ((continuous_const.add ((cont_prim ih.fst 1).comp tprev_cont)).div tmax_cont (fun x => (tmax_pos x).ne'))
lemma cont_lo (n : ℕ) : Continuous (lo n) := (cont_profiles n).fst
lemma cont_hi (n : ℕ) : Continuous (hi n) := (cont_profiles n).snd

private lemma stable (n : ℕ) (x : ℝ) (hx : x ≤ n + 2) : profiles (n+1) x = profiles n x := by
  induction n generalizing x with
  | zero => have : tprev x = 1 := max_eq_left (by push_cast at hx; linarith)
            simp [profiles, this]
  | succ n ih =>
    have he {t : ℝ} (ht : t ∈ uIcc 1 (tprev x)) : profiles (n+1) t = profiles n t := by
      apply ih
      rw [uIcc_of_le (le_max_left ..)] at ht
      have hprev : tprev x ≤ n + 2 := max_le (by linarith only [Nat.cast_nonneg (α := ℝ) n]) (by push_cast at hx; linarith)
      exact ht.2.trans hprev
    have h1 := integral_congr (μ := volume) fun t ht => congrArg Prod.fst (he ht)
    have h2 := integral_congr (μ := volume) fun t ht => congrArg Prod.snd (he ht)
    unfold profiles
    rw [h1, h2]

lemma profile_eqs (n : ℕ) {s : ℝ} (hs : s ≤ n+2) :
    tmax s * lo n s = (∫t in 1..tprev s, hi n t) ∧
    tmax s * hi n s = 2 + ∫ t in 1..tprev s, lo n t := by
  have h := (stable n s hs).symm
  simp only [lo,hi, h]
  constructor <;> change tmax s * (_ / tmax s) = _ <;> field_simp [(tmax_pos s).ne']

lemma low_profile {n : ℕ} {s : ℝ} (hs : s ≤ 2) : lo n s = 0 ∧ tmax s * hi n s = 2 := by
  have h := profile_eqs n (hs.trans (by linarith only [Nat.cast_nonneg (α := ℝ) n]))
  have h' : tprev s = 1 := max_eq_left (by linarith)
  simpa [h', (tmax_pos s).ne'] using h

lemma nonneg_profile (n : ℕ) (s : ℝ) : 0 ≤ lo n s ∧ 0 < hi n s := by
  induction n generalizing s with
  | zero => exact ⟨le_rfl, div_pos (by norm_num) (tmax_pos s)⟩
  | succ n ih =>
    have hsignU : 0 ≤ ∫ t in (1:ℝ)..tprev s, (profiles n t).2 := integral_nonneg (le_max_left ..) (fun t _ => (ih t).2.le)
    have hsignL : 0 ≤ ∫ t in (1:ℝ)..tprev s, (profiles n t).1 := integral_nonneg (le_max_left ..) (fun t _ => (ih t).1)
    exact ⟨div_nonneg hsignU (tmax_pos s).le, div_pos (by linarith) (tmax_pos s)⟩

lemma lo_pos {n : ℕ} {s : ℝ} (hs : 2 < s) (hB : s ≤ n+2) : 0 < lo n s := by
  have hprev : 1 < tprev s := lt_of_lt_of_le (by linarith : 1 < s-1) (le_max_right ..)
  have h : 0 < ∫t in (1:ℝ)..tprev s, hi n t :=
    integral_pos hprev (cont_hi n).continuousOn (fun t _ => (nonneg_profile ..).2.le)
      ⟨1,Set.left_mem_Icc.mpr hprev.le,(nonneg_profile ..).2⟩
  rw [← (profile_eqs n hB).1] at h
  exact pos_of_mul_pos_right h (tmax_pos _).le

private def gap (n : ℕ) (x : ℝ) := x * (hi n x - lo n x)
private lemma cont_gap (n : ℕ) : Continuous (gap n) := continuous_id.mul ((cont_hi n).sub (cont_lo n))
private lemma gap_base {n : ℕ} {x : ℝ} (hx : 1/2 ≤ x) (hx' : x ≤ 2) : gap n x = 2 := by
  have hh : tmax x = x := max_eq_right hx
  obtain ⟨hle,hhi⟩ := low_profile (n:=n) hx'
  simpa [gap, hh, hle] using hhi

private lemma primD {g : ℝ → ℝ} (hc : Continuous g) (a x : ℝ) :
    HasDerivAt (fun t => ∫v in a..t, g v) (g x) x :=
  integral_hasDerivAt_right (hc.intervalIntegrable ..) (hc.stronglyMeasurableAtFilter ..) hc.continuousAt
private lemma gap_main {n : ℕ} {s : ℝ} (hs : 2 ≤ s) (hsB : s ≤ n+2) :
    gap n s = 2 - ∫v in 1..s-1, hi n v - lo n v := by
  have h := profile_eqs n hsB
  have ht : tmax s = s := max_eq_right (by linarith)
  have hp : tprev s = s-1 := max_eq_right (by linarith)
  rw [ht,hp] at h
  rw [gap,mul_sub,h.1,h.2,integral_sub (cont_hi n |>.intervalIntegrable ..) (cont_lo n |>.intervalIntegrable ..)]
  ring
private lemma gap_deriv {n : ℕ} {s : ℝ} (hs : 2 < s) (hsB : s < n+2) :
    HasDerivAt (gap n) (-(hi n (s-1) - lo n (s-1))) s := by
  have hx := (primD ((cont_hi n).sub (cont_lo n)) 1 (s-1)).comp s ((hasDerivAt_id s).sub_const 1)
  have hd : HasDerivAt (fun x => 2 - ∫v in (1:ℝ)..(x-1), hi n v - lo n v)
        (-(hi n (s-1)-lo n (s-1))) s := by simpa [Function.comp_def] using hx.const_sub 2
  apply hd.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds hs hsB] with t ht
  exact gap_main ht.1.le ht.2.le

/-- Renewal identity (in particular, the profile gap remains strictly positive). -/
private lemma gap_recurrence (n : ℕ) {s : ℝ} (hs : 2 ≤ s) (hsB : s ≤ n+2) :
    (s-1) * gap n s = ∫v in s-1..s, gap n v := by
  let P t := ∫v in (1:ℝ)..t, gap n v
  have hPc : Continuous P := cont_prim (cont_gap n) _
  let E (t : ℝ) := (t-1) * gap n t - (P t-P (t-1))
  have hc : Continuous E := ((continuous_id.sub continuous_const).mul (cont_gap n)).sub (hPc.sub (hPc.comp (continuous_id.sub continuous_const)))
  have hzero : E 2 = 0 := by
    dsimp [E,P]
    norm_num only [(by norm_num : (2:ℝ)-1=1), one_mul, integral_same, sub_zero]
    rw [intervalIntegral.integral_congr (g := fun _ => (2:ℝ)) (fun v hv => by
      rw [uIcc_of_le (by norm_num : (1:ℝ) ≤ 2)] at hv
      exact gap_base (by linarith only [hv.1]) hv.2),gap_base (by norm_num) le_rfl]
    norm_num
  have hder (t : ℝ) (ht : t ∈ Ioo 2 s) : HasDerivAt E 0 t := by
    have hpd : HasDerivAt P (gap n t) t := primD (cont_gap n) _ _
    have hpd' : HasDerivAt (fun x => P (x-1)) (gap n (t-1)) t := by
      simpa [Function.comp_def,P] using (primD (cont_gap n) 1 (t-1)).comp t ((hasDerivAt_id t).sub_const 1)
    have hd := (((hasDerivAt_id t).sub_const 1).mul (gap_deriv ht.1 (ht.2.trans_le hsB))).sub (hpd.sub hpd')
    convert hd using 1
    all_goals first | rfl | (change (0:ℝ) = _; dsimp [gap]; ring)
  have heq : E s = 0 := by
    rcases eq_or_lt_of_le hs with rfl | hlt
    · exact hzero
    obtain ⟨v,hv,hd⟩ := exists_hasDerivAt_eq_slope E (fun _ => 0) hlt hc.continuousOn hder
    rw [eq_div_iff (by linarith)] at hd
    linarith
  have hp : P s-P (s-1)=∫v in s-1..s, gap n v := by
    have hsum := integral_add_adjacent_intervals (cont_gap n |>.intervalIntegrable 1 (s-1))
        (cont_gap n |>.intervalIntegrable (s-1) s) (μ := volume)
    dsimp [P]; linarith
  exact (sub_eq_zero.mp heq).trans hp

lemma lo_lt_hi {n : ℕ} {s : ℝ} (hs : 1/2 ≤ s) (hsB : s ≤ n+2) : lo n s < hi n s := by
  suffices h : 0 < gap n s by
    exact sub_pos.mp (pos_of_mul_pos_right h (by linarith : 0 ≤ s))
  by_contra! hle
  have hs2 : 2 < s := lt_of_not_ge (fun h => by rw [gap_base hs h] at hle; norm_num at hle)
  have h2 : gap n 2 = 2 := gap_base (by norm_num) le_rfl
  have hne : (Icc 2 s ∩ {x | gap n x = 0}).Nonempty := by
    obtain ⟨x,hx,hxe⟩ := intermediate_value_Icc' hs2.le (cont_gap n).continuousOn (show 0 ∈ Icc (gap n s) (gap n 2) from ⟨hle,by rw [h2]; norm_num⟩)
    exact ⟨x,hx,hxe⟩
  obtain ⟨x,hxmin⟩ := (isCompact_Icc.inter_right (isClosed_eq (cont_gap n) continuous_const)).exists_isLeast hne
  have hx : 2 ≤ x ∧ x ≤ s := hxmin.1.1
  have hx0 : gap n x = 0 := hxmin.1.2
  have hpos (v : ℝ) (hv : x-1 ≤ v) (hvx : v<x) : 0<gap n v := by
    by_cases hv2 : v ≤ 2
    · rw [gap_base (by linarith only [hx.1,hv]) hv2]; norm_num
    by_contra! hvbad
    obtain ⟨t,ht,hte⟩ := intermediate_value_Icc' (le_of_not_ge hv2) (cont_gap n).continuousOn
      (show 0 ∈ Icc (gap n v) (gap n 2) from ⟨hvbad,by rw [h2]; norm_num⟩)
    have := hxmin.2 (show t ∈ Icc 2 s ∩ {x | gap n x = 0} from ⟨⟨ht.1, ht.2.trans (hvx.le.trans hx.2)⟩,hte⟩)
    linarith only [this, ht.2, hvx]
  have hi : 0 < ∫v in x-1..x, gap n v := by
    apply intervalIntegral.integral_pos (by linarith) (cont_gap n).continuousOn
    · intro t ht
      rcases eq_or_lt_of_le ht.2 with rfl | ht'
      · rw [hx0]
      · exact (hpos t ht.1.le ht').le
    · exact ⟨x-1, ⟨le_rfl, by linarith⟩, hpos _ le_rfl (by linarith)⟩
  simpa [← gap_recurrence n hx.1 (hx.2.trans hsB), hx0] using hi

lemma increments (n : ℕ) {a b : ℝ} (ha : 1/2 ≤ a) (hab : a ≤ b) (hb : b ≤ n+2) :
    b*lo n b - a*lo n a = ∫v in tprev a..tprev b, hi n v ∧
    b*hi n b - a*hi n a = ∫v in tprev a..tprev b, lo n v := by
  obtain ⟨h₁,h₂⟩ := profile_eqs n (hab.trans hb)
  obtain ⟨h₃,h₄⟩ := profile_eqs n hb
  have ha' : tmax a = a := max_eq_right ha
  have hb' : tmax b = b := max_eq_right (ha.trans hab)
  rw [ha'] at h₁ h₂
  rw [hb'] at h₃ h₄
  rw [h₁,h₂,h₃,h₄]
  have hh := integral_add_adjacent_intervals (cont_hi n |>.intervalIntegrable 1 (tprev a)) (cont_hi n |>.intervalIntegrable (tprev a) (tprev b)) (μ := volume)
  have hl := integral_add_adjacent_intervals (cont_lo n |>.intervalIntegrable 1 (tprev a)) (cont_lo n |>.intervalIntegrable (tprev a) (tprev b)) (μ := volume)
  constructor <;> linarith

private lemma extend_bounds (n : ℕ) {c : ℝ} (hc : 2 ≤ c) (hcB : c+1 ≤ n+2)
    (hmL : MonotoneOn (lo n) (Icc (1/2) c)) (hmU : AntitoneOn (hi n) (Icc (1/2) c))
    {a b : ℝ} (ha : c ≤ a) (hab : a ≤ b) (hb : b ≤ c+1) :
    (b-a) * hi n c ≤ b*lo n b - a*lo n a ∧
    b*hi n b - a*hi n a ≤ (b-a) * lo n c := by
  obtain ⟨h₁,h₂⟩ := increments n (show 1/2 ≤ a by linarith) hab (hb.trans hcB)
  have ht : tprev a = a-1 := max_eq_right (by linarith)
  have ht' : tprev b = b-1 := max_eq_right (by linarith)
  have hcreg : c ∈ Icc (1/2:ℝ) c := ⟨by linarith,le_rfl⟩
  have hmem {v : ℝ} (hv : v∈Icc (a-1) (b-1)) : v∈Icc (1/2:ℝ) c := ⟨by linarith only [hv.1, hc, ha], by linarith only [hv.2, hb]⟩
  rw [h₁, h₂, ht, ht']
  have hlo := integral_mono_on (μ:=volume) (show a-1 ≤ b-1 by linarith) (continuous_const (y:=hi n c) |>.intervalIntegrable ..) ((cont_hi n).intervalIntegrable ..) (fun v hv => hmU (hmem hv) hcreg (hmem hv).2)
  have hhi := integral_mono_on (μ:=volume) (show a-1 ≤ b-1 by linarith) ((cont_lo n).intervalIntegrable ..) (continuous_const (y:=lo n c) |>.intervalIntegrable ..) (fun v hv => hmL (hmem hv) hcreg (hmem hv).2)
  simpa only [intervalIntegral.integral_const,smul_eq_mul, sub_sub_sub_cancel_right] using And.intro hlo hhi

private lemma monotone_extend {f : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b) (hbc : b≤c)
    (h₁ : MonotoneOn f (Icc a b)) (h₂ : MonotoneOn f (Icc b c)) : MonotoneOn f (Icc a c) := by
  intro x hx y hy hxy
  by_cases hx' : b≤x
  · exact h₂ ⟨hx',hx.2⟩ ⟨hx'.trans hxy,hy.2⟩ hxy
  by_cases hy' : y≤b
  · exact h₁ ⟨hx.1,hxy.trans hy'⟩ ⟨hy.1,hy'⟩ hxy
  · exact (h₁ ⟨hx.1,le_of_not_ge hx'⟩ ⟨hab,le_rfl⟩ (le_of_not_ge hx')).trans (h₂ ⟨le_rfl,hbc⟩ ⟨le_of_not_ge hy',hy.2⟩ (le_of_not_ge hy'))

lemma profiles_monotone (n : ℕ) : MonotoneOn (lo n) (Icc (1/2) (n+2)) ∧ AntitoneOn (hi n) (Icc (1/2) (n+2)) := by
  have run (m : ℕ) (hm : m ≤ n) : MonotoneOn (lo n) (Icc (1/2) (m+2)) ∧ AntitoneOn (hi n) (Icc (1/2) (m+2)) := by
    induction m with
    | zero =>
      norm_num
      constructor
      · intro a ha b hb _
        simp only [(low_profile (n:=n) ha.2).1,(low_profile (n:=n) hb.2).1, le_refl]
      · intro a ha b hb hab
        have ha' := (low_profile (n:=n) ha.2).2
        have hb' := (low_profile (n:=n) hb.2).2
        rw [show tmax a = a from max_eq_right ha.1] at ha'
        rw [show tmax b = b from max_eq_right hb.1] at hb'
        have hmul := mul_le_mul_of_nonneg_right hab (nonneg_profile n b).2.le
        have ha0 : 0<a := by linarith only [ha.1]
        exact (mul_le_mul_iff_right₀ ha0).1 (by linarith)
    | succ m ih =>
      obtain ⟨ihL,ihU⟩ := ih (by omega)
      let c : ℝ := m+2
      have hc : 2 ≤ c := by dsimp [c]; linarith only [Nat.cast_nonneg (α:=ℝ) m]
      have hcB : c+1 ≤ n+2 := by dsimp [c]; exact_mod_cast (by omega : m+2+1 ≤ n+2)
      have hmid := lo_lt_hi (n:=n) (s:=c) (by linarith) (by linarith)
      have inner (x : ℝ) (hx : x ∈ Icc c (c+1)) : lo n c ≤ lo n x ∧ hi n x ≤ hi n c := by
        obtain ⟨h₁,h₂⟩ := extend_bounds n hc hcB ihL ihU le_rfl hx.1 hx.2
        have hx0 : 0<x := by linarith only [hc,hx.1]
        have hmul := mul_le_mul_of_nonneg_left hmid.le (sub_nonneg.mpr hx.1)
        constructor <;> apply (mul_le_mul_iff_right₀ hx0).mp <;> nlinarith only [h₁,h₂,hmul]
      have inner2 (x : ℝ) (hx : x∈Icc c (c+1)) : lo n x ≤ hi n c ∧ lo n c ≤ hi n x := by
        have hgap := lo_lt_hi (n:=n) (s:=x) (by linarith only [hc,hx.1]) (hx.2.trans hcB)
        exact ⟨hgap.le.trans (inner x hx).2,(inner x hx).1.trans hgap.le⟩
      have hL : MonotoneOn (lo n) (Icc c (c+1)) := by
        intro a ha b hb hab
        have h₁ := (extend_bounds n hc hcB ihL ihU ha.1 hab hb.2).1
        have h' := mul_le_mul_of_nonneg_left (inner2 a ha).1 (sub_nonneg.mpr hab)
        apply (mul_le_mul_iff_right₀ (by linarith only [hc,hb.1] : 0<b)).1
        nlinarith only [h₁,h']
      have hU : AntitoneOn (hi n) (Icc c (c+1)) := by
        intro a ha b hb hab
        have h₂ := (extend_bounds n hc hcB ihL ihU ha.1 hab hb.2).2
        have h' := mul_le_mul_of_nonneg_left (inner2 a ha).2 (sub_nonneg.mpr hab)
        apply (mul_le_mul_iff_right₀ (by linarith only [hc,hb.1] : 0<b)).1
        nlinarith only [h₂,h']
      have hnorm : ((m+1:ℕ):ℝ)+2 = c+1 := by dsimp [c]; push_cast; ring
      rw [hnorm]
      refine ⟨monotone_extend (by linarith) (by linarith) ihL hL, ?_⟩
      have hneg₁ : MonotoneOn (fun x => - hi n x) (Icc (1/2) c) := fun _ hx _ hy hab => neg_le_neg (ihU hx hy hab)
      have hneg₂ : MonotoneOn (fun x => - hi n x) (Icc c (c+1)) := fun _ hx _ hy hab => neg_le_neg (hU hx hy hab)
      intro a ha b hb hab
      exact neg_le_neg_iff.mp (monotone_extend (by linarith) (by linarith) hneg₁ hneg₂ ha hb hab)
  exact run n le_rfl

/-- Exact lower profile transition for one new prime; `e` is `1/p` and `r` the
logarithmic cost of adjoining the divisor `p`, normalized by the previous logarithmic scale. -/
lemma lower_step {n : ℕ} {u e r : ℝ} (he : 0 ≤ e) (he1 : e < 1)
    (hr : 0 ≤ r) (hr1 : r ≤ 1) (hu : 2 < (1-e)*u) (hB : u ≤ n+2) :
    (1-e)*lo n ((1-e)*u) ≤ lo n u - e*hi n (u-r) := by
  let x := (1-e)*u
  have hu0 : 0 < u := pos_of_mul_pos_right (lt_trans (by norm_num) hu) (sub_nonneg.mpr he1.le)
  have hxu : x ≤ u := by dsimp [x]; nlinarith [mul_nonneg he hu0.le]
  change 2 < x at hu
  obtain ⟨hinc,-⟩ := increments n (show 1/2 ≤ x by linarith) hxu hB
  rw [show tprev x = x-1 from max_eq_right (by linarith),show tprev u = u-1 from max_eq_right (by linarith)] at hinc
  have hrB : u-r∈Icc (1/2:ℝ) (n+2) := ⟨by linarith, by linarith⟩
  have hmon := (profiles_monotone n).2
  have hiq := integral_mono_on (μ:=volume) (show x-1 ≤ u-1 by linarith) (continuous_const (y:=hi n (u-r)) |>.intervalIntegrable ..)
    ((cont_hi n).intervalIntegrable ..) (fun v hv => hmon (show v∈Icc _ _ from ⟨by linarith only [hv.1,hu], by linarith only [hv.2,hB]⟩)
      hrB (by linarith only [hv.2,hr1]))
  simp only [intervalIntegral.integral_const,smul_eq_mul,sub_sub_sub_cancel_right,← hinc] at hiq
  apply (mul_le_mul_iff_right₀ hu0).mp
  change u * ((1-e)*lo n x) ≤ _
  dsimp only [x] at hinc hiq ⊢
  nlinarith only [hiq]

/-- Exact upper profile transition on the reciprocal prime step. If `u≤3`, no
subtraction at all is necessary: `u*hi u` stays constant. -/
lemma upper_step {n : ℕ} {u e r : ℝ} (he : 0 ≤ e) (he1 : e < 1)
    (hr : 0 ≤ r) (hr1 : r ≤ 1) (hu : 1/2 ≤ (1-e)*u) (hB : u ≤ n+2) :
    hi n u - e*lo n (u-r) ≤ (1-e)*hi n ((1-e)*u) := by
  let x := (1-e)*u
  have hu0 : 0 < u := pos_of_mul_pos_right (lt_of_lt_of_le (by norm_num) hu) (sub_nonneg.mpr he1.le)
  have hxu : x ≤ u := by dsimp [x]; nlinarith [mul_nonneg he hu0.le]
  change 1/2 ≤ x at hu
  obtain ⟨-,hinc⟩ := increments n hu hxu hB
  have hmax : tprev x ≤ tprev u := max_le_max_left _ (by linarith)
  have hlen : tprev u-tprev x ≤ u-x := by
    unfold tprev; rcases le_total 1 (u-1) with hs|hs
    · rw [max_eq_right hs]; linarith [le_max_right 1 (x-1)]
    · rw [max_eq_left hs,max_eq_left (by linarith : x-1 ≤ 1)]; linarith
  have hmon (v : ℝ) (hv : v∈Icc (tprev x) (tprev u)) : lo n v ≤ lo n (u-r) := by
    by_cases hv' : v ≤ 2
    · rw [(low_profile hv').1]; exact (nonneg_profile ..).1
    have hU : 1 ≤ u-1 := by by_contra! h; have := hv.2; rw [show tprev u = 1 from max_eq_left h.le] at this; linarith
    have hvu : v ≤ u-1 := (max_eq_right hU ▸ hv.2)
    exact (profiles_monotone n).1 (show v∈Icc _ _ from ⟨by linarith,by linarith⟩) (show u-r∈Icc _ _ from ⟨by linarith,by linarith⟩) (by linarith)
  have hiq := integral_mono_on (μ:=volume) hmax ((cont_lo n).intervalIntegrable ..) (continuous_const (y:=lo n (u-r)) |>.intervalIntegrable ..) hmon
  simp only [intervalIntegral.integral_const,smul_eq_mul,← hinc] at hiq
  have hle := hiq.trans (mul_le_mul_of_nonneg_right hlen (nonneg_profile ..).1)
  apply (mul_le_mul_iff_right₀ hu0).mp
  change _ ≤ u * ((1-e)*hi n x)
  dsimp only [x] at hle ⊢
  nlinarith only [hle]

lemma lo_first {n : ℕ} (hn : 1 ≤ n) {v : ℝ} (hv : v ≤ 3) : lo n v = lo 1 v := by
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    have hx : v ≤ n+2 := by linarith only [hv, (show (1:ℝ) ≤ n by exact_mod_cast hn)]
    exact (congrArg Prod.fst (stable n v hx)).trans ih

lemma uniform_pos {v : ℝ} (hv : 2<v) (hv' : v≤3) : ∃ c>0, ∀ n : ℕ, 1≤n → ∀ u : ℝ,
    v ≤ u → u ≤ n+2 → c * hi n (n+2) ≤ lo n u := by
  use lo 1 v / 2, div_pos (lo_pos hv (by norm_num; exact hv')) (by norm_num)
  intro n hn u hvu hum
  have hn' : (1:ℝ)≤n := by exact_mod_cast hn
  have hh : hi n (n+2) ≤ hi n 1 := (profiles_monotone n).2 ⟨by norm_num,by linarith⟩ ⟨by linarith,le_rfl⟩ (by linarith)
  have h1 := (low_profile (n:=n) (by norm_num : (1:ℝ) ≤ 2)).2
  norm_num [tmax] at h1
  rw [h1] at hh
  have hl : lo n v ≤ lo n u := (profiles_monotone n).1 ⟨by linarith, hvu.trans hum⟩ ⟨by linarith, hum⟩ hvu
  rw [lo_first hn hv'] at hl
  nlinarith only [mul_le_mul_of_nonneg_left hh (nonneg_profile 1 v).1,hl]

end LSProfile
#print axioms LSProfile.uniform_pos
