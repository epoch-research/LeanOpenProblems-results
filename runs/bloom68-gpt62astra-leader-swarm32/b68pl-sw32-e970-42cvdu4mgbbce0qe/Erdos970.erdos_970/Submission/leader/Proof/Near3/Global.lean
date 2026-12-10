import Submission.Proof.Near3.Profiles

/-! Global linear-sieve profiles, obtained by locality of finite Picard iterates. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

noncomputable section
namespace LSGlob
open LSProfile MeasureTheory intervalIntegral Set Filter
open scoped Topology

lemma consistent {m n:ℕ} {x:ℝ} (hmn : m ≤ n) (hx : x ≤ m+2) : profiles n x = profiles m x := by
  induction n,hmn using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    have hh := profile_eqs n (hx.trans (by exact_mod_cast Nat.add_le_add_right hn 2))
    suffices profiles (n+1) x = profiles n x by exact this.trans ih
    apply Prod.ext
    · change _ / max (1/2:ℝ) x = lo n x
      apply (div_eq_iff (ne_of_gt (lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) (le_max_left _ _)))).mpr
      rw [mul_comm]; exact hh.1.symm
    · change _ / max (1/2:ℝ) x = hi n x
      apply (div_eq_iff (ne_of_gt (lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) (le_max_left _ _)))).mpr
      rw [mul_comm]; exact hh.2.symm

def globalP (x:ℝ) := profiles ⌈x⌉₊ x
def f (x:ℝ) := (globalP x).1
def F (x:ℝ) := (globalP x).2
lemma globalP_eq {x : ℝ} {n:ℕ} (hx : x≤n+2) : globalP x = profiles n x := by
  unfold globalP
  rcases le_total ⌈x⌉₊ n with h|h
  · exact (consistent h (by linarith only [Nat.le_ceil x])).symm
  · exact consistent h hx
lemma f_eq {x:ℝ} {n:ℕ} (h : x≤n+2) : f x = lo n x := congrArg Prod.fst (globalP_eq h)
lemma F_eq {x:ℝ} {n:ℕ} (h : x≤n+2) : F x = hi n x := congrArg Prod.snd (globalP_eq h)
lemma cont_globalP : Continuous globalP := by
  apply continuous_iff_continuousAt.mpr; intro x
  obtain ⟨n,hn⟩ := exists_nat_gt x
  apply (cont_profiles n).continuousAt.congr_of_eventuallyEq
  filter_upwards [gt_mem_nhds (by linarith only [hn] : x<n+2)] with y hy
  exact globalP_eq hy.le
lemma cont_f : Continuous f := cont_globalP.fst
lemma cont_F : Continuous F := cont_globalP.snd
lemma nonneg (s : ℝ) : 0≤f s ∧ 0<F s := nonneg_profile ..
lemma pos {s : ℝ} (h : 2 < s) : 0<f s := lo_pos h (by linarith only [Nat.le_ceil s])
lemma ordered {s:ℝ} (h : 1/2≤ s) : f s < F s := lo_lt_hi h (by linarith only [Nat.le_ceil s])
lemma mono_f : MonotoneOn f (Ici (1/2)) := by
  intro x hx y hy h
  obtain ⟨n,hn⟩ := exists_nat_gt y
  have hB : y≤n+2 := by linarith
  rw [f_eq (h.trans hB),f_eq hB]; exact (profiles_monotone n).1 ⟨hx,h.trans hB⟩ ⟨hy,hB⟩ h
lemma anti_F : AntitoneOn F (Ici (1/2)) := by
  intro x hx y hy h
  obtain ⟨n,hn⟩ := exists_nat_gt y
  have hB : y≤n+2 := by linarith
  rw [F_eq (h.trans hB),F_eq hB]; exact (profiles_monotone n).2 ⟨hx,h.trans hB⟩ ⟨hy,hB⟩ h
lemma base {s:ℝ} (h : 1/2≤ s) (h' : s≤2) : f s = 0 ∧ s*F s = 2 := by
  have h0 := low_profile (n:=⌈s⌉₊) h'
  change f s=0 ∧ max (1/2:ℝ) s * F s=2 at h0
  rwa [max_eq_right h] at h0

lemma dde {s:ℝ} (hs : 2≤ s) : s * f s = (∫t in (1:ℝ)..s-1,F t) ∧
    s*F s = 2 + ∫t in (1:ℝ)..s-1,f t := by
  obtain ⟨n,hn⟩ := exists_nat_gt s
  have hB : s≤n+2 := by linarith
  have hh := profile_eqs n hB
  change max (1/2:ℝ) s * lo n s = (∫t in (1:ℝ)..max 1 (s-1), hi n t) ∧
    max (1/2:ℝ) s * hi n s = 2 + ∫t in (1:ℝ)..max 1 (s-1), lo n t at hh
  rw [max_eq_right (by linarith : 1/2≤ s),max_eq_right (by linarith : 1≤ s-1)] at hh
  have hlocal {t} (ht : t∈uIcc 1 (s-1)) : t≤n+2 := by
    rw [uIcc_of_le (by linarith)] at ht; linarith only [ht.2,hB]
  rw [f_eq hB,F_eq hB,integral_congr (μ:=volume) (fun t ht => F_eq (hlocal ht)),
    integral_congr (μ:=volume) (fun t ht => f_eq (hlocal ht))]; exact hh

lemma gap_bound {s:ℝ} (hs : 2≤ s) : F s-f s ≤ 2/s := by
  obtain ⟨h,h'⟩ := dde hs
  have hcomp : (∫t in (1:ℝ)..s-1, f t) ≤ ∫t in (1:ℝ)..s-1,F t := by
    apply integral_mono_on (μ:=volume) (by linarith) (cont_f.intervalIntegrable ..) (cont_F.intervalIntegrable ..)
    intro t ht; exact (ordered (by linarith only [ht.1])).le
  apply (le_div_iff₀ (by linarith : 0<s)).mpr; nlinarith only [h,h',hcomp]

def constant := sInf (F '' Ici (1/2))
lemma lim_sandwich {s:ℝ} (hs : 1/2≤ s) : f s ≤ constant ∧ constant ≤ F s := by
  have hle x (hx:1/2≤x) : f s≤F x := by
    rcases le_total x s with h|h
    · exact (ordered hs).le.trans (anti_F hx hs h)
    · exact (mono_f hs hx h).trans (ordered hx).le
  have hn : (F '' Ici (1/2)).Nonempty := ⟨_,s,hs,rfl⟩
  have hb : BddBelow (F '' Ici (1/2)) := ⟨_,by rintro _ ⟨x,hx,rfl⟩; exact hle x hx⟩
  exact ⟨le_csInf hn (by rintro _ ⟨x,hx,rfl⟩; exact hle x hx),csInf_le hb ⟨_,hs,rfl⟩⟩
lemma constant_pos : 0<constant := lt_of_lt_of_le (pos (s:=3) (by norm_num)) (lim_sandwich (s:=3) (by norm_num)).1
lemma tendsto_f : Tendsto f atTop (𝓝 constant) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero' (Filter.Eventually.of_forall fun _ => dist_nonneg) (g:=fun s : ℝ => 2/s) _ (tendsto_id.const_div_atTop 2)
  filter_upwards [eventually_ge_atTop (2:ℝ)] with s hs
  have ⟨hl,hu⟩ := lim_sandwich (s:=s) (by linarith)
  rw [Real.dist_eq,abs_of_nonpos (by linarith)]
  linarith only [hu,gap_bound hs]
lemma tendsto_F : Tendsto F atTop (𝓝 constant) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero' (Filter.Eventually.of_forall fun _ => dist_nonneg) (g:=fun s : ℝ => 2/s) _ (tendsto_id.const_div_atTop 2)
  filter_upwards [eventually_ge_atTop (2:ℝ)] with s hs
  have ⟨hl,hu⟩ := lim_sandwich (s:=s) (by linarith)
  rw [Real.dist_eq,abs_of_nonneg (by linarith)]
  linarith only [hl,gap_bound hs]

def omega (s:ℝ) := (f s + F s)/2
lemma cont_omega : Continuous omega := (cont_f.add cont_F).div_const _
lemma tendsto_omega : Tendsto omega atTop (𝓝 constant) := by
  convert (tendsto_f.add tendsto_F).div_const 2 using 2 <;> first | rfl | ring
lemma omega_base {s:ℝ} (hs : 1≤ s) (hs' : s≤2) : s*omega s = 1 := by
  have ⟨h,h'⟩ := base (by linarith : 1/2≤ s) hs'; dsimp [omega]; rw [h,zero_add]; linarith
lemma omega_bound {s:ℝ} (hs:1≤ s) : 0≤omega s ∧ omega s ≤ 2 := by
  have h1 := (base (by norm_num : (1:ℝ)/2 ≤ 1) (by norm_num)).2
  rw [one_mul] at h1
  have hF := anti_F (by norm_num : (1:ℝ)/2≤1) (by linarith : 1/2≤ s) hs
  have hf := ordered (by linarith : 1/2≤ s)
  dsimp [omega]; constructor <;> linarith [nonneg s]
lemma omega_eq {s:ℝ} (hs : 2≤ s) : s*omega s = 1 + ∫t in (1:ℝ)..s-1, omega t := by
  obtain ⟨h,h'⟩ := dde hs
  rw [omega,show (fun t => omega t) = (fun t => (f t+F t)/2) by rfl,intervalIntegral.integral_div,
    integral_add (cont_f.intervalIntegrable ..) (cont_F.intervalIntegrable ..)]; linarith

end LSGlob
#print axioms LSGlob.tendsto_omega
