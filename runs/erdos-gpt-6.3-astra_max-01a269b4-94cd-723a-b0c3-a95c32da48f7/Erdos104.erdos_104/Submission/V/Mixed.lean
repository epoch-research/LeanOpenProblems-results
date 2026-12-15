import Submission.V.Points
noncomputable section
namespace Erdos104.Ve
open Erdos104 D A M W T Z H P L B G I J U Filter Topology
open scoped Classical
variable {a : Frame} {τ : ℝ} {Y : Pulse a τ} {C : Pay} {F : ℕ → System} {z : Lens Y C F}
variable {ι : Type} [Fintype ι] {h : Lab Y ι} {l : Line z} {j : R} {t : R → Face}
variable {u : R → ℝ}

open Erdos104.M.ConeAux (pole snd_abs)

-- Both polar placements put the normal within K*q of the signed pole direction.
private lemma polar_error {K q ε σ : ℝ} {p c : Pt} {s : Face} (hp : placeOK K q ε p c s)
    (hs : s = .top ∧ σ = 1 ∨ s = .bot ∧ σ = -1) :
    len (c - p - σ • (pole - p)) ≤ K*q := by
  rcases hs with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · rw [one_smul,sub_sub_sub_cancel_right]
    exact hp
  · rw [neg_one_smul,sub_neg_eq_add,show c - p + (pole - p) = pole + c - 2 • p by abel]
    exact hp

-- The signed pole direction contributes zero to the determinant, so only
-- the placement error enters the area bound.
private lemma polar_area {K q σ : ℝ} {p c : Pt} (hp : len p ≤ 1/100)
    (hc : len (c - p - σ • (pole - p)) ≤ K*q) : |M.w c p| ≤ 2*K*q := by
  have hb : len (pole - p) ≤ 2 := by
    have h := tri pole 0 p
    rw [sub_zero,len_sub 0,sub_zero,show len pole = 1 by norm_num [pole,len,A.sq]] at h
    linarith only [h,hp]
  rw [show M.w c p = det (pole - p) (c - p - σ • (pole - p)) by
    simp only [M.w,det,pole,Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    ring, mul_assoc]
  exact (det_le _ _).trans (mul_le_mul hb hc (len_nn _) (by norm_num))

private lemma polar_line {σ : ℝ} (ht : a.T = some t) (f : Touch l)
    (hf : t l.role = .top ∧ σ = 1 ∨ t l.role = .bot ∧ σ = -1)
    (hg : Tendsto (gam f) z.U (𝓝 (signRoot a.s 0 (u l.role) l.m))) :
    |l.m| ≤ 2*a.K * |signRoot a.s 0 (u l.role) l.m| ∧
    signRoot a.s 0 (u l.role) l.m * σ = den a.s l.m := by
  have hc := (place ht f).mono fun _ hi => polar_error hi hf
  constructor
  · refine le_of_tendsto_of_tendsto (rate f).abs (hg.abs.const_mul (2*a.K)) ?_
    filter_upwards [hc,f.mem] with i hi he
    have hp := (scene z i).arc.base.small _ ((z.atI i).page.sub he)
    rw [abs_div,gam,abs_div,abs_of_pos (qpos z i),← mul_div_assoc]
    exact div_le_div_of_nonneg_right (polar_area hp hi) (abs_nonneg _)
  · have herr : Tendsto (fun i => (normal f i).2 - σ * (1 - (atTouch f i).2)) z.U (𝓝 0) := by
      have hq : Tendsto (fun i => a.K * q z i) z.U (𝓝 0) := by
        simpa only [mul_zero] using (small_q z ht).const_mul a.K
      refine squeeze_zero_norm' ?_ hq
      filter_upwards [hc] with i hi
      rw [Real.norm_eq_abs]
      exact (snd_abs _).trans hi
    have hp : Tendsto (fun i => σ * (1 - (atTouch f i).2)) z.U (𝓝 σ) := by
      simpa only [Prod.snd_zero,sub_zero,mul_one] using
        ((pt_zero (z := z) f.mem).snd_nhds.const_sub 1).const_mul σ
    have hn : Tendsto (fun i => (normal f i).2) z.U (𝓝 σ) := by
      simpa only [sub_add_cancel,zero_add] using herr.add hp
    exact tendsto_nhds_unique (hg.mul hn) (normalY f)

private lemma closed_slopes (hs : Sane h z) {x : Vec ι} (hx : h.Supp z j x)
    {S : Set ℝ} (hc : IsClosed S) (hp : ∀ l : Line z, l.Active → l.role = j → l.m ∈ S) :
    x h.m ∈ S := by
  obtain ⟨_,hw⟩ := hx
  apply (hc.preimage (continuous_apply h.m)).closure_subset
  refine Metric.mem_closure_iff.mpr fun ε he => ?_
  obtain ⟨l,ha,hr,_,hd⟩ := (hw ε he).witness
  refine ⟨h.val l,?_,by rwa [dist_comm]⟩
  change h.val l h.m ∈ S
  rw [(L.normed hs.eq ha).2]
  exact hp l ha hr

lemma mixed_allowed (hτ : 0 < τ) (hs : Sane h z) (ht : a.T = some t) (hm : Mixed t) (hu : Oriented z u)
    (hg : ∀ l : Line z, ∀ f : Touch l, Tendsto (gam f) z.U (𝓝 (signRoot a.s 0 (u l.role) l.m))) :
    Allowed a.s h.m (loci h) (roundTune a.s 0 u) := by
  refine Or.inr (Or.inl ⟨?_,?_⟩)
  · intro x _ j p
    simp only [second,roundTune,signRoot,form,zero_mul,zero_pow (by decide : 2 ≠ 0),add_zero]
    rw [mul_pow,mul_pow,hu.1,Real.sq_sqrt (sq_nonneg _)]
    ring
  intro x hx p
  have H (j : R) (σ : ℝ) (hj : t j = .top ∧ σ = 1 ∨ t j = .bot ∧ σ = -1) :
      den a.s (x j h.m) ≠ 0 ∧ signRoot a.s 0 (u j) (x j h.m) * σ = den a.s (x j h.m) := by
    let g := signRoot a.s 0 (u j)
    have cg : Continuous g := by unfold g signRoot form den; fun_prop
    have hh : |x j h.m| ≤ 2*a.K * |g (x j h.m)| ∧ g (x j h.m) * σ = den a.s (x j h.m) := by
      refine closed_slopes hs (hs.thick x hx j)
        (S := {m | |m| ≤ 2*a.K * |g m|} ∩ {m | g m * σ = den a.s m}) ?_ ?_
      · exact (isClosed_le continuous_abs (by fun_prop)).inter
          (isClosed_eq (by fun_prop) (by unfold den; fun_prop))
      · intro l hl hr
        obtain ⟨f,_⟩ := touch_at hτ hs hl 0
        unfold g
        rw [← hr]
        exact polar_line ht f (by rw [hr]; exact hj) (hg l f)
    refine ⟨?_,hh.2⟩
    intro hd
    have hz : x j h.m = 0 := by simpa [g,signRoot,form,hd] using hh.1
    simp [den,hz] at hd
  obtain ⟨j,hj⟩ := hm
  obtain ⟨hn,he⟩ := H 0 1 (.inl ⟨(places z ht 0).1,rfl⟩)
  obtain ⟨hn',he'⟩ := H j (-1) (.inr ⟨hj,rfl⟩)
  refine ⟨0,j,hn,hn',?_,?_⟩
  · rw [mul_one] at he
    simp [second,roundTune,form,he]; ring
  · rw [mul_neg_one,neg_eq_iff_eq_neg] at he'
    simp [second,roundTune,form,he']; ring

end Erdos104.Ve
