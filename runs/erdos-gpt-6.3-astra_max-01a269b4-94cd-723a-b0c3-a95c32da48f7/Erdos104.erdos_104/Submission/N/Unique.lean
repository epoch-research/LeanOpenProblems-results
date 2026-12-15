import Submission.N.Curve
import Submission.N.Dot
import Submission.N.Garbage
import Submission.N.Target

noncomputable section
namespace Erdos104.N
open Erdos104 D A M W T Z H P L B G Filter Topology
open scoped Classical
variable {a : Frame} {τ : ℝ} {Y : Pulse a τ} {C : Pay} {F : ℕ → System} {z : Lens Y C F}
variable {ι κ : Type} [Fintype ι] [Fintype κ] {w : Crop z} {h : Lab Y ι} {D f : Pay}
variable {l : Line z} {x r : ℝ} {Q : Film z κ} {g : Chart ι} {b d : ι → Pay}

private def Due (h : Lab Y ι) (Q : Film z κ) (j : R) (m b x r : ℝ) (u : Vec ι) :=
  ∃ (l : ℕ → Line z) (U : ℕ → Vec ι), (∀ᶠ n in time0.U, (l n).role = j ∧ Accounts h Q (l n) x r (U n)) ∧
    Tendsto (fun n => (l n).m) time0.U (𝓝 m) ∧ Tendsto (fun n => (l n).b) time0.U (𝓝 b) ∧ Tendsto U time0.U (𝓝 u)

private lemma unique_due (hh : EquippedLab h C) (hs : Strong h z) {j j' : R} {m b : ℝ} {u u' : Vec ι}
    (hr : 0 < r) (h1 : Due h Q j m b x r u) (h2 : Due h Q j' m b x r u') : u = u' := by
  obtain ⟨l,U,hU,hm,hb,hu⟩ := h1
  obtain ⟨l',U',hU',hm',hb',hu'⟩ := h2
  have hsep : ∀ t : Line z, t.role ≠ j → 1 ≤ a.K * |m-t.m| := by
    intro t ht
    apply ge_of_tendsto ((hm.sub_const t.m).abs.const_mul a.K)
    filter_upwards [hU] with i hi using Line.sep (hi.1.trans_ne ht.symm)
  have he : j' = j := by
    by_contra hne
    have h : 1 ≤ a.K * |m-m| := by
      apply ge_of_tendsto ((hm'.const_sub m).abs.const_mul a.K)
      filter_upwards [hU'] with i hi using hsep _ (hi.1.trans_ne hne)
    rw [sub_self,abs_zero,mul_zero] at h; exact one_pos.not_ge h
  subst j'
  by_contra hn
  let v := u-u'
  obtain ⟨δ,hd,hv⟩ := surplus hh hs (sub_ne_zero.mpr hn) j m b x r hr hsep
  let f : Line z → ℝ := fun t => if t.Active ∧ t.role ≠ j then
    tent x r ((t.b-b)/(m-t.m)) * (v ⬝ᵥ h.val t)^2 else 0
  have hf : ∀ t, 0 ≤ f t := by
    intro t; unfold f; split; exact mul_nonneg (le_max_left _ _) (sq_nonneg _); exact le_rfl
  apply equal_sums (H := |b|+3+(|m|+a.K+1)*(|x|+|r|)) hf _ δ hd
  · exact hv.mono fun t ht => by rw [show f t = _ from if_pos ⟨ht.1,ht.2.1⟩];exact ht.2.2
  intro ε he
  obtain ⟨n,⟨hi,hl⟩,⟨hi',hl'⟩,hc,hc'⟩ := (hU.and (hU'.and
    ((bill_uniform hh Q v j m b x r u hsep hm hb hu _ (half_pos he)).and
      (bill_uniform hh Q v j m b x r u' hsep hm' hb' hu' _ (half_pos he))))).exists
  have hsum := (bill_sum hl v).add ((bill_sum hl' v).mul (-1))
  rw [hi,hi',mul_zero,add_zero] at hsum
  refine ⟨_,hsum,fun t => ?_⟩
  have heq : f t = Bill h Q v u j m b x r t - Bill h Q v u' j m b x r t := by
    simp only [f,Bill]; split_ifs
    · rw [←mul_sub,←mul_sub,sub_sub_sub_cancel_right, ←dotProduct_sub,dotProduct_comm (h.val t),pow_two]
    · simp
  rw [heq]
  linarith only [(abs_le.mp (hc t)).1,(abs_le.mp (hc' t)).2]

abbrev small (n : ℕ) : ℝ := 1/((n:ℝ)+1)
lemma small_pos (n : ℕ) : 0 < small n := by unfold small; positivity
lemma shrink : Tendsto small time0.U (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat.mono_left time0.top

lemma approach {X : Type} [MetricSpace X] {s : ℕ → X} {p : X} {d : ℝ}
    (h : ∀ n, dist (s n) p ≤ d * small n) : Tendsto s time0.U (𝓝 p) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have hs := shrink.const_mul d
  rw [mul_zero] at hs
  exact squeeze_zero (fun _ => dist_nonneg) h hs

private lemma small_due (hh : EquippedLab h C) {N : ℝ} (hc : Counts h Q N)
    {y : Vec ι} {p : Pt} {a' : ℝ} (hv : Visit h Q y p a') (hp : ‖p‖ < radius a)
    {ε : ℝ} (he : 0 < ε) : ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ r : ℝ, 0 < r → r ≤ R₀ →
      ∃ (j : R) (u : Vec ι), Due h Q j (y h.m) (p.2-y h.m*p.1) p.1 r u ∧ |y ⬝ᵥ u-a'| ≤ ε := by
  obtain ⟨q,hq,rfl⟩ := hv
  let b := p.2-y h.m*p.1
  let X : Sample ι κ × ℝ → Pt := fun v => (v.2,v.1.1 h.m*v.2+v.1.2.1)
  let t : Sample ι κ × ℝ := ((y,b,q),p.1)
  have hx : X t = p := Prod.ext rfl (by simp [X,t,b])
  have ct : Continuous X := by unfold X; fun_prop
  have cd := Q.ct.comp ((show Continuous (fun t : Sample ι κ × ℝ => t.1.2.2) by fun_prop).prodMk ct)
  have hnear : ∀ᶠ v in 𝓝 t, ‖X v‖ < radius a ∧ |Q.ev v.1.2.2 (X v) - Q.ev q p| < ε := by
    refine ((ct.norm.tendsto _).eventually (gt_mem_nhds (by rw [hx];exact hp))).and ?_
    refine (((cd.tendsto t).sub_const (Q.ev q p)).abs).eventually (gt_mem_nhds ?_)
    change |Q.ev q (X t)-Q.ev q p| < ε; rwa [hx,sub_self,abs_zero]
  obtain ⟨δ,hδ,hd⟩ := Metric.eventually_nhds_iff.mp hnear
  refine ⟨_,half_pos hδ,fun R' hR' hR => ?_⟩
  have many (n : ℕ) : ∃ (l : Line z) (u : Vec ι), l.Active ∧ dist (data h Q l) (y,b,q) < small n ∧
      Accounts h Q l p.1 R' u ∧ ‖u‖ ≤ N ∧ |h.val l ⬝ᵥ u - Q.ev q p| ≤ ε := by
    obtain ⟨l,⟨hl,hb⟩,hu⟩ := hc (hq _ (lt_min (small_pos n) hδ))
    have hd' (s : ℝ) (hs : |s-p.1| ≤ R') : ‖l.point s‖ < radius a ∧ |Q.out l s-Q.ev q p| < ε := by
      have hv := hd (y := (data h Q l,s)) (by
        rw [Prod.dist_eq,Real.dist_eq]
        exact max_lt (lt_min_iff.mp hb).2 (hs.trans_lt (hR.trans_lt (half_lt_self hδ))))
      simpa only [X,data,(L.normed hh hl).2] using hv
    obtain ⟨u,hu',hA⟩ := hu hl p.1 R' hR' (fun s hs => (hd' s hs).1)
    exact ⟨l,u,hl,(lt_min_iff.mp hb).1,hA,hu',central_value hh hA hl hR' (fun s hs => (hd' s hs).2.le)⟩
  choose l u hl hq ha hb' hv using many
  have ht := approach (s := fun n => data h Q (l n)) (p := (y,b,q)) (d := 1)
    fun n => by rw [one_mul];exact (hq n).le
  have hp : Bd time0 u := ⟨N,Eventually.of_forall hb'⟩
  obtain ⟨j,hj⟩ := time0.fixed fun n => (l n).role
  have hm : Tendsto (fun n => (l n).m) time0.U (𝓝 (y h.m)) :=
    (tendsto_pi_nhds.mp ht.fst_nhds h.m).congr fun n => (L.normed hh (hl n)).2
  refine ⟨j,_,⟨l,u,hj.mono fun i hi => ⟨hi,ha i⟩,hm,ht.snd_nhds.fst_nhds,hp.tend⟩,?_⟩
  have hh' : Tendsto (fun n => h.val (l n) ⬝ᵥ u n) time0.U (𝓝 (y ⬝ᵥ limU time0 u)) :=
    ((continuous_fst.dotProduct continuous_snd).tendsto _).comp (ht.fst_nhds.prodMk_nhds hp.tend)
  exact le_of_tendsto (hh'.sub_const _).abs (Eventually.of_forall hv)

theorem visit_unique (hh : EquippedLab h C) (hs : Strong h z) {N : ℝ} (hc : Counts h Q N)
    {y : Vec ι} {p : Pt} {s t : ℝ} (hp : ‖p‖ < radius a)
    (hs' : Visit h Q y p s) (ht' : Visit h Q y p t) : s = t := by
  by_contra hn
  have hd : 0 < |s-t|/3 := by have := abs_pos.mpr (sub_ne_zero.mpr hn);positivity
  obtain ⟨r,hr,ha⟩ := small_due hh hc hs' hp hd
  obtain ⟨r',hr',ha'⟩ := small_due hh hc ht' hp hd
  obtain ⟨j,u,hu,hv⟩ := ha _ (lt_min hr hr') (min_le_left _ _)
  obtain ⟨j',u',hu',hv'⟩ := ha' _ (lt_min hr hr') (min_le_right _ _)
  obtain rfl := unique_due hh hs (lt_min hr hr') hu hu'
  linarith [abs_sub_le s (y ⬝ᵥ u) t,abs_sub_comm s (y ⬝ᵥ u)]

end Erdos104.N
