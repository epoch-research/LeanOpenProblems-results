import Submission.Sel.SeamGeometry
import Submission.Sel.SeamChart

/-! Smooth marked phases for the three remote sites and their uniform open-mask tests. -/
namespace HNSel.Seam
open Sharp Set Filter Metric ComplexConjugate
open scoped Topology ContDiff
noncomputable section

lemma sub_step (s : Pure) (b : Bool) (x : ℝ) : x-sixth ∈ arc s (!b) ↔ x ∈ arc s b := by
  simpa using (arc_step s (!b) (x-sixth)).symm
lemma even_step (s : Pure) (b : Bool) (x : ℝ) : x+(sixth+sixth) ∈ arc s b ↔ x ∈ arc s b := by
  simpa [← add_assoc] using (arc_step s (!b) (x+sixth)).trans (arc_step s b x)
lemma sub_even (s : Pure) (b : Bool) (x : ℝ) : x-(sixth+sixth) ∈ arc s b ↔ x ∈ arc s b := by
  simpa using (even_step s b (x-(sixth+sixth))).symm

def remotePath (i : Fin 3) (u : ℝ) := 1+phase u*arm i
@[fun_prop] lemma smooth_remote {n : ℕ∞ω} (i : Fin 3) : ContDiff ℝ n (remotePath i) := by unfold remotePath; fun_prop
lemma remote_zero (i : Fin 3) : remotePath i 0 = phase (mAng i)+phase (rAng i) := by simp [remotePath,arm,base]; abel

def remoteChart (i : Fin 3) := chart (mAng i) (rAng i) (transverse i)
/-- `markShift 0,1,2` are respectively `h,l,k` in the middle-seam chart. -/
def markShift (i : Fin 3) (u : ℝ) := ((remoteChart i).inv (remotePath i u)).1 - mAng i
def rest (i : Fin 3) (u : ℝ) := ((remoteChart i).inv (remotePath i u)).2
lemma mark_zero (i : Fin 3) : markShift i 0=0 := by simp [markShift,remote_zero,Chart.center]
lemma rest_zero (i : Fin 3) : rest i 0=rAng i := by simp [rest,remote_zero,Chart.center]
lemma mark_analytic (i : Fin 3) : AnalyticAt ℝ (markShift i) 0 := by
  apply ContDiffAt.analyticAt
  have h := (remoteChart i).smooth; rw [← remote_zero] at h
  exact ((h.comp 0 (smooth_remote i).contDiffAt).fst).sub contDiffAt_const
lemma mark_smooth (i : Fin 3) : ContDiffAt ℝ 2 (markShift i) 0 := (mark_analytic i).contDiffAt
lemma rest_cont (i : Fin 3) : ContinuousAt (rest i) 0 := by
  have h := (remoteChart i).smooth; rw [← remote_zero] at h
  exact ((h.comp 0 (smooth_remote i).contDiffAt).snd).continuousAt
lemma mark_deriv (i : Fin 3) : HasStrictDerivAt (markShift i) (velocity i) 0 := by
  have h : HasStrictDerivAt (remotePath i) (Complex.I*arm i) 0 := by
    exact (((ph_strict 0).mul_const (arm i)).const_add 1).congr_deriv (by simp only [ph_zero,mul_one])
  unfold markShift velocity; simp only [sub_eq_add_neg]
  exact ((remoteChart i).velocity (remote_zero i) h).add_const (-mAng i)

lemma mark_sum (i : Fin 3) : ∀ᶠ u in 𝓝 (0:ℝ),
    phase (markShift i u + mAng i)+phase (rest i u) = remotePath i u ∧
    det (phase (markShift i u+mAng i)) (phase (rest i u)) ≠ 0 := by
  have ht : Tendsto (remotePath i) (𝓝 0) (𝓝 (phase (mAng i)+phase (rAng i))) := remote_zero i ▸ (smooth_remote (n := 2) i).continuous.tendsto 0
  have hdet : ContinuousAt (fun u => det (phase (markShift i u+mAng i)) (phase (rest i u))) 0 := by
    unfold det; have hm := (mark_smooth i).continuousAt; have hr := rest_cont i; fun_prop
  filter_upwards [ht.eventually (remoteChart i).right,hdet.eventually_ne (by simpa only [mark_zero,zero_add] using (show det (phase (mAng i)) (phase (rest i 0)) ≠ 0 by rw [rest_zero]; exact transverse i))] with u h1 h2
  exact ⟨by simpa only [markShift,rest,sub_add_cancel,pairSum] using h1,h2⟩

def testBit (d₁ d₂ : Bool) (i : Fin 3) := match i.val with | 0 => d₂ | 1 => !d₂ | _ => d₁

lemma marked_arc {s : Pure} {x : ℝ} {b : Bool} (hx : x ∈ arc s b) (i : Fin 3) :
    x+mAng i ∈ arc s (!b) := by
  fin_cases i <;> first | exact (arc_step s b x).mpr hx | simpa [mAng,← sub_eq_add_neg] using (sub_step s b x).mpr hx

lemma residual_arc {s : Pure} {x : ℝ} {d₁ d₂ : Bool}
    (h₁ : x+sharpKappa ∈ arc s d₁) (h₂ : x+2*sharpKappa ∈ arc s d₂) (i : Fin 3) :
    x+rAng i ∈ arc s (testBit d₁ d₂ i) := by
  fin_cases i
  · simpa only [rAng,testBit,add_sub_assoc] using (sub_even s d₂ _).mpr h₂
  · simpa only [rAng,testBit,add_sub_assoc] using (sub_step s d₂ _).mpr h₂
  · exact h₁

/-- Uniformity in both the base angle and the twist; the fixed signs refer only to
`x+κ,x+2κ`, not to a choice of values at border points. -/
theorem remote_tests {s : Pure} {x : ℝ} {d₁ d₂ : Bool}
    (h₁ : x+sharpKappa ∈ arc s d₁) (h₂ : x+2*sharpKappa ∈ arc s d₂) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (x,0), ∀ i, p.1+markShift i p.2 ∈ arc s (testBit d₁ d₂ i) →
      phase p.1+phase (p.1+p.2)*arm i ∈ interior s.mask := by
  apply eventually_all.mpr; intro i
  have ht : Tendsto (fun p : ℝ × ℝ => p.1+rest i p.2) (𝓝 (x,0)) (𝓝 (x+rAng i)) := by
    rw [← rest_zero i]; exact (continuous_fst.tendsto (x,(0:ℝ))).add ((rest_cont i).tendsto.comp (continuous_snd.tendsto (x,(0:ℝ))))
  filter_upwards [ht.eventually ((arc_open s _).mem_nhds (residual_arc h₁ h₂ i)),
    (continuous_snd.tendsto (x,(0:ℝ))).eventually (mark_sum i)] with p hr ⟨h,hd⟩ hm
  have hma := marked_arc hm i
  have hdet : det (phase (p.1+markShift i p.2+mAng i)) (phase (p.1+rest i p.2)) ≠ 0 := by
    rw [det_ph] at hd ⊢; convert hd using 2; ring
  have H := inner_regular hr (by simpa [add_assoc] using hma : p.1+(markShift i p.2+mAng i) ∈ arc s (!(testBit d₁ d₂ i))) (by
    rw [det_swap]; simpa [← add_assoc] using neg_ne_zero.mpr hdet)
  rw [ph_add p.1,ph_add p.1,← mul_add,add_comm (phase (rest i p.2)),h,remotePath,mul_add,mul_one,← mul_assoc,← ph_add] at H
  exact H

end
end HNSel.Seam
