import Submission.Proof.Near3.Euler
import Submission.Proof.Near3.Secants
import Submission.Proof.Sharp25

/-! Sieve profile adapter on the sharp actual-interval comparison signatures. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

noncomputable section
namespace LSGlob
open Real Set
private def U (s : ℝ) := if 1/2≤ s then F s else 2/s
private lemma Ueq {s:ℝ} (hs : 1/2≤ s) : U s=F s := if_pos hs
private lemma f_low {s:ℝ} (h : s≤2) : f s=0 := (LSProfile.low_profile (n:=⌈s⌉₊) h).1

def actual_profiles : Actual25.LinearData (Real.exp (-Real.eulerMascheroniConstant)) where
  lo := f
  hi := U
  secant := by
    intro u x hx hu
    rw [Ueq (show 1/2≤u-1 by linarith),Ueq (show 1/2≤u by linarith),Ueq (show 1/2≤x by linarith)]; exact backward_secants hx hu
  shift := by
    obtain ⟨D,hD,h⟩ := shift_control; refine ⟨D,hD,?_⟩
    intro u v hu hv; obtain ⟨hl,hh⟩ := h hu hv
    rw [Ueq (show 1/2≤v by linarith only [hu,(abs_le.mp hv).1]),Ueq (show 1/2≤u-1 by linarith)]; exact ⟨hl,hh⟩
  sandwich := by
    intro s hs; rw [Ueq (by linarith : 1/2≤ s),←constant_eq_euler]; exact lim_sandwich (by linarith)
  below := by
    intro s hs h2; refine ⟨f_low h2.le,?_⟩
    by_cases h : 1/2≤ s
    · rw [Ueq h,eq_div_iff hs.ne',mul_comm]; exact (base h h2.le).2
    · exact if_neg h
  middle := fun s hs => sf_small hs.1 hs.2

end LSGlob
#print axioms LSGlob.actual_profiles
