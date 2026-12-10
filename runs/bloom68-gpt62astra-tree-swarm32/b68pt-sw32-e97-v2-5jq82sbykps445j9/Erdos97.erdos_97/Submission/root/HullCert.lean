import Submission.HullPart0
import Submission.HullPart1
import Submission.HullPart2
import Submission.HullPart3
import Submission.HullPart4
import Submission.HullPart5
import Submission.HullPart6
import Submission.HullPart7
import Submission.TorusBridge
import Submission.CyclicHull

/-! # The torus sites are in strictly convex position

Two chains of 2048 edges have opposite directions of horizontal travel.  The
integer certificate proves that every turn stays strictly positive even after
allowing for the error in the fixed-point coordinates.
-/
namespace Torus97
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem section_all (k : Fin 64) : sectionCheck k.val = true := by
  fin_cases k
  · exact block00
  · exact block01
  · exact block02
  · exact block03
  · exact block04
  · exact block05
  · exact block06
  · exact block07
  · exact block08
  · exact block09
  · exact block10
  · exact block11
  · exact block12
  · exact block13
  · exact block14
  · exact block15
  · exact block16
  · exact block17
  · exact block18
  · exact block19
  · exact block20
  · exact block21
  · exact block22
  · exact block23
  · exact block24
  · exact block25
  · exact block26
  · exact block27
  · exact block28
  · exact block29
  · exact block30
  · exact block31
  · exact block32
  · exact block33
  · exact block34
  · exact block35
  · exact block36
  · exact block37
  · exact block38
  · exact block39
  · exact block40
  · exact block41
  · exact block42
  · exact block43
  · exact block44
  · exact block45
  · exact block46
  · exact block47
  · exact block48
  · exact block49
  · exact block50
  · exact block51
  · exact block52
  · exact block53
  · exact block54
  · exact block55
  · exact block56
  · exact block57
  · exact block58
  · exact block59
  · exact block60
  · exact block61
  · exact block62
  · exact block63

private theorem local_ok (j : ℕ) (hj : j < 4096) : localCheck j = true := by
  have h := section_all ⟨j/64, by omega⟩
  change certCheck localCheck 6 (j / 64 * 64) = true at h
  exact certCheck_sound localCheck h (by omega) (by norm_num; omega)

private theorem facts (j : ℕ) (hj : j < 4096) :
    E97Cert.turnMargin midX midY uncertainty j ∧
    (if j<2048 then 2*uncertainty < midX (j+1)-midX j else 2*uncertainty < -(midX (j+1)-midX j)) ∧
     (posAt j) < 4096 ∧ rawAt (posAt j) = j := by
  simpa only [localCheck, decide_eq_true_eq, E97Cert.turnMargin, midX, midY] using local_ok j hj

private theorem covers (x : Ix) : ∃ i < 4096, idx i = x := by
  obtain ⟨_, _, hi, hh⟩ := facts (encode x) (encode_lt x)
  exact ⟨_, hi, by rw [idx, hh, decode_encode]⟩

private theorem bound_coord {x : ℝ} {u : ℤ} (h : |x - (u:ℝ)/(scale:ℝ)| ≤ 1/(10:ℝ)^200) :
    |(scale:ℝ)*x-u| ≤ (uncertainty:ℝ) := by
  have hp : (0:ℝ) < (scale:ℝ) := by unfold scale; positivity
  have hh := mul_le_mul_of_nonneg_left h hp.le
  rw [← abs_of_pos hp, ← abs_mul] at hh
  rw [abs_of_pos hp, mul_sub, show ((scale : ℝ) * ((u:ℝ)/(scale:ℝ))) = (u:ℝ) by field_simp [hp.ne']] at hh
  apply hh.trans_eq
  norm_num [scale, uncertainty]

theorem exposed_of_site_error (p : Ix → ℂ)
    (h : ∀ t, ‖p t - cvt (siteI t)‖ ≤ 1/(10:ℝ)^200) : Exposed p := by
  let w : ℕ → ℂ := fun k => p (idx k)
  have hw (j : ℕ) : ‖w j - cvt (mid j)‖ ≤ 1/(10:ℝ)^200 := by simpa [w, mid_eq] using h (idx j)
  have hx (j : ℕ) : |(scale:ℝ)*(w j).re-midX j| ≤ (uncertainty:ℝ) :=
    bound_coord ((Complex.abs_re_le_norm _).trans (hw j))
  have hy (j : ℕ) : |(scale:ℝ)*(w j).im-midY j| ≤ (uncertainty:ℝ) :=
    bound_coord ((Complex.abs_im_le_norm _).trans (hw j))
  have hD : (0:ℝ) < (scale:ℝ) := by unfold scale; positivity
  have H := E97Cert.cyclic_exposed 2048 (by decide) w (by rfl)
    (fun k hk => E97Cert.increase_of_margin hD _ _ _ (hx k) (hx (k+1)) (by simpa [hk] using (facts k (by omega)).2.1))
    (fun k hl hk => E97Cert.increase_of_margin hD _ _ _ (hx (k+1)) (hx k) (by simpa [Nat.not_lt.mpr hl, neg_sub] using (facts k hk).2.1))
    (fun k hk => E97Cert.triple_of_margin hD midX midY uncertainty k (fun j _ _ => hx j) (fun j _ _ => hy j) ((facts k (by omega)).1))
  intro x
  obtain ⟨i, hi, rfl⟩ := covers x
  obtain ⟨u,v, hs⟩ := H i hi
  refine ⟨u,v,?_⟩
  intro y hne
  obtain ⟨j,hj,rfl⟩ := covers y
  exact hs j hj (fun e => hne (congrArg idx e))

end Torus97
