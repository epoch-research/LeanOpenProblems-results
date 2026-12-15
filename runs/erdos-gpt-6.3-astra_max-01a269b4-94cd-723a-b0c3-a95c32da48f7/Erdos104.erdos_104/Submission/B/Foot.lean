import Submission.B.Trio

noncomputable section
namespace Erdos104.B
open Erdos104 D A M W T Z H P L Filter Topology
variable {a : Frame} {τ : ℝ} {Y : Pulse a τ} {C : Pay} {F : ℕ → System} {z : Lens Y C F}

-- At the foot, the offset for slope n is b * (1 + m*n) / (1 + m^2).
private lemma foot_gap {b m : ℝ} (h : disk b m) (n : ℝ) :
    (m-n)^2 ≤ (1+n^2 - (b + (m-n)*footX b m)^2) * (1+m^2) := by
  have hm : 0 < 1+m^2 := by positivity
  have he : (b + (m-n)*footX b m) * (1+m^2) = b * (1+m*n) := by
    unfold footX
    field_simp
    ring
  apply le_of_mul_le_mul_right _ hm
  have hb := mul_le_mul_of_nonneg_right h (sq_nonneg (1+m*n))
  rw [← mul_pow, ← he] at hb
  linarith only [hb]

-- If c is outside the disk, the squared gap at p is at most twice
-- the boundary offset times the displacement from p to c.
private lemma gap_bound {n c : ℝ} (hn : |n| ≤ a.K) (hc : 1+n^2 ≤ c^2) (p : ℝ) :
    1+n^2 - p^2 ≤ |c-p| * (2*(a.K+1)) := by
  let s := Real.sqrt (1+n^2)
  have hs : s^2 = 1+n^2 := Real.sq_sqrt (by positivity)
  have hsK : s ≤ a.K+1 := (le_abs_self _).trans (bd_disk hs.le hn)
  have hsc : s ≤ |c| := (le_abs_self _).trans (sq_le_sq.mp (hs.le.trans hc))
  have he : s - |p| ≤ |c-p| :=
    (sub_le_sub_right hsc _).trans (abs_sub_abs_le_abs_sub c p)
  calc
    1+n^2 - p^2 ≤ (s - |p|) * (2*s) := by
      linarith only [hs, sq_abs p, sq_nonneg (s - |p|)]
    _ ≤ |c-p| * (2*(a.K+1)) :=
      mul_le_mul he (by gcongr) (by positivity) (abs_nonneg _)

private lemma offset_inside {b m n x : ℝ} (hb : disk b m) (hm : |m| ≤ a.K) (hn : |n| ≤ a.K)
    (hsep : 1 ≤ a.K * |m-n|)
    (hx : |x - footX b m| ≤ 1 / (4*a.K*(a.K+1)*(1+a.K^2))) :
    (b + (m-n)*x)^2 < 1+n^2 := by
  have hk : 0 < a.K := zero_lt_one.trans_le a.hk
  have hlt : |x - footX b m| * (2*(a.K+1)) * (1+a.K^2) < |m-n| := by
    apply lt_of_mul_lt_mul_left _ hk.le
    have hx' := (le_div_iff₀ (by positivity : 0 < 4*a.K*(a.K+1)*(1+a.K^2))).mp hx
    linarith only [hx', hsep]
  have hmn : 0 < |m-n| := lt_of_le_of_lt (by positivity) hlt
  let p := b + (m-n)*footX b m
  have he : |b + (m-n)*x - p| = |m-n| * |x - footX b m| := by
    rw [← abs_mul]
    congr 1
    unfold p
    ring
  have hmK : 1+m^2 ≤ 1+a.K^2 := by
    have hm' := pow_le_pow_left₀ (abs_nonneg _) hm 2
    rwa [sq_abs, ← add_le_add_iff_left 1] at hm'
  by_contra! hc
  apply (foot_gap hb n).not_gt
  calc
    (1+n^2 - p^2) * (1+m^2) ≤ |b + (m-n)*x - p| * (2*(a.K+1)) * (1+a.K^2) :=
      mul_le_mul (gap_bound hn hc p) hmK (by positivity) (by positivity)
    _ = |m-n| * (|x - footX b m| * (2*(a.K+1)) * (1+a.K^2)) := by rw [he]; ring
    _ < |m-n| * |m-n| := mul_lt_mul_of_pos_left hlt hmn
    _ = (m-n)^2 := by rw [← pow_two, sq_abs]

theorem near_foot (a : Frame) : ∃ r : ℝ, 0 < r ∧ ∀ {τ : ℝ} {Y : Pulse a τ} {C F}
    {z : Lens Y C F} {l : Line z} {t : Trio z}, central l → Along t l →
    |t.pt.1 - footX l.b l.m| ≤ r → ∀ j : R, (t.lines j).role ≠ l.role →
      (t.lines j).b^2 < 1 + (t.lines j).m^2 := by
  have hk : 0 < a.K := zero_lt_one.trans_le a.hk
  refine ⟨1 / (4*a.K*(a.K+1)*(1+a.K^2)), by positivity, ?_⟩
  intro τ Y C F z l t hl ha hx j hj
  have hi := t.inc l.role
  rw [ha.data.1, ha.data.2.1] at hi
  have he : (t.lines j).b = l.b + (l.m - (t.lines j).m) * t.pt.1 := by
    linarith only [hi, t.inc j]
  rw [he]
  exact offset_inside hl.disk l.mag (t.lines j).mag (Line.sep hj.symm) hx

theorem central_of {l : Line z} (hl : l.Active) (hd : l.b^2 < 1+l.m^2) : central l := by
  have ht := (l.intercept.pow 2).eventually_lt ((l.slope.pow 2).const_add 1) hd
  filter_upwards [l.mem, hl, ht] with i hi ha h
  exact mem_center.mpr ⟨hi, h.le, ha⟩

end Erdos104.B
