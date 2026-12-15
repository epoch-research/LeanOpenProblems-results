import Submission.A.Vector

noncomputable section
namespace Erdos104.A
open Erdos104 D Cu
variable {p a c : Pt}

namespace FootProof

/-- Components along the unit vector in the direction of `u` and its quarter-turn. -/
private def Frame (u v : Pt) (x y : ℝ) : Prop :=
  dot u v = len u * x ∧ det u v = len u * y

variable {u v w : Pt} {x y s t : ℝ}

private theorem frame_exists (v : Pt) (hu : 0 < len u) : ∃ x y, Frame u v x y :=
  ⟨dot u v / len u, det u v / len u,
    (mul_div_cancel₀ _ hu.ne').symm, (mul_div_cancel₀ _ hu.ne').symm⟩

private theorem frame_sq (hu : 0 < len u) (hv : Frame u v x y) :
    sq v = x^2 + y^2 := by
  have h := det_dot u v
  rw [hv.1, hv.2, mul_pow, mul_pow, ← mul_add, sq_len v] at h
  exact (mul_left_cancel₀ (pow_ne_zero 2 hu.ne') h).symm

private theorem frame_axis (u : Pt) : Frame u u (len u) 0 := by
  constructor
  · rw [← pow_two, sq_len]; unfold dot sq; ring
  · unfold det; ring

private theorem frame_add (hv : Frame u v x y) (hw : Frame u w s t) :
    Frame u (v+w) (x+s) (y+t) := by
  constructor
  · rw [show dot u (v+w) = dot u v + dot u w by simp only [dot, Prod.fst_add, Prod.snd_add]; ring,
      hv.1, hw.1, mul_add]
  · rw [show det u (v+w) = det u v + det u w by simp only [det, Prod.fst_add, Prod.snd_add]; ring,
      hv.2, hw.2, mul_add]

private theorem frame_sub (hv : Frame u v x y) (hw : Frame u w s t) :
    Frame u (v-w) (x-s) (y-t) := by
  constructor
  · rw [show dot u (v-w) = dot u v - dot u w by simp only [dot, Prod.fst_sub, Prod.snd_sub]; ring,
      hv.1, hw.1, mul_sub]
  · rw [show det u (v-w) = det u v - det u w by simp only [det, Prod.fst_sub, Prod.snd_sub]; ring,
      hv.2, hw.2, mul_sub]

private theorem frame_rotate (hu : 0 < len u) (x y : ℝ) :
    Frame u ((x*u.1-y*u.2)/len u, (x*u.2+y*u.1)/len u) x y := by
  have h := sq_len u
  unfold sq at h
  constructor
  · simp only [dot]
    field_simp
    linear_combination -x * h
  · simp only [det]
    field_simp
    linear_combination -y * h

private theorem same_side {n : ℝ} (hn : 0 < n) (r : ℝ) :
    ∃ i : Bool, let x := min (n/2) 1
                let y := (if i then (1:ℝ) else -1) * Real.sqrt (1-x^2)
                x^2 + y^2 = 1 ∧ 0 ≤ r*y := by
  let x := min (n/2) 1
  have hx : 0 ≤ x := le_min (by positivity) zero_le_one
  have hx' : x ≤ 1 := min_le_right _ _
  have he := Real.sq_sqrt (show 0 ≤ 1-x^2 by nlinarith only [hx, hx'])
  rcases le_total 0 r with hr | hr
  · refine ⟨true, ?_⟩
    simp only [↓reduceIte, one_mul]
    exact ⟨by rw [he]; ring, mul_nonneg hr (Real.sqrt_nonneg _)⟩
  · refine ⟨false, ?_⟩
    simp only [Bool.false_eq_true, ↓reduceIte, neg_one_mul, neg_sq]
    exact ⟨by rw [he]; ring, mul_nonneg_of_nonpos_of_nonpos hr (neg_nonpos.mpr (Real.sqrt_nonneg _))⟩

/-- The two horizontal errors are controlled by the normalized miss, even when
    the two unit circles are disjoint and the horizontal component is clipped. -/
private theorem horizontal {n b x : ℝ} (hx : x = min (n/2) 1) (hb : -1 ≤ b) :
    |b+x| ≤ |n+2*b| ∧ |x-(b+n)| ≤ |n+2*b| := by
  by_cases h : n/2 ≤ 1
  · rw [hx, min_eq_left h]
    constructor <;> apply abs_le.mpr <;> constructor <;>
      linarith only [le_abs_self (n+2*b), neg_le_abs (n+2*b)]
  · rw [hx, min_eq_right (le_of_not_ge h)]
    constructor <;> apply abs_le.mpr <;> constructor <;>
      linarith only [le_abs_self (n+2*b), h, hb]

/-- With signs matched, both the perpendicular squared error and its product
    with the perpendicular coordinate of the observed point satisfy a linear bound. -/
private theorem vertical {b r x y z : ℝ} (hv : b^2 + r^2 = 1) (hw : x^2 + y^2 = 1)
    (hs : 0 ≤ r*y) (hz : |b+x| ≤ z) :
    (y-r)^2 ≤ 2*z ∧ |y-r| * |r| ≤ 2*z := by
  have hdiff : |b-x| ≤ 2 := by
    rw [← sq_le_sq₀ (abs_nonneg _) (by norm_num), sq_abs]
    linarith only [hv, hw, sq_nonneg (b+x), sq_nonneg y, sq_nonneg r]
  have hprod : |y-r| * |y+r| ≤ 2*z := by
    rw [← abs_mul, show (y-r)*(y+r) = (b-x)*(b+x) by linarith only [hv, hw], abs_mul]
    exact mul_le_mul hdiff hz (abs_nonneg _) (by norm_num)
  have h₁ : |y-r| ≤ |y+r| := sq_le_sq.mp (by linarith only [hs])
  have h₂ : |r| ≤ |y+r| := sq_le_sq.mp (by linarith only [hs, sq_nonneg y])
  rw [← sq_abs (y-r), pow_two]
  exact ⟨(mul_le_mul_of_nonneg_left h₁ (abs_nonneg _)).trans hprod,
    (mul_le_mul_of_nonneg_left h₂ (abs_nonneg _)).trans hprod⟩

private theorem estimates {n b r x y l : ℝ} (hn : 0 < n) (hd : n ≤ 3)
    (hv : b^2 + r^2 = 1) (hx : x = min (n/2) 1) (hw : x^2 + y^2 = 1)
    (hs : 0 ≤ r*y) (hl : 0 ≤ l) (hlq : l^2 = (x-(b+n))^2 + (y-r)^2) :
    l * (n*|r|) ≤ 20 * (n*|n+2*b|) ∧ l^2 * n ≤ 20 * (n*|n+2*b|) ∧
      ((x-n)^2 + (y-0)^2 = 1 ∨ (n*|r|)^2 ≤ 20 * (n*|n+2*b|)) := by
  have hb : |b| ≤ 1 := by
    rw [← sq_le_sq₀ (abs_nonneg _) zero_le_one, sq_abs]
    linarith only [hv, sq_nonneg r]
  have hr : |r| ≤ 1 := by
    rw [← sq_le_sq₀ (abs_nonneg _) zero_le_one, sq_abs]
    linarith only [hv, sq_nonneg b]
  obtain ⟨hbx, hdx⟩ := horizontal hx (abs_le.mp hb).1
  obtain ⟨hdy, hyr⟩ := vertical hv hw hs hbx
  have hz := abs_nonneg (n+2*b)
  rw [mul_left_comm (20:ℝ)]
  refine ⟨?_, ?_, ?_⟩
  · rw [mul_left_comm l]
    apply mul_le_mul_of_nonneg_left _ hn.le
    have hl' : l ≤ |x-(b+n)| + |y-r| := by
      rw [← sq_le_sq₀ hl (add_nonneg (abs_nonneg _) (abs_nonneg _)), hlq, add_sq, sq_abs, sq_abs]
      linarith only [mul_nonneg (abs_nonneg (x-(b+n))) (abs_nonneg (y-r))]
    have hxr := mul_le_mul hdx hr (abs_nonneg _) hz
    linarith only [mul_le_mul_of_nonneg_right hl' (abs_nonneg r), hxr, hyr, hz]
  · rw [mul_comm (l^2)]
    apply mul_le_mul_of_nonneg_left _ hn.le
    have hu : |n+2*b| ≤ 5 := by
      rw [abs_le] at hb ⊢
      constructor <;> linarith only [hb, hd, hn]
    have hxx := mul_le_mul hdx (hdx.trans hu) (abs_nonneg _) hz
    rw [← pow_two, sq_abs] at hxx
    linarith only [hlq, hxx, hdy, hz]
  · by_cases h : n/2 ≤ 1
    · left
      rw [hx, min_eq_left h] at hw ⊢
      linarith only [hw]
    · right
      rw [hx, min_eq_right (le_of_not_ge h)] at hw
      have hy : y = 0 := sq_eq_zero_iff.mp (by linarith only [hw])
      rw [hy, zero_sub, neg_sq] at hdy
      rw [mul_pow, sq_abs, pow_two n, mul_assoc]
      apply mul_le_mul_of_nonneg_left _ hn.le
      linarith only [mul_le_mul_of_nonneg_right hd (sq_nonneg r), hdy, hz]

end FootProof
open FootProof

theorem near_foot (hd : len (a-c) ≤ 3) (hp : eqOne c p) (ht : 0 < ang p a c) :
  ∃ i : Bool, let q := foot a c i;
    eqOne a q ∧ len (q-p) * ang p a c ≤ 20 * miss a p ∧
    len (q-p)^2 * len (a-c) ≤ 20 * miss a p ∧
    (eqOne c q ∨ ang p a c ^2 ≤ 20 * miss a p) := by
  rw [len_sub a c] at hd
  have hdet : det (p-a) (p-c) = det (c-a) (p-c) := by
    simp only [det, Prod.fst_sub, Prod.snd_sub]; ring
  have hn : 0 < len (c-a) := by
    rw [ang, hdet] at ht
    have h := det_le (c-a) (p-c)
    rw [len_unit hp, mul_one] at h
    exact ht.trans_le h
  let n := len (c-a)
  obtain ⟨b, r, hv⟩ := frame_exists (p-c) hn
  have hvq : b^2 + r^2 = 1 := (frame_sq hn hv).symm.trans hp
  have hc := frame_axis (c-a)
  have hp' : Frame (c-a) (p-a) (b+n) r := by
    simpa only [sub_add_sub_cancel, add_zero] using frame_add hv hc
  have ha : ang p a c = n*|r| := by rw [ang, hdet, hv.2, abs_mul, abs_of_pos hn]
  have hm : miss a p = n*|n+2*b| := by
    rw [miss, frame_sq hn hp',
      show (b+n)^2 + r^2 - 1 = n*(n+2*b) by linarith only [hvq], abs_mul, abs_of_pos hn]
  obtain ⟨i, hw, hs⟩ := same_side hn r
  let x := min (n/2) 1
  let y := (if i then (1:ℝ) else -1) * Real.sqrt (1-x^2)
  let q := foot a c i
  have hq : Frame (c-a) (q-a) x y := by
    dsimp only [q, foot]
    rw [add_sub_cancel_left]
    exact frame_rotate hn x y
  have hqp : len (q-p)^2 = (x-(b+n))^2 + (y-r)^2 := by
    rw [sq_len]
    simpa only [sub_sub_sub_cancel_right] using frame_sq hn (frame_sub hq hp')
  have hqc : sq (q-c) = (x-n)^2 + (y-0)^2 := by
    simpa only [sub_sub_sub_cancel_right] using frame_sq hn (frame_sub hq hc)
  obtain ⟨h₁, h₂, h₃⟩ := estimates hn hd hvq (show x = _ from rfl) hw hs (len_nn _) hqp
  refine ⟨i, (frame_sq hn hq).trans hw, ?_⟩
  rw [ha, hm, len_sub a c]
  exact ⟨h₁, h₂, h₃.imp_left (fun h => hqc.trans h)⟩

end Erdos104.A
