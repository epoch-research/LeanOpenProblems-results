import Mathlib

/-! Square mesh subordinate to any open chart cover of the square. One common edge tube
at `(i,j)` contains either next endpoint; hence four edge walks of each face have tubes
in the same face chart, with no dependence of an edge tube on which face uses it. -/

noncomputable section
open Set Metric
namespace HNMesh

def box (b : ℝ) : Set ℂ := Complex.reProdIm (Icc (-b) b) (Icc (-b) b)

lemma isCompact_box (b : ℝ) : IsCompact (box b) := isCompact_Icc.reProdIm isCompact_Icc

/-- Material handed to the label-walk construction. Indices outside the square are dummies. -/
structure Mesh {ι : Type*} (U : ι → Set ℂ) where
  N : ℕ
  pos : 0 < N
  pt : ℕ → ℕ → ℂ
  inBox : ∀ i ≤ N, ∀ j ≤ N, pt i j ∈ box 10
  left : ∀j, (pt 0 j).re = -10
  right : ∀j, (pt N j).re = 10
  bottom : ∀i, (pt i 0).im = -10
  top : ∀i, (pt i N).im = 10
  tube : ℕ → ℕ → Set ℂ
  isOpen : ∀i j, IsOpen (tube i j)
  isConnected : ∀i j, IsConnected (tube i j)
  start : ∀i j, pt i j ∈ tube i j
  east : ∀i j, pt (i+1) j ∈ tube i j
  north : ∀i j, pt i (j+1) ∈ tube i j
  near : ∀i j, tube i j ⊆ ball (pt i j) (1/4)
  tube_inBox : ∀i ≤ N, ∀j ≤ N, tube i j ⊆ box 12
  chart : ℕ → ℕ → ι
  baseSub : ∀i < N, ∀j < N, tube i j ⊆ U (chart i j)
  eastSub : ∀i < N, ∀j < N, tube (i+1) j ⊆ U (chart i j)
  northSub : ∀i < N, ∀j < N, tube i (j+1) ⊆ U (chart i j)

def w (N : ℕ) : ℝ := 20 / N
def point (N i j : ℕ) : ℂ := ⟨-10 + i * w N, -10 + j * w N⟩

lemma w_pos {N : ℕ} (hn : 0 < N) : 0 < w N := by unfold w; positivity

lemma coord_max {N : ℕ} (hn : 0 < N) : (N:ℝ)*w N = 20 := by
  unfold w; field_simp [ne_of_gt (show 0 < (N:ℝ) by exact_mod_cast hn)]

lemma point_box {N : ℕ} (hn : 0<N) {i j : ℕ} (hi : i ≤ N) (hj : j ≤ N) :
    point N i j ∈ box 10 := by
  have hw := (w_pos hn).le
  have hc (k : ℕ) (hk : k≤N) : -10 ≤ -10 + k * w N ∧ -10 + k*w N ≤ 10 := by
    have hk' : (k:ℝ) ≤ N := by exact_mod_cast hk
    have := (mul_le_mul_of_nonneg_right hk' hw).trans_eq (coord_max hn)
    constructor <;> linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) hw]
  exact ⟨hc i hi, hc j hj⟩

lemma dist_east (N i j : ℕ) : dist (point N (i+1) j) (point N i j) ≤ w N := by
  have hw : 0 ≤ w N := by unfold w; positivity
  rw [dist_eq_norm]
  calc
    _ ≤ |((point N (i+1) j) - point N i j).re|+|((point N (i+1) j)-point N i j).im| :=
      Complex.norm_le_abs_re_add_abs_im _
    _ = _ := by simp [point, add_mul, abs_of_nonneg hw]

lemma dist_north (N i j : ℕ) : dist (point N i (j+1)) (point N i j) ≤ w N := by
  have hw : 0 ≤ w N := by unfold w; positivity
  rw [dist_eq_norm]
  calc
    _ ≤ |((point N i (j+1)) - point N i j).re|+|((point N i (j+1))-point N i j).im| :=
      Complex.norm_le_abs_re_add_abs_im _
    _ = _ := by simp [point, add_mul, abs_of_nonneg hw]

lemma ball_near_box {x : ℂ} (hx : x ∈ box 10) : ball x (1/4) ⊆ box 12 := by
  rintro z hz
  have h := mem_ball.mp hz
  rw [dist_eq_norm] at h
  obtain ⟨hr1,hr2⟩ := abs_lt.mp ((Complex.abs_re_le_norm (z-x)).trans_lt h)
  obtain ⟨hi1,hi2⟩ := abs_lt.mp ((Complex.abs_im_le_norm (z-x)).trans_lt h)
  change (_ ≤ x.re ∧ x.re ≤ _) ∧ _ ≤ x.im ∧ x.im ≤ _ at hx
  change (_ ≤ z.re ∧ z.re ≤ _) ∧ _ ≤ z.im ∧ z.im ≤ _
  simp only [Complex.sub_re, Complex.sub_im] at *
  obtain ⟨⟨a,b⟩,c,d⟩ := hx
  constructor <;> constructor <;> linarith

theorem exists_mesh {ι : Type*} (U : ι → Set ℂ) (ho : ∀a, IsOpen (U a))
    (hc : box 10 ⊆ ⋃ a, U a) : Nonempty (Mesh U) := by
  classical
  obtain ⟨δ, hd, hU⟩ := lebesgue_number_lemma_of_metric (isCompact_box 10) ho hc
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt (div_pos (lt_min hd (by norm_num : (0:ℝ) < 1/4)) (by norm_num : (0:ℝ)<100))
  let N := n+1
  have hN : 0<N := Nat.succ_pos _
  have hw : 0 < w N := w_pos hN
  have hw' : w N = 20 * (1/((n:ℝ)+1)) := by simp [w,N,div_eq_mul_inv]
  have h3 : 3 * w N ≤ δ := by
    rw [hw']; linarith [min_le_left δ (1/4 : ℝ)]
  have h2 : 2 * w N ≤ 1/4 := by
    rw [hw']; linarith [min_le_right δ (1/4 : ℝ)]
  let V (i j : ℕ) := ball (point N i j) (2*w N)
  have cov (i j : ℕ) : ∃a, ball (point N (min i N) (min j N)) δ ⊆ U a :=
    hU _ (point_box hN (min_le_right i N) (min_le_right j N))
  choose chart hchart using cov
  have sub (i j : ℕ) (hi : i ≤ N) (hj : j ≤ N) : ball (point N i j) δ ⊆ U (chart i j) := by
    simpa [min_eq_left hi, min_eq_left hj] using hchart i j
  have subnear {x y : ℂ} (h : dist y x ≤ w N) : ball y (2*w N) ⊆ ball x δ := by
    intro z hz; apply mem_ball.mpr
    linarith [dist_triangle z y x, mem_ball.mp hz]
  refine ⟨⟨N,hN,point N,fun _ hi _ hj => point_box hN hi hj,
    fun _ => by simp [point],fun _ => by norm_num [point,coord_max hN],
    fun _ => by simp [point],fun _ => by norm_num [point,coord_max hN],
    V,fun _ _ => isOpen_ball,fun _ _ => isConnected_ball (by positivity : 0 < 2 * w N),
    fun _ _ => mem_ball_self (by positivity : 0<2*w N),
    fun i j => mem_ball.mpr (lt_of_le_of_lt (dist_east N i j) (by linarith)),
    fun i j => mem_ball.mpr (lt_of_le_of_lt (dist_north N i j) (by linarith)),
    fun _ _ => ball_subset_ball h2,
    fun _ hi _ hj => (ball_subset_ball h2).trans (ball_near_box (point_box hN hi hj)),
    chart,fun _ hi _ hj => (subnear (by simp; exact hw.le)).trans (sub _ _ hi.le hj.le),
    fun i hi j hj => (subnear (dist_east N i j)).trans (sub _ _ hi.le hj.le),
    fun i hi j hj => (subnear (dist_north N i j)).trans (sub _ _ hi.le hj.le)⟩⟩

namespace Mesh
variable {ι : Type*} {U : ι → Set ℂ} (M : Mesh U)

/-- Auxiliary notion: the tag representative is near a point in the edge path's tube. -/
def Near (i j : ℕ) (r : ℂ) : Prop := ∃ z ∈ M.tube i j, dist r z ≤ 3/2

theorem Near.dist_lt_two {i j : ℕ} {r : ℂ} (h : M.Near i j r) : dist r (M.pt i j) < 2 := by
  obtain ⟨z, hz,hr⟩ := h
  linarith [mem_ball.mp (M.near i j hz), dist_triangle r z (M.pt i j)]

theorem Near.left_re {j : ℕ} {r : ℂ} (h : M.Near 0 j r) : r.re < -8 := by
  have hd := (Complex.abs_re_le_norm (r-M.pt 0 j)).trans_lt (by simpa [dist_eq_norm] using h.dist_lt_two M)
  rw [Complex.sub_re, M.left, abs_lt] at hd
  linarith

theorem Near.right_re {j : ℕ} {r : ℂ} (h : M.Near M.N j r) : 8 < r.re := by
  have hd := (Complex.abs_re_le_norm (r-M.pt M.N j)).trans_lt (by simpa [dist_eq_norm] using h.dist_lt_two M)
  rw [Complex.sub_re, M.right, abs_lt] at hd
  linarith

theorem Near.top_im {i : ℕ} {r : ℂ} (h : M.Near i M.N r) : 8 < r.im := by
  have hd := (Complex.abs_im_le_norm (r-M.pt i M.N)).trans_lt (by simpa [dist_eq_norm] using h.dist_lt_two M)
  rw [Complex.sub_im, M.top, abs_lt] at hd
  linarith

theorem Near.bottom_im {i : ℕ} {r : ℂ} (h : M.Near i 0 r) : r.im < -8 := by
  have hd := (Complex.abs_im_le_norm (r-M.pt i 0)).trans_lt (by simpa [dist_eq_norm] using h.dist_lt_two M)
  rw [Complex.sub_im, M.bottom, abs_lt] at hd
  linarith

end Mesh
end HNMesh
