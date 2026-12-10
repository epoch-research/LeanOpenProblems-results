import Submission.R970.MeshCells12

/-! # Fixed-power mesh: a single finite-parameter check for the entire height window. -/
namespace Forced12
open Filter Real
noncomputable section

def mesh (Cg L : ℝ) := L^(-Cg)
def floorY (L : ℝ) := L^(3/100:ℝ)
def ceilY (L : ℝ) := L^(8/100:ℝ)

/-- Four corners suffice: check the power window once, not separately at each visited state. -/
structure ScaleOK (C d Cg L : ℝ) : Prop where
  lo_pos : 0 < floorY L
  meshpos : 0 < mesh Cg L
  room : mesh Cg L ≤ d*floorY L
  broad : 4*C ≤ (2*d)*floorY L
  loss : (1+ceilY L/mesh Cg L)*exp (-(13/100)*((39/100)*floorY L)) ≤ d/2

lemma ScaleOK.at_height {C d Cg L : ℝ} (h : ScaleOK C d Cg L) (hd : 0 ≤ d) {Y : ℝ}
    (hl : floorY L ≤ Y) (hu : Y ≤ ceilY L) : Ready C d (mesh Cg L) Y := by
  have hy := h.lo_pos.trans_le hl
  refine ⟨hy,h.meshpos,h.room.trans (mul_le_mul_of_nonneg_left hl hd),
    h.broad.trans (mul_le_mul_of_nonneg_left hl (by positivity)),le_trans ?_ h.loss⟩
  apply mul_le_mul (add_le_add_right (div_le_div_of_nonneg_right hu h.meshpos.le) _) (exp_le_exp.mpr ?_)
    (exp_pos _).le (add_nonneg zero_le_one (div_nonneg (hy.le.trans hu) h.meshpos.le))
  linarith only [hl]

theorem eventually_scaleOK (C : ℝ) {d Cg : ℝ} (hd : 0 < d) (hg : 0 ≤ Cg) :
    ∀ᶠ L : ℝ in atTop, ScaleOK C d Cg L := by
  have hf : Tendsto floorY atTop atTop := tendsto_rpow_atTop (by norm_num)
  have hlim := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((Cg+1)/(3/100))
    ((13/100)*(39/100)) (by norm_num)).comp hf
  filter_upwards [eventually_ge_atTop (1:ℝ),hf.eventually_ge_atTop (1/d),
    hf.eventually_ge_atTop (4*C/(2*d)),hlim.eventually_le_const (show 0 < d/4 by positivity)] with L hL hroom hwidth herr
  have hL0 : 0 < L := by linarith
  have hy0 : 0 < floorY L := Real.rpow_pos_of_pos hL0 _
  have hη : 0 < mesh Cg L := Real.rpow_pos_of_pos hL0 _
  have hη1 : mesh Cg L ≤ 1 := by
    simpa [mesh] using rpow_le_rpow_of_exponent_le hL (show -Cg ≤ 0 by linarith)
  refine ⟨hy0,hη,hη1.trans ?_,?_,?_⟩
  · linarith only [(div_le_iff₀ hd).mp hroom]
  · linarith only [(div_le_iff₀ (by positivity : 0 < 2*d)).mp hwidth]
  have hY : ceilY L ≤ L := by simpa [ceilY] using rpow_le_rpow_of_exponent_le hL (by norm_num : (8/100:ℝ) ≤ 1)
  have hpoly : 1+ceilY L/mesh Cg L ≤ 2*L^(Cg+1) := by
    have hdiv := div_le_div_of_nonneg_right hY hη.le
    have he : L/mesh Cg L = L^(Cg+1) := by rw [mesh,rpow_neg hL0.le,div_inv_eq_mul,rpow_add_one hL0.ne',mul_comm]
    rw [he] at hdiv
    linarith only [hdiv,one_le_rpow hL (by linarith : 0 ≤ Cg+1)]
  have hsmall : L^(Cg+1)*exp (-((13/100)*(39/100))*floorY L) ≤ d/4 := by
    change (floorY L)^((Cg+1)/(3/100))*_ ≤ _ at herr
    rw [floorY,← Real.rpow_mul hL0.le,show (3/100:ℝ)*((Cg+1)/(3/100)) = Cg+1 by ring] at herr
    exact herr
  have hmul := mul_le_mul_of_nonneg_right hpoly (exp_pos (-((13/100)*(39/100))*floorY L)).le
  rw [show -(13/100)*((39/100)*floorY L) = -((13/100)*(39/100))*floorY L by ring]
  linarith only [hmul,hsmall]

theorem eventually_ready (C : ℝ) {d Cg : ℝ} (hd : 0 < d) (hg : 0 ≤ Cg) :
    ∀ᶠ L : ℝ in atTop, ∀ Y, floorY L ≤ Y → Y ≤ ceilY L → Ready C d (mesh Cg L) Y := by
  filter_upwards [eventually_scaleOK C hd hg] with L h Y hl hu using h.at_height hd.le hl hu

end
end Forced12
