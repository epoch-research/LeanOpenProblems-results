import Submission.Radial.SubspProjection

/-!
# Continuous subspaces for lines in the plane

The determinant condition on `d, e : ℂ` says their real lines are transverse. The
product of the two continuous projections is then the full-plane continuous projection.
-/

namespace Erdos508.Radial

noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (T : Action ℂ H)

/-- Restrict plane translations to the ordinary real axis, with parameter `t : ℝ`. -/
def realLine : Action ℝ H where
  op t := T.op (t : ℂ)
  op_zero v := by simp
  op_add x y v := by simp [T.op_add]

@[simp] theorem realLine_op (t : ℝ) : (realLine T).op t = T.op (t : ℂ) := rfl

/-- Translation along the direction `d`, with line parameter `t ↦ d * t`. -/
def lineAction (d : ℂ) : Action ℝ H where
  op t := T.op (d * (t : ℂ))
  op_zero v := by simp
  op_add x y v := by simp [mul_add, T.op_add]

@[simp] theorem lineAction_op (d : ℂ) (t : ℝ) :
    (lineAction T d).op t = T.op (d * (t : ℂ)) := rfl

theorem isCVec_lineAction (d : ℂ) {v : H} (hv : IsCVec T v) : IsCVec (lineAction T d) v :=
  Continuous.comp hv (continuous_const.mul Complex.continuous_ofReal)

/-- Triangle inequality for composing two independently varying translations. The two
summands on the right are evaluated at the *same* test vector `v`. -/
private theorem dist_op_add_le (v : H) (a b c d : ℂ) :
    dist (T.op (a + b) v) (T.op (c + d) v) ≤
      dist (T.op a v) (T.op c v) + dist (T.op b v) (T.op d v) := calc
  _ ≤ dist (T.op (a + b) v) (T.op (c + b) v) + dist (T.op (c + b) v) (T.op (c + d) v) :=
    dist_triangle _ _ _
  _ = _ := by
    congr 1
    · rw [add_comm a b, add_comm c b, T.op_add, T.op_add, (T.op b).dist_map]
    · rw [T.op_add, T.op_add, (T.op c).dist_map]

/-- Continuous vectors on two transverse lines are continuous on the plane. Use
continuous real coordinates in the basis `(d,e)` and the isometric triangle inequality;
no joint continuity of the action on arbitrary vectors is assumed. -/
theorem isCVec_of_transverse {d e : ℂ} (hde : d.re * e.im - d.im * e.re ≠ 0) {v : H}
    (hd : IsCVec (lineAction T d) v) (he : IsCVec (lineAction T e) v) : IsCVec T v := by
  let f (z : ℂ) : ℝ := (z.re * e.im - z.im * e.re) / (d.re * e.im - d.im * e.re)
  let g (z : ℂ) : ℝ := (d.re * z.im - d.im * z.re) / (d.re * e.im - d.im * e.re)
  have hsum (z : ℂ) : d * (f z : ℂ) + e * (g z : ℂ) = z := by
    apply Complex.ext <;>
      simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, sub_zero, zero_add, f, g, ← mul_div_assoc, ← add_div] <;>
      apply (div_eq_iff hde).mpr <;> ring
  have hc₁ : Continuous (fun z => T.op (d * (f z : ℂ)) v) :=
    Continuous.comp hd (show Continuous f by dsimp [f]; fun_prop)
  have hc₂ : Continuous (fun z => T.op (e * (g z : ℂ)) v) :=
    Continuous.comp he (show Continuous g by dsimp [g]; fun_prop)
  apply Metric.continuous_iff'.mpr
  intro z ε hε
  filter_upwards [Metric.continuous_iff'.mp hc₁ z (ε / 2) (half_pos hε),
    Metric.continuous_iff'.mp hc₂ z (ε / 2) (half_pos hε)] with y hy₁ hy₂
  have hle := dist_op_add_le T v (d * f y) (e * g y) (d * f z) (e * g z)
  rw [hsum, hsum] at hle
  exact hle.trans_lt ((add_lt_add hy₁ hy₂).trans_eq (add_halves ε))

/-- The intersection of two transverse line-continuous subspaces. -/
theorem lineAction_cSpace_inf {d e : ℂ} (hde : d.re * e.im - d.im * e.re ≠ 0) :
    (lineAction T d).cSpace ⊓ (lineAction T e).cSpace = T.cSpace := by
  ext v
  exact ⟨fun ⟨hd, he⟩ => isCVec_of_transverse T hde hd he,
    fun hv => ⟨isCVec_lineAction T d hv, isCVec_lineAction T e hv⟩⟩

variable [CompleteSpace H]

/-- A line projection commutes even with translations not on that line. -/
theorem line_cProj_op (d z : ℂ) (v : H) :
    (lineAction T d).cProj (T.op z v) = T.op z ((lineAction T d).cProj v) :=
  (lineAction T d).cProj_intertwine (lineAction T d) (T.op z) (Homeomorph.refl ℝ)
    (fun t w => T.op_comm z (d * t) w) v

/-- All the line projections commute with one another. -/
theorem line_cProj_comm (d e : ℂ) (v : H) :
    (lineAction T d).cProj ((lineAction T e).cProj v) =
      (lineAction T e).cProj ((lineAction T d).cProj v) :=
  (lineAction T d).cProj_comm_of_symmetric _ (lineAction T e).cProj_inner
    (fun t w => line_cProj_op T e (d * t) w) v

/-- On transverse lines the product is precisely the full-plane continuous projection. -/
theorem line_cProj_cProj_of_transverse {d e : ℂ} (hde : d.re * e.im - d.im * e.re ≠ 0) (v : H) :
    (lineAction T d).cProj ((lineAction T e).cProj v) = T.cProj v := by
  symm
  apply T.cProj_eq_of_decomp
  · apply isCVec_of_transverse T hde ((lineAction T d).isCVec_cProj _)
    rw [line_cProj_comm]
    exact (lineAction T e).isCVec_cProj _
  · intro w hw
    rw [inner_sub_left, (lineAction T d).cProj_inner,
      ((lineAction T d).cProj_eq_self_iff w).mpr (isCVec_lineAction T d hw),
      (lineAction T e).cProj_inner,
      ((lineAction T e).cProj_eq_self_iff w).mpr (isCVec_lineAction T e hw), sub_self]

/-- Distinct direction projections give mutually orthogonal components on the singular part. -/
theorem inner_line_cProj_eq_zero {d e : ℂ} (hde : d.re * e.im - d.im * e.re ≠ 0)
    (v : H) {w : H} (hw : IsSVec T w) :
    inner ℝ ((lineAction T d).cProj v) ((lineAction T e).cProj w) = 0 := by
  rw [(lineAction T d).cProj_inner, line_cProj_cProj_of_transverse T hde,
    (T.cProj_eq_zero_iff w).mpr hw, inner_zero_right]

end
end Erdos508.Radial
