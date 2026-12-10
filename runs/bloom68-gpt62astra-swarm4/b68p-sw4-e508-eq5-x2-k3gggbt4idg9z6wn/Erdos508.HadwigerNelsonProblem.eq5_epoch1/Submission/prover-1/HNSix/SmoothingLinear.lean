import Submission.HNSix.SmoothingProduct

/-! Weak line smoothing. We apply Riesz representation on the *test* side.
The resulting vector has continuous orbit, so can be paired directly with `Sing`. -/
noncomputable section
namespace HNSix
open Filter Topology
variable {G E : Type*} [AddCommGroup G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
local notation "⟪" x "," y "⟫" => inner ℝ x y

namespace TrRep

theorem move_inner (π : TrRep G E) (a : G) (b v : E) :
    ⟪π.U a b, v⟫ = ⟪b, π.U (-a) v⟫ := by
  simpa only [← π.add, add_neg_cancel, π.zero] using (π.U a).inner_map_map b (π.U (-a) v)

theorem inner_orbits (π : TrRep G E) (a b : G) (u v : E) :
    ⟪π.U a u, π.U b v⟫ = ⟪u,π.U (b-a) v⟫ := by
  rw [π.move_inner, ← π.add, sub_eq_add_neg, add_comm (-a)]

theorem box_coeff (π : TrRep G E) (F : ℝ → G) (b v : E) {w : ℝ → ℝ} (hw : BoxFn w) :
    BoxFn (fun x => w x * ⟪b,π.U (F x) v⟫) :=
  hw.mul_bdd (‖b‖*‖v‖) fun x => by simpa only [LinearIsometryEquiv.norm_map] using abs_real_inner_le_norm b (π.U (F x) v)

end TrRep

namespace LocalVolume
variable (Λ : LocalVolume)

private theorem bound_coeff (π : TrRep G E) (F : ℝ → G) (b v : E) {w : ℝ → ℝ} {R C : ℝ}
    (hR : 0 ≤ R) (hC : 0 ≤ C) (H : ∀ x, |w x| ≤ C) (S : ∀ x, R < |x| → w x = 0) :
    |Λ.L (fun x => w x * ⟪b,π.U (F x) v⟫)| ≤ 2*R*C*‖b‖*‖v‖ := by
  rw [show 2*R*C*‖b‖*‖v‖ = 2*R*(C*(‖b‖*‖v‖)) by ring]
  apply Λ.abs_le R _ hR (by positivity) _ (fun x hx => by simp only [S x hx,zero_mul])
  intro x
  simp only [abs_mul]
  exact mul_le_mul (H x) (by simpa only [LinearIsometryEquiv.norm_map] using abs_real_inner_le_norm b (π.U (F x) v)) (abs_nonneg _) hC

variable [CompleteSpace E]

/-- Weak integration of weighted coefficients, with a continuous operator on the test side. -/
theorem exists_weakAdj (π : TrRep G E) (F : ℝ → G) {w : ℝ → ℝ} (hw : BoxFn w) :
    ∃ A : E → E, Continuous A ∧ ∀ b v, ⟪A b,v⟫ = Λ.L (fun t => w t * ⟪b,π.U (F t) v⟫) := by
  let B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ := LinearMap.mk₂ ℝ
    (fun b v => Λ.L (fun t => w t * ⟪b,π.U (F t) v⟫))
    (fun b c v => by simpa only [inner_add_left, mul_add] using Λ.add (π.box_coeff F b v hw) (π.box_coeff F c v hw))
    (fun a b v => by simp only [real_inner_smul_left, mul_left_comm (w _) a, smul_eq_mul,
                                Λ.smul a (π.box_coeff F b v hw)])
    (fun b v u => by simpa only [map_add, inner_add_right, mul_add] using Λ.add (π.box_coeff F b v hw) (π.box_coeff F b u hw))
    (fun a b v => by simp only [map_smul, real_inner_smul_right, mul_left_comm (w _) a,
                                smul_eq_mul, Λ.smul a (π.box_coeff F b v hw)])
  obtain ⟨R,C,hR,hC,H,S⟩ := hw
  let D := B.mkContinuous₂ (2*R*C) (fun b v => Λ.bound_coeff π F b v hR hC H S)
  exact ⟨fun b => (InnerProductSpace.toDual ℝ E).symm (D b),
    (InnerProductSpace.toDual ℝ E).symm.continuous.comp D.continuous,
    fun _ _ => InnerProductSpace.toDual_symm_apply⟩

omit [CompleteSpace E] in
private theorem norm_bound {u : E} {C : ℝ} (hC : 0 ≤ C) (H : ∀ v, ⟪u,v⟫ ≤ C*‖v‖) : ‖u‖ ≤ C := by
  by_cases h : u = 0
  · simpa [h] using hC
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr h)
  simpa only [real_inner_self_eq_norm_sq, pow_two] using H u

/-- The line operator commutes with all translations and has continuous orbit along the
parameter of its line. No continuity hypothesis whatsoever on `φ` or on the representation. -/
theorem line_operator (π : TrRep G E) (φ : ℝ →+ G) (w : ℝ → ℝ) (hw : Continuous w)
    (hK : HasCompactSupport w) : ∃ A : E → E, Continuous A ∧
    (∀ b v, ⟪A b,v⟫ = Λ.L (fun t => w t * ⟪b,π.U (φ t) v⟫)) ∧
    (∀ g b, π.U g (A b) = A (π.U g b)) ∧ ∀ b, Continuous (fun t => π.U (φ t) (A b)) := by
  have bw := BoxFn.of_compact hw hK
  obtain ⟨A,Ac,hA⟩ := Λ.exists_weakAdj π φ bw
  refine ⟨A,Ac,hA,?_,?_⟩
  · intro g b
    apply ext_inner_right ℝ; intro v
    simp only [π.move_inner, hA, ← π.add, add_comm (-g)]
  intro b
  have hshift (h : ℝ) (v : E) : ⟪π.U (φ h) (A b),v⟫ =
      Λ.L (fun t => w (t+h) * ⟪b,π.U (φ t) v⟫) := by
    rw [π.move_inner, hA, ← Λ.shift h (π.box_coeff φ b (π.U (-(φ h)) v) bw)]
    simp only [← π.add, map_add, add_neg_cancel_right]
  obtain ⟨R,C,hR,hC,H,S⟩ := bw
  apply Metric.continuous_iff.mpr
  intro q ε hε
  let K := 2*(R+1)*(‖b‖+1)
  have hKp : 0 < K := by dsimp [K]; positivity
  let η := ε/K
  have hη : 0 < η := div_pos hε hKp
  obtain ⟨δ,hδ,Hδ⟩ := Metric.uniformContinuous_iff.mp (hK.uniformContinuous_of_continuous hw) η hη
  refine ⟨min δ 1,lt_min hδ zero_lt_one,fun p hp => ?_⟩
  let h := p-q
  have hh : |h| < min δ 1 := hp
  have hsmall : |h| < 1 := hh.trans_le (min_le_right ..)
  have hbnd x : |w (x+h)-w x| ≤ η := by
    apply le_of_lt (Hδ (a := x+h) (b := x) _)
    simpa only [Real.dist_eq,add_sub_cancel_left] using hh.trans_le (min_le_left ..)
  have hsupp x (hx : R+1 < |x|) : w (x+h)-w x = 0 := by
    have hh' := abs_add_le (x+h) (-h)
    simp only [add_neg_cancel_right, abs_neg] at hh'
    rw [S _ (by linarith), S _ (by linarith), sub_self]
  have hd : BoxFn w := ⟨R,C,hR,hC,H,S⟩
  have hnorm : ‖π.U (φ h) (A b) - A b‖ ≤ 2*(R+1)*η*‖b‖ := by
    apply norm_bound (by positivity)
    intro v
    rw [inner_sub_left, hshift, hA, ← Λ.sub (π.box_coeff φ b v (hd.shift h)) (π.box_coeff φ b v hd)]
    simp_rw [← sub_mul]
    exact (le_abs_self _).trans (Λ.bound_coeff π φ b v (by linarith : 0 ≤ R+1) hη.le hbnd hsupp)
  have heq : π.U (φ p) (A b) = π.U (φ q) (π.U (φ h) (A b)) := by
    rw [← π.add, ← map_add, show q+h=p by dsimp [h]; abel]
  rw [heq, LinearIsometryEquiv.dist_map, dist_eq_norm]
  apply hnorm.trans_lt
  calc 2*(R+1)*η*‖b‖ < K*η := by dsimp [K]; nlinarith [mul_pos (show 0 < R+1 by linarith) hη]
    _ = ε := by dsimp [η]; field_simp

/-- Affine substitutions do not require dilation invariance of the local volume. -/
theorem smooth_affine (π : TrRep ℝ E) {v : E} (hv : π.Sing v) (b : E) (a c : ℝ) (ha : a ≠ 0)
    (w : ℝ → ℝ) (hw : Continuous w) (hK : HasCompactSupport w) :
    Λ.L (fun t => w t * ⟪b,π.U (a*t+c) v⟫) = 0 := by
  let φ := AddMonoidHom.mulLeft a
  obtain ⟨A,_,hA,_,hcont⟩ := Λ.line_operator π φ w hw hK
  let b' := π.U (-c) b
  have H := (hcont b').comp (continuous_id.div_const a)
  change Continuous (fun t : ℝ => π.U (a*(t/a)) (A b')) at H
  have hh₀ (t : ℝ) : a*(t/a) = t := by field_simp
  simp only [hh₀] at H
  have hh := hv (A b') H
  rw [hA] at hh
  have hφ (t : ℝ) : φ t = a*t := rfl
  simpa only [b',π.move_inner,neg_neg,← π.add,hφ,add_comm c] using hh

theorem smooth_line (π : TrRep ℝ E) {v : E} (hv : π.Sing v) (b : E)
    (w : ℝ → ℝ) (hw : Continuous w) (hK : HasCompactSupport w) :
    Λ.L (fun t => w t * ⟪b,π.U t v⟫) = 0 := by
  simpa only [one_mul,add_zero] using Λ.smooth_affine π hv b 1 0 one_ne_zero w hw hK

omit [CompleteSpace E] in
private theorem plane_cont (π : TrRep ℂ E) (u : E)
    (hx : Continuous (fun t : ℝ => π.U (t : ℂ) u))
    (hy : Continuous (fun t : ℝ => π.U ((t : ℂ)*Complex.I) u)) : Continuous (fun z => π.U z u) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  apply Metric.continuousAt_iff'.mpr
  intro ε hε
  have e := half_pos hε
  have H₁ := Metric.continuousAt_iff'.mp ((hx.comp Complex.continuous_re).continuousAt (x := z)) (ε/2) e
  have H₂ := Metric.continuousAt_iff'.mp ((hy.comp Complex.continuous_im).continuousAt (x := z)) (ε/2) e
  filter_upwards [H₁,H₂] with p hp hq
  let X (z : ℂ) := (z.re : ℂ)
  let Y (z : ℂ) := (z.im : ℂ)*Complex.I
  have h (z : ℂ) : X z + Y z = z := z.re_add_im
  calc dist (π.U p u) (π.U z u) ≤ dist (π.U p u) (π.U (X z + Y p) u) +
      dist (π.U (X z + Y p) u) (π.U z u) := dist_triangle ..
    _ = dist (π.U (X p) u) (π.U (X z) u) + dist (π.U (Y p) u) (π.U (Y z) u) := by
      congr 1
      · conv_lhs => arg 1; rw [← h p, add_comm, π.add]
        rw [add_comm (X z), π.add, LinearIsometryEquiv.dist_map]
      · conv_lhs => arg 2; rw [← h z, π.add]
        rw [π.add, LinearIsometryEquiv.dist_map]
    _ < ε := by change dist (π.U (X p) u) (π.U (X z) u) < ε/2 at hp
                change dist (π.U (Y p) u) (π.U (Y z) u) < ε/2 at hq
                linarith

/-- Smoothing for the plane by the iterated volume on a tensor product of weights. -/
theorem smooth_plane (π : TrRep ℂ E) {v : E} (hv : π.Sing v) (b : E)
    (w₁ : ℝ → ℝ) (hw₁ : Continuous w₁) (hK₁ : HasCompactSupport w₁)
    (w₂ : ℝ → ℝ) (hw₂ : Continuous w₂) (hK₂ : HasCompactSupport w₂) :
    Λ.L₂ (fun x y => w₁ x * w₂ y * ⟪b,π.U ((x : ℂ)+(y : ℂ)*Complex.I) v⟫) = 0 := by
  let X : ℝ →+ ℂ := Complex.ofRealAm.toAddMonoidHom
  let Y : ℝ →+ ℂ := (AddMonoidHom.mulRight Complex.I).comp X
  obtain ⟨A,_,hA,_,hX⟩ := Λ.line_operator π X w₁ hw₁ hK₁
  obtain ⟨B,hBc,hB,hBcomm,hY⟩ := Λ.line_operator π Y w₂ hw₂ hK₂
  have hx : Continuous (fun t => π.U (X t) (B (A b))) := by
    simp only [hBcomm]; exact hBc.comp (hX b)
  have H := hv (B (A b)) (plane_cont π _ hx (hY _))
  rw [hB] at H
  have h y : Λ.L (fun x => w₁ x * w₂ y * ⟪b,π.U (X x + Y y) v⟫) = w₂ y * ⟪A b,π.U (Y y) v⟫ := by
    rw [hA, ← Λ.smul (w₂ y) (π.box_coeff X b (π.U (Y y) v) (BoxFn.of_compact hw₁ hK₁))]
    simp only [π.add]; congr 1; funext x; ring
  change Λ.L (fun y => Λ.L (fun x => w₁ x * w₂ y * ⟪b,π.U (X x + Y y) v⟫)) = 0
  simp only [h]; exact H

end LocalVolume
end HNSix
