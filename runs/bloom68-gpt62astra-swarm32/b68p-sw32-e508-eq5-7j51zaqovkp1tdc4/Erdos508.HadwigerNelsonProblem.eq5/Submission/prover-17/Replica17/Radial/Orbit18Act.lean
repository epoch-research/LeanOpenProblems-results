import Submission.Replica17.Radial.Orbit18

open Set Filter MeasureTheory
open scoped Topology ENNReal RealInnerProductSpace
noncomputable section
namespace Orbit18
namespace Law
variable {k : ℕ}
abbrev H (L : Law k) := Lp ℝ 2 L.μ
variable (L : Law k)

def actI (g : Frame) : L.H →ₗᵢ[ℝ] L.H := Lp.compMeasurePreservingₗᵢ ℝ (move g) (L.invariant g)

lemma actI_mul (g h : Frame) (y : L.H) : L.actI g (L.actI h y) = L.actI (rightStep g h) y := by
  change Lp.compMeasurePreserving (move g) _ (Lp.compMeasurePreserving (move h) _ y) = _
  rw [← Lp.compMeasurePreserving_comp_apply]
  have he : move (k:=k) h ∘ move g = move (rightStep g h) := funext (move_comp g h)
  simp only [he]
  rfl

lemma actI_id (y : L.H) : L.actI (1,0) y=y := by
  have he : move (k:=k) (1,0) = id := funext move_id
  change Lp.compMeasurePreserving (move (1,0)) _ y = y
  simp [he]

lemma actI_surj (g : Frame) : Function.Surjective (L.actI g) := by
  intro y
  refine ⟨L.actI (backward g) y,?_⟩
  rw [actI_mul]
  have he : move (k:=k) (rightStep g (backward g)) = id := by
    funext x
    rw [← move_comp,move_left_inv]
    rfl
  change Lp.compMeasurePreserving _ _ y = y
  simp only [he,Lp.compMeasurePreserving_id_apply]

def act (g : Frame) : L.H ≃ₗᵢ[ℝ] L.H := LinearIsometryEquiv.ofSurjective (L.actI g) (L.actI_surj g)

abbrev T (x : ℂ) : L.H ≃ₗᵢ[ℝ] L.H := L.act (1,x)
abbrev R (a : Circle) : L.H ≃ₗᵢ[ℝ] L.H := L.act (a,0)

lemma act_apply (g : Frame) (y : L.H) : L.act g y = L.actI g y := rfl
@[simp] lemma T_zero (y : L.H) : L.T 0 y = y := L.actI_id y
lemma T_add (a b : ℂ) (y : L.H) : L.T (a+b) y = L.T a (L.T b y) := by
  change L.actI _ y = L.actI _ (L.actI _ y)
  simp only [actI_mul,rightStep,Circle.coe_one,one_mul,add_comm b a]
lemma R_T (a : Circle) (x : ℂ) (y : L.H) : L.R a (L.T x y) = L.T ((a:ℂ)*x) (L.R a y) := by
  change L.actI _ (L.actI _ y) = L.actI _ (L.actI _ y)
  simp only [actI_mul,rightStep,Circle.coe_one,one_mul,mul_one,add_zero,zero_add,mul_zero]

def col (i : Fin k) (x : ℂ) : Set (Config k) := {f | f x = i}
lemma col_meas (i : Fin k) (x : ℂ) : MeasurableSet (col i x) :=
  (measurable_color x) (measurableSet_singleton i)

def bit (i : Fin k) (x : ℂ) : L.H := indicatorConstLp 2 (col_meas i x) (measure_ne_top _ _) (1:ℝ)

lemma act_bit (g : Frame) (i : Fin k) (x : ℂ) : L.act g (L.bit i x) = L.bit i ((g.1:ℂ)*x+g.2) :=
  rfl
@[simp] lemma T_bit (a : ℂ) (i : Fin k) (x : ℂ) : L.T a (L.bit i x) = L.bit i (x+a) := by
  simpa using L.act_bit (1,a) i x
@[simp] lemma R_bit_zero (a : Circle) (i : Fin k) : L.R a (L.bit i 0) = L.bit i 0 := by
  simpa using L.act_bit (a,0) i 0

lemma bit_inner (i : Fin k) (x y : ℂ) : inner ℝ (L.bit i x) (L.bit i y) = L.μ.real (col i x ∩ col i y) := by
  simpa [bit,inter_comm] using L2.real_inner_indicatorConstLp_one_indicatorConstLp_one
    (μ:=L.μ) (col_meas i x) (col_meas i y) (measure_ne_top _ _) (measure_ne_top _ _)
lemma bit_inner_of_unit (i : Fin k) {x y : ℂ} (h : ‖x-y‖=1) :
    inner ℝ (L.bit i x) (L.bit i y) = 0 := by
  have he : col (k:=k) i x ∩ col i y = ∅ := eq_empty_iff_forall_notMem.mpr fun c hc ↦
    config_proper c x y h (hc.1.trans hc.2.symm)
  simp [bit_inner,he]

end Law
end Orbit18
