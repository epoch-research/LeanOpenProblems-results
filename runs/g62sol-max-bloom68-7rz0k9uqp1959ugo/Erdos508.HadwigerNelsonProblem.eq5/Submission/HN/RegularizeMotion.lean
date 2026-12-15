import Submission.HN.RegularizeLift
import Mathlib.Algebra.AlgebraicCard
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.FieldSimp

/-!
# Ordinary and algebraic planar frames

The frames here are the orientation-preserving Euclidean isometries of the
complex plane, in translation/rotation coordinates. The countable algebraic
subgroup consists of frames with algebraic translation and algebraic rotation
multiplier. It is dense in the ordinary topology but is used as a discrete
acting group for invariant averaging.
-/

namespace HN.Regularize

open Set Function Topology TopologicalSpace MeasureTheory

noncomputable section

/-- Multiplication by the values of a group hom into a ring acts on its additive group. -/
def scaleAut {R G : Type*} [Ring R] [Group G] (u : G →* R) : G →* MulAut (Multiplicative R) where
  toFun g :=
    { toFun := fun z => Multiplicative.ofAdd (u g * z.toAdd)
      invFun := fun z => Multiplicative.ofAdd (u g⁻¹ * z.toAdd)
      left_inv z := by
        change u g⁻¹ * (u g * z.toAdd) = z.toAdd
        rw [← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]
      right_inv z := by
        change u g * (u g⁻¹ * z.toAdd) = z.toAdd
        rw [← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul]
      map_mul' z w := mul_add (u g) z.toAdd w.toAdd }
  map_one' := by ext z; change u 1 * z.toAdd = z.toAdd; simp
  map_mul' g h := by ext z; change u (g * h) * z.toAdd = u g * (u h * z.toAdd); simp [mul_assoc]

/-- Ordinary oriented Euclidean frames (complex translations and unit multipliers). -/
abbrev Frames := Multiplicative ℂ ⋊[scaleAut Circle.coeHom] Circle

/-- Coordinates of a frame, before endowing the group with its ordinary topology. -/
def frameEquiv : Frames ≃ ℂ × Circle := SemidirectProduct.equivProd

instance : TopologicalSpace Frames := TopologicalSpace.induced frameEquiv inferInstance

/-- The ordinary frame topology is the product topology on position and direction. -/
def frameCoords : Frames ≃ₜ ℂ × Circle := frameEquiv.toHomeomorphOfIsInducing ⟨rfl⟩

instance : T2Space Frames := frameCoords.isEmbedding.t2Space
instance : SecondCountableTopology Frames := frameCoords.secondCountableTopology
instance : LocallyCompactSpace Frames := frameCoords.locallyCompactSpace_iff.mpr inferInstance
instance : PseudoMetrizableSpace Frames := frameCoords.isInducing.pseudoMetrizableSpace
instance : MeasurableSpace Frames := borel _
instance : BorelSpace Frames := ⟨rfl⟩

@[fun_prop] theorem continuous_translation : Continuous (fun g : Frames => g.left.toAdd) :=
  continuous_fst.comp frameCoords.continuous

@[fun_prop] theorem continuous_rotation : Continuous (fun g : Frames => g.right) :=
  continuous_snd.comp frameCoords.continuous

@[fun_prop] theorem continuous_multiplier : Continuous (fun g : Frames => (g.right : ℂ)) :=
  (show Continuous ((↑) : Circle → ℂ) from continuous_subtype_val).comp continuous_rotation

@[simp] theorem frames_mul_translation (g h : Frames) :
    (g * h).left.toAdd = g.left.toAdd + (g.right : ℂ) * h.left.toAdd := rfl

@[simp] theorem frames_inv_translation (g : Frames) :
    (g⁻¹).left.toAdd = (g.right⁻¹ : Circle) * (-g.left.toAdd) := rfl

instance : IsTopologicalGroup Frames where
  continuous_mul := by
    apply continuous_induced_rng.mpr
    change Continuous (fun p : Frames × Frames =>
      (p.1.left.toAdd + (p.1.right : ℂ) * p.2.left.toAdd, p.1.right * p.2.right))
    exact (((continuous_translation.comp continuous_fst).add
      ((continuous_multiplier.comp continuous_fst).mul (continuous_translation.comp continuous_snd))).prodMk
      ((continuous_rotation.comp continuous_fst).mul (continuous_rotation.comp continuous_snd)))
  continuous_inv := by
    apply continuous_induced_rng.mpr
    change Continuous (fun g : Frames => ((g.right⁻¹ : Circle) * (-g.left.toAdd), g.right⁻¹))
    have h : Continuous (fun g : Frames => (↑(g.right⁻¹) : ℂ)) :=
      (show Continuous ((↑) : Circle → ℂ) from continuous_subtype_val).comp continuous_rotation.inv
    exact (h.mul continuous_translation.neg).prodMk continuous_rotation.inv

/-- Right Haar measure, obtained by inverting Mathlib's choice of left Haar measure. -/
abbrev frameHaar : Measure Frames := (Measure.haar : Measure Frames).inv

/-- Apply a Euclidean frame to a point of the ordinary plane. -/
def frameApply (g : Frames) (z : ℂ) : ℂ := g.left.toAdd + (g.right : ℂ) * z

@[simp] theorem frameApply_one (z : ℂ) : frameApply 1 z = z := by simp [frameApply]

@[simp] theorem frameApply_mul (g h : Frames) (z : ℂ) :
    frameApply (g * h) z = frameApply g (frameApply h z) := by
  simp only [frameApply, frames_mul_translation, SemidirectProduct.mul_right, Circle.coe_mul,
    add_assoc, mul_add, mul_assoc]

@[fun_prop] theorem continuous_frameApply (z : ℂ) : Continuous (fun g : Frames => frameApply g z) :=
  continuous_translation.add (continuous_multiplier.mul continuous_const)

/-- These frames preserve every Euclidean distance, in particular exact unit edges. -/
theorem frameApply_dist (g : Frames) (z w : ℂ) :
    dist (frameApply g z) (frameApply g w) = dist z w := by
  rw [frameApply, frameApply, dist_add_left, dist_eq_norm, ← mul_sub, norm_mul,
    Circle.norm_coe, one_mul, ← dist_eq_norm]

/-- The usual algebraic plane, realized as the relative algebraic closure of `ℚ` in `ℂ`. -/
abbrev AlgPlane := algebraicClosure ℚ ℂ

instance : Countable AlgPlane := by
  change Countable (↥(AlgPlane : Set ℂ))
  rw [show (AlgPlane : Set ℂ) = {z | IsAlgebraic ℚ z} from
    Set.ext fun _ => mem_algebraicClosure_iff]
  exact (Algebraic.countable ℚ ℂ).to_subtype

/-- The algebraic unit multipliers. -/
def algebraicRotations : Subgroup Circle where
  carrier := {u | (u : ℂ) ∈ AlgPlane}
  one_mem' := one_mem AlgPlane
  mul_mem' {u v} hu hv := by
    change (u : ℂ) * (v : ℂ) ∈ AlgPlane
    exact mul_mem (show (u : ℂ) ∈ AlgPlane from hu) (show (v : ℂ) ∈ AlgPlane from hv)
  inv_mem' {u} hu := by
    change (u : ℂ)⁻¹ ∈ AlgPlane
    exact inv_mem (show (u : ℂ) ∈ AlgPlane from hu)

@[simp] theorem mem_algebraicRotations (u : Circle) :
    u ∈ algebraicRotations ↔ (u : ℂ) ∈ AlgPlane := Iff.rfl

/-- The algebraic Euclidean frames, as a subgroup of the ordinary group. -/
noncomputable def algebraicFrames : Subgroup Frames where
  carrier := {g | g.left.toAdd ∈ AlgPlane ∧ (g.right : ℂ) ∈ AlgPlane}
  one_mem' := ⟨zero_mem AlgPlane, one_mem AlgPlane⟩
  mul_mem' := by
    intro g h hg hh
    exact ⟨add_mem hg.1 (mul_mem hg.2 hh.1), mul_mem hg.2 hh.2⟩
  inv_mem' := by
    intro g hg
    exact ⟨mul_mem (inv_mem hg.2) (neg_mem hg.1), inv_mem hg.2⟩

abbrev AlgFrames := ↥algebraicFrames

/-- The algebraic rotation quotient. Its kernel consists of translations. -/
def algRotationHom : AlgFrames →* algebraicRotations :=
  (SemidirectProduct.rightHom.comp algebraicFrames.subtype).codRestrict algebraicRotations
    fun g => (mem_algebraicRotations _).mpr g.2.2

theorem algRotationHom_surjective : Surjective algRotationHom := by
  intro u
  exact ⟨⟨⟨Multiplicative.ofAdd 0, u.1⟩, zero_mem AlgPlane, (mem_algebraicRotations _).mp u.2⟩, rfl⟩

instance : IsMulCommutative algRotationHom.ker where
  is_comm := ⟨fun g h => by
    have hg : g.1.1.right = 1 := congrArg Subtype.val (MonoidHom.mem_ker.mp g.2)
    have hh : h.1.1.right = 1 := congrArg Subtype.val (MonoidHom.mem_ker.mp h.2)
    apply Subtype.ext
    apply Subtype.ext
    apply SemidirectProduct.ext
    · change (g.1.1 * h.1.1).left.toAdd = (h.1.1 * g.1.1).left.toAdd
      simp [hg, hh, add_comm]
    · simp [hg, hh]⟩

/-- All algebraic motions can be averaged as discrete motions. -/
theorem exists_algFrames_mean : Nonempty (RightMean AlgFrames) :=
  RightMean.exists_of_commutative_quotient algRotationHom algRotationHom_surjective

instance : Countable algebraicRotations := by
  let f (u : algebraicRotations) : AlgPlane := ⟨(u.1 : ℂ), (mem_algebraicRotations _).mp u.2⟩
  apply Function.Injective.countable (f := f)
  exact fun _ _ h => Subtype.ext (Circle.ext (congrArg (fun z : AlgPlane => z.1) h))

instance : Countable AlgFrames := by
  let f (g : AlgFrames) : AlgPlane × algebraicRotations :=
    (⟨g.1.left.toAdd, g.2.1⟩, algRotationHom g)
  apply Function.Injective.countable (f := f)
  intro g h hgh
  apply Subtype.ext
  exact SemidirectProduct.ext (congrArg (fun p => p.1.1) hgh) (congrArg (fun p => p.2.1) hgh)

private theorem I_mem_algPlane : Complex.I ∈ AlgPlane := by
  apply mem_algebraicClosure_iff'.mpr
  apply IsIntegral.of_pow (by decide : 0 < (2 : ℕ))
  rw [Complex.I_sq]
  exact (isIntegral_one : IsIntegral ℚ (1 : ℂ)).neg

/-- Algebraic translations are dense, already by translating by Gaussian rationals. -/
theorem dense_algPlane : DenseRange ((↑) : AlgPlane → ℂ) := by
  let f : ℝ × ℝ → ℂ := fun p => (p.1 : ℂ) + (p.2 : ℂ) * Complex.I
  have hf : Continuous f :=
    (Complex.continuous_ofReal.comp continuous_fst).add
      ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)
  have hf' : Surjective f := fun z => ⟨(z.re, z.im), Complex.re_add_im z⟩
  have hr : DenseRange ((↑) : ℚ → ℝ) := Rat.denseRange_cast
  refine (hf'.denseRange.comp (hr.prodMap hr) hf).mono ?_
  rintro _ ⟨⟨a, b⟩, rfl⟩
  have hq (q : ℚ) : ((q : ℝ) : ℂ) ∈ AlgPlane := by
    rw [Complex.ofReal_ratCast]
    exact AlgPlane.algebraMap_mem q
  exact ⟨⟨_, add_mem (hq a) (mul_mem (hq b) I_mem_algPlane)⟩, rfl⟩

private theorem rational_angle_algebraic (q : ℚ) :
    (Circle.exp (2 * Real.pi * (q : ℝ)) : ℂ) ∈ AlgPlane := by
  apply mem_algebraicClosure_iff'.mpr
  apply IsIntegral.of_pow q.den_pos
  rw [← Circle.coe_pow, ← Circle.exp_natCast_mul]
  have hc : (q.den : ℝ) * (2 * Real.pi * (q : ℝ)) = 2 * Real.pi * q.num := by
    have hden : (q.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_pos.ne'
    rw [Rat.cast_def]
    field_simp
  rw [hc, Circle.exp_two_pi_mul_int, Circle.coe_one]
  exact isIntegral_one

/-- Algebraic unit multipliers are dense, already by rational angles. -/
theorem dense_algebraicRotations : DenseRange ((↑) : algebraicRotations → Circle) := by
  have hs : Surjective (fun t : ℝ => Circle.exp (2 * Real.pi * t)) := by
    intro u
    obtain ⟨t, ht⟩ := Circle.exp_surjective u
    refine ⟨t / (2 * Real.pi), ?_⟩
    change Circle.exp (2 * Real.pi * (t / (2 * Real.pi))) = u
    rwa [mul_div_cancel₀ _ (by positivity : 2 * Real.pi ≠ 0)]
  have hc : Continuous (fun t : ℝ => Circle.exp (2 * Real.pi * t)) :=
    Circle.exp.continuous.comp (continuous_const.mul continuous_id)
  refine (hs.denseRange.comp Rat.denseRange_cast hc).mono ?_
  rintro _ ⟨q, rfl⟩
  exact ⟨⟨_, (mem_algebraicRotations _).mpr (rational_angle_algebraic q)⟩, rfl⟩

/-- The algebraic isometry subgroup is dense in the ordinary frame topology. -/
theorem dense_algebraicFrames : DenseRange algebraicFrames.subtype := by
  have hp := dense_algPlane.prodMap dense_algebraicRotations
  refine (frameCoords.symm.surjective.denseRange.comp hp frameCoords.symm.continuous).mono ?_
  rintro _ ⟨⟨x, u⟩, rfl⟩
  exact ⟨⟨⟨Multiplicative.ofAdd x.1, u.1⟩, x.2, (mem_algebraicRotations _).mp u.2⟩, rfl⟩

/-- The discrete algebraic motions act on the algebraic sites. -/
instance : MulAction AlgFrames AlgPlane where
  smul g z := ⟨frameApply g.1 z.1, add_mem g.2.1 (mul_mem g.2.2 z.2)⟩
  one_smul z := Subtype.ext (frameApply_one z.1)
  mul_smul g h z := Subtype.ext (frameApply_mul g.1 h.1 z.1)

@[simp] theorem algFrame_smul_coe (g : AlgFrames) (z : AlgPlane) :
    ((g • z : AlgPlane) : ℂ) = frameApply g.1 z.1 := rfl

/-- The algebraic unit graph uses exact Euclidean distance in the ambient plane. -/
def algUnitEdge (z w : AlgPlane) : Prop := dist (z : ℂ) (w : ℂ) = 1

theorem algUnitEdge_smul (g : AlgFrames) (z w : AlgPlane) (h : algUnitEdge z w) :
    algUnitEdge (g • z) (g • w) := by
  simpa [algUnitEdge, frameApply_dist] using h

end

end HN.Regularize
