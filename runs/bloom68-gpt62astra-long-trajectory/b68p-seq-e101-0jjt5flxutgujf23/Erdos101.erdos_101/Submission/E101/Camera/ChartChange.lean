import Submission.E101.Camera.ChartBasis
import Submission.E101.Camera.ChartParent

/-! # Genuine common projectivities, not permutations of an observed list

`Match` compares cameras on **all public vectors**, and compares all named
columns up to individual public units. Two matches over the same lab shift
differ by one *public* scalar: test their common real scale ratio at one
nonzero name and then use public injectivity. Equality merely on a spanning
list of projective points would not prove this uniqueness.
-/
namespace E101.Camera
open Process Periods Periods.CodeGraph Periods.Crop MeasureTheory Function Submodule Matrix
open scoped MatrixGroups
noncomputable section
variable {k : Subfield ℝ} {m : ℕ}

abbrev GLab (k : Subfield ℝ) (m : ℕ) := GL (Fin m) k
abbrev PGLab (k : Subfield ℝ) (m : ℕ) := PGL(Fin m, k)

theorem countable_gl [Countable k] : Countable (GLab k m) := by
  have : Countable (Matrix (Fin m) (Fin m) k) := inferInstanceAs (Countable (Fin m → Fin m → k))
  exact Function.Injective.countable (f := fun A : GLab k m => (A : Matrix (Fin m) (Fin m) k)) Units.val_injective

/-- Both public matrix and ordinary linear-equivalence interfaces. -/
def glEquiv : GLab k m ≃* (V k m ≃ₗ[k] V k m) :=
  GeneralLinearGroup.toLin.trans (LinearMap.GeneralLinearGroup.generalLinearEquiv _ _)

theorem gl_apply (A : GLab k m) (v : V k m) : glEquiv A v = A • v := rfl

/-- Homogeneous equality, also convenient at padded zero slots. -/
def RayEq (v w : V k m) := ∃ c : kˣ, v = (c : k) • w

structure Match (F G : Display k m) (g : Cell) (A : GLab k m) (s : ℝ) : Prop where
  camera (v : V k m) : G.synth (A • v) = s • shearAt g (F.synth v)
  rays (i : Flag) : RayEq (G.q i) (A • F.q (Code.moveFlag g i))

namespace Match
variable {F G H : Display k m} {g h : Cell} {A B : GLab k m} {s t : ℝ}

/-- The same intertwining equation holds on scalar extension, even when the
real camera has a kernel. The transition matrix is still public. -/
theorem real_camera (H : Match F G g A s) (v : Fin m → ℝ) :
    G.camera ((GeneralLinearGroup.map k.subtype A) • v) = s • shearAt g (F.camera v) := by
  let M : Matrix (Fin m) (Fin m) ℝ := (A : Matrix (Fin m) (Fin m) k).map (↑)
  suffices e : G.camera.comp M.mulVecLin = s • ((shearAt g).toLinearMap.comp F.camera) from LinearMap.congr_fun e v
  apply (Pi.basisFun ℝ (Fin m)).ext; intro j
  have h := H.camera (Pi.single j 1)
  change G.synth ((A : Matrix (Fin m) (Fin m) k) *ᵥ Pi.single j 1) = _ at h
  rw [mulVec_single_one] at h
  change G.camera (M *ᵥ (Pi.basisFun ℝ (Fin m)) j) = s • shearAt g (F.camera ((Pi.basisFun ℝ (Fin m)) j))
  rw [Pi.basisFun_apply,mulVec_single_one]
  have col : M.col j = fun i => (((A : Matrix (Fin m) (Fin m) k).col j i : k) : ℝ) := rfl
  rw [col,G.camera_public]
  simpa only [Display.camera,Display.synth,Fintype.linearCombination_apply_single,one_smul] using h

protected theorem id (F : Display k m) : Match F F 0 1 1 :=
  ⟨fun v => by simp [shearAt_zero], fun i => ⟨1,by simp⟩⟩

protected theorem comp (hb : Match G H g B t) (ha : Match F G h A s) : Match F H (g+h) (B*A) (t*s) := by
  refine ⟨fun v => ?_,fun i => ?_⟩
  · rw [mul_smul,hb.camera,ha.camera,map_smul,smul_smul,shearAt_add]
  · obtain ⟨d,hd⟩ := hb.rays i; obtain ⟨c,hc⟩ := ha.rays (Code.moveFlag g i)
    refine ⟨d*c,?_⟩; rw [hd,hc,Code.moveFlag_add,mul_smul,← gl_apply B,map_smul,smul_smul]; rfl

/-- Compares the transformations on the *whole* chart, even if the observed
rays have a nontrivial pointwise projective stabilizer. -/
theorem unique (ha : Match F G g A s) (hb : Match F G g B t)
    (hf : Injective F.synth) (hg : Injective G.synth) (full : span k (Set.range F.q) = ⊤) :
    ProjGenLinGroup.mk A = ProjGenLinGroup.mk B := by
  classical
  suffices aux : ∃ u : kˣ, ∀ v : V k m, B • v = (u : k) • (A • v) by
    obtain ⟨u,hu⟩ := aux; apply ProjGenLinGroup.mk_eq_mk_iff.mpr; refine ⟨u, glEquiv.injective ?_⟩
    ext v : 1
    have scalar : GeneralLinearGroup.scalar (Fin m) u • v = (u : k) • v := funext (mulVec_diagonal _ _)
    change (A * GeneralLinearGroup.scalar (Fin m) u) • v = B • v
    rw [mul_smul,scalar,hu v,← gl_apply A,map_smul]; rfl
  by_cases has : ∃ i, F.q (Code.moveFlag g i) ≠ 0
  · obtain ⟨i,hi⟩ := has
    let v := F.q (Code.moveFlag g i)
    obtain ⟨a,ea⟩ := ha.rays i; obtain ⟨b,eb⟩ := hb.rays i
    let u := b⁻¹*a
    have er : B • v = (u : k) • (A • v) := by
      calc B • v = ((b⁻¹ : kˣ) : k) • G.q i := by rw [eb,smul_smul,Units.inv_mul,one_smul]
           _ = _ := by rw [ea,smul_smul]; rfl
    have nz : shearAt g (F.synth v) ≠ 0 := fun he => hi (hf (((shearAt g).injective (he.trans (shearAt g).map_zero.symm)).trans F.synth.map_zero.symm))
    have scale : t = ((u : k) : ℝ)*s := smul_left_injective ℝ nz <| by
      change t • _ = (((u : k) : ℝ)*s) • _
      rw [← hb.camera v,er,map_smul,ha.camera,Subfield.smul_def,smul_smul]
    refine ⟨u,fun w => hg ?_⟩
    rw [hb.camera,map_smul,ha.camera,Subfield.smul_def,smul_smul,scale]
  · have zero (i : Flag) : F.q i = 0 := by
      by_contra hn
      exact has ⟨Code.moveFlag (-g) i,by simpa only [← Code.moveFlag_add,neg_add_cancel,Code.moveFlag_zero] using hn⟩
    have le : (⊤ : Submodule k (V k m)) ≤ ⊥ := by
      rw [← full]; exact span_le.mpr (Set.range_subset_iff.mpr fun i => (mem_bot k).mpr (zero i))
    exact ⟨1,fun w => by rw [(mem_bot k).mp (le (mem_top (x := w)))]; simp⟩

end Match

/-- In basis charts, restrict the ambient transport to the *actual range*
and conjugate by the two basis isomorphisms. -/
theorem exists_match {x y : Flag → Col} {F G : Display k m} (hf : F.Presents x) (hg : G.Presents y)
    {g : Cell} {s : ℝ} (T : Col ≃ₗ[k] Col) (act : ∀ v, T v = s • shearAt g v)
    (step : ∀ i, ∃ c : kˣ, y i = (c : k) • T (x (Code.moveFlag g i))) : ∃ A, Match F G g A s := by
  let l := LinearEquiv.ofInjective F.synth hf.faithful
  let r := LinearEquiv.ofInjective G.synth hg.faithful
  let mid := T.ofSubmodules _ _ (show F.synth.range.map T.toLinearMap = G.synth.range by rw [hf.range_eq,hg.range_eq,step_span step])
  let A := glEquiv.symm (l.trans (mid.trans r.symm))
  have tr (v : V k m) : G.synth (A • v) = T (F.synth v) := by
    rw [← gl_apply,show glEquiv A = _ from glEquiv.apply_symm_apply _,LinearEquiv.trans_apply,LinearEquiv.trans_apply]
    exact LinearEquiv.ofInjective_symm_apply G.synth _
  refine ⟨A,fun v => (tr v).trans (act _),fun i => ?_⟩
  obtain ⟨c,he⟩ := step i; exact ⟨c,hg.faithful (by rw [map_smul,tr,hf.read,hg.read,he])⟩

end
end E101.Camera
