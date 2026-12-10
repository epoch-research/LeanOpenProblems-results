import Submission.E101.Camera.ChartLaw

/-! # Clients on actual representatives and actual marked pencils

Strip lists of the output drawing use `Process.Rep`, not parent anchors.
At a marked site the two-space contains no other used ray: the camera sends
that space into the appropriate real incidence plane and validity supplies
the shield. This is not an assertion about an arbitrary unmarked plane.
-/
namespace E101.Camera
open Process Periods MeasureTheory Submodule Module Function Matrix
noncomputable section
variable {k : Subfield ℝ} {m : ℕ} {F : Display k m} {x : Code} {gap : ℝ}

namespace Geometry
variable (H : Geometry x F)

/-- The homogeneous ray really is an injective label on the output name type. -/
def nameRay (i : Rep x) : Projectivization k (V k m) := H.ray i i.property.1

theorem nameRay_injective (valid : Valid gap x) : Function.Injective H.nameRay := by
  intro i j e; exact Subtype.ext (valid.nameLaw.eq_of_isRep_same i.property j.property ((H.ray_eq_iff ..).mp e))

include H in
theorem spans_names (valid : Valid gap x) : span k (Set.range fun i : Rep x => F.q i) = ⊤ := by
  apply top_unique; rw [← H.spans]; apply span_mono; rintro _ ⟨i,hi,rfl⟩
  exact ⟨⟨repOf x i,valid.nameLaw.isRep_repOf hi⟩,(H.named (valid.nameLaw.same_repOf hi)).symm⟩

private def test (x : Code) (p : Cell) : Col →ₗ[ℝ] ℝ :=
  (x.pos p).2 • LinearMap.proj 0 - (x.pos p).1 • LinearMap.proj 1 - LinearMap.proj 2

private theorem test_lab (p : Cell) (i : Flag) : test x p (labCol x.vel x.off i) = x.residual p i := by
  change (x.pos p).2 * 1 - (x.pos p).1 * x.vel i - x.off i = _
  rw [mul_one,mul_comm (x.pos p).1]; rfl

include H in
/-- Containment in a marked pencil is equivalent to being one of its four
witness *names*, not necessarily to a literal equality of flag indices. -/
theorem mem_pencil_iff (valid : Valid gap x) {p : Cell} (hp : x.live p = true) {i : Flag} (hi : x.live i.1 = true) :
    F.q i ∈ span k (Set.range fun a : Role => F.q (p,a)) ↔ ∃ a : Role, x.same (p,a) i = true := by
  let f := ((test x p).restrictScalars k).comp F.synth
  have eval {j : Flag} (hj : x.live j.1 = true) : ∃ t > (0 : ℝ), f (F.q j) = t*x.residual p j := by
    obtain ⟨t,ht,h⟩ := H.sees j hj; rw [F.camera_public] at h
    refine ⟨t,ht,?_⟩; change test x p (F.synth (F.q j)) = _; rw [h,map_smul,test_lab,smul_eq_mul]
  constructor
  · intro hm
    have le : span k (Set.range fun a : Role => F.q (p,a)) ≤ LinearMap.ker f := by
      apply span_le.mpr; rintro _ ⟨a,rfl⟩
      obtain ⟨_,_,e⟩ := eval (j := (p,a)) hp; exact (LinearMap.mem_ker.mpr (e.trans (by rw [show x.residual p (p,a) = 0 from x.residual_self (p,a),mul_zero])))
    obtain ⟨t,ht,e⟩ := eval hi
    have h0 := (mul_eq_zero.mp (e.symm.trans (LinearMap.mem_ker.mp (le hm)))).resolve_left ht.ne'
    exact valid.exists_same_of_residual_lt p i hp hi (by simp [h0])
  · rintro ⟨a,ha⟩; rw [← H.named ha]; exact subset_span ⟨a,rfl⟩

end Geometry

namespace Law
variable {Ω : Type} [MeasurableSpace Ω] [AddAction Cell Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] [Countable k]
variable {X : Ω → Code} (L : Law k μ gap X m)

/-- In the old lab canonicalize *after* moving the occurrence. The output
representative of the same physical name need not itself have translated. -/
theorem representative_shift : ∀ᵐ z ∂μ, ∀ (g : Cell) (i : Rep (X (g +ᵥ z))),
    point? ((L.view (g +ᵥ z)).q i) = (point? ((L.view z).q (repOf (X z) (Code.moveFlag g i)))).map (L.change g z • ·) := by
  filter_upwards [L.point_shift,L.geometry,L.drawing.valid,ae_all_iff.mpr L.drawing.equivariant] with z h H valid shift g i
  have live : (Code.shift g (X z)).live i.val.1 = true :=
    (congrArg (fun x : Code => x.live i.val.1) (shift g)).symm.trans i.property.1
  rw [h,H.named (valid.nameLaw.same_repOf (i := Code.moveFlag g i) live)]

end Law
end
end E101.Camera
