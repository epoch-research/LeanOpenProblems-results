import Submission.E101.Camera.ChartBasis
import Submission.E101.Camera.ChartParent

/-! # What the chart reads on an active named drawing

The interface is in terms of the *output code*, including its own equality
bits. It can be used without knowing which parent occurrence was the first
representative. All four rays of a marked pencil lie in the two-space on
**any** two of its witnesses. No unmarked concurrency hypothesis is used.
-/
namespace E101.Camera
open Process Periods Periods.CodeGraph Periods.Crop Function Submodule Module
noncomputable section
variable {k : Subfield ℝ} {m : ℕ}

/-- A geometric sample. The spanning condition uses just live flags, not
auxiliary frame vectors or dummy wires. The public chart can be faithful
even though its real camera has a kernel. -/
structure Geometry (x : Code) (F : Display k m) : Prop where
  faithful : Function.Injective F.synth
  blank (i : Flag) : x.live i.1 = false → F.q i = 0
  sees (i : Flag) : x.live i.1 = true → ∃ t : ℝ, 0 < t ∧ F.camera (fun j => (F.q i j : ℝ)) = t • labCol x.vel x.off i
  named {i j : Flag} : x.same i j = true → F.q i = F.q j
  distinct {i j : Flag} : x.live i.1 = true → x.live j.1 = true → ∀ c : k, F.q i = c • F.q j → x.same i j = true
  pencil (p : Cell) : x.live p = true → ∀ a b d : Role, a ≠ b → a ≠ d → b ≠ d → ∃ l r : kˣ,
    F.q (p,a) = (l : k) • F.q (p,b) + (r : k) • F.q (p,d)
  spans : span k (F.q '' {i | x.live i.1 = true}) = ⊤

namespace Geometry
variable {x : Code} {F : Display k m} (H : Geometry x F)
include H

theorem nonzero {i : Flag} (hi : x.live i.1 = true) : F.q i ≠ 0 := by
  obtain ⟨t,ht,he⟩ := H.sees i hi; rw [F.camera_public] at he
  intro e; rw [e,map_zero] at he
  exact ht.ne (by simpa [labCol] using congrFun he 0)

/-- This is a projective point, not a velocity or an affine vector. -/
def ray (i : Flag) (hi : x.live i.1 = true) : Projectivization k (V k m) := Projectivization.mk k (F.q i) (H.nonzero hi)

theorem ray_eq_iff {i j : Flag} (hi : x.live i.1 = true) (hj : x.live j.1 = true) :
    H.ray i hi = H.ray j hj ↔ x.same i j = true := by
  rw [ray,ray,Projectivization.mk_eq_mk_iff']; exact ⟨fun ⟨c,hc⟩ => H.distinct hi hj c hc.symm,fun he => ⟨1,by rw [one_smul,H.named he]⟩⟩

theorem pair_independent {gap : ℝ} (valid : Valid gap x) {p : Cell} (hp : x.live p = true) {b d : Role} (ne : b ≠ d) :
    LinearIndependent k ![F.q (p,b),F.q (p,d)] :=
  (LinearIndependent.pair_iff' (H.nonzero (i := (p,b)) hp)).mpr fun c e =>
    ne (((valid.same_at_live p hp d b).mp (H.distinct hp hp c e.symm)).symm)

theorem span_pair {p : Cell} (hp : x.live p = true) (b d : Role) (ne : b ≠ d) :
    span k (Set.range fun a => F.q (p,a)) = span k (Set.range ![F.q (p,b),F.q (p,d)]) := by
  let S := span k (Set.range ![F.q (p,b),F.q (p,d)])
  have hb : F.q (p,b) ∈ S := subset_span ⟨0,rfl⟩
  have hd : F.q (p,d) ∈ S := subset_span ⟨1,rfl⟩
  apply le_antisymm (span_le.mpr (Set.range_subset_iff.mpr fun a => ?_))
    (span_mono (Set.range_subset_iff.mpr fun i => by fin_cases i <;> first | exact ⟨b,rfl⟩ | exact ⟨d,rfl⟩))
  change F.q (p,a) ∈ S
  by_cases eb : a = b; · rw [eb]; exact hb
  by_cases ed : a = d; · rw [ed]; exact hd
  obtain ⟨l,r,h⟩ := H.pencil p hp a b d eb ed ne
  rw [h]; exact S.add_mem (S.smul_mem _ hb) (S.smul_mem _ hd)

theorem pencil_rank {gap : ℝ} (valid : Valid gap x) {p : Cell} (hp : x.live p = true) :
    finrank k (span k (Set.range fun a => F.q (p,a))) = 2 := by
  rw [H.span_pair hp 0 1 (by decide),finrank_span_eq_card (H.pair_independent valid hp (by decide : (0 : Role) ≠ 1)),Fintype.card_fin]

end Geometry

/-- Geometry from a presentation in the inherited gauge. In particular two
occurrences agree if and only if the parent names agree on these kept rows. -/
theorem geometry_of_parent {F : Display k m} {z : Base} {gap : ℝ} (V : Valid gap z.1) (hg : 0 < gap)
    (hc : ClosedIn k (edges (parent z.1)) z.1.vel) (H : F.Presents (raw z)) : Geometry (output z) F := by
  let N := retainedScale (z := z) V hg hc
  have blank i (hi : (output z).live i.1 = false) : F.q i = 0 := H.faithful (by rw [H.read,map_zero]; simp [raw,hi])
  refine ⟨H.faithful,blank,fun i hi => ?_,fun {i j} he => ?_,fun {i j} hi hj c he => ?_,fun p hp a b d ab ad bd => ?_,?_⟩
  · let l := usedAt i hi
    have e := V.same_data (V.nameLaw.same_repOf (i := i) (Code.mask_live_iff.mp hi).2)
    refine ⟨N.u l,N.pos l,?_⟩
    rw [F.camera_public,H.read,raw_live hi]
    change _ • labCol z.1.vel z.1.off (repOf z.1 i) = _ • labCol z.1.vel z.1.off i
    simp only [labCol,e.2.2.1,e.2.2.2]; rfl
  · obtain ⟨hi,hj,_⟩ := (V.mask z.2).same_data he
    apply H.faithful; rw [H.read,H.read,raw_live hi,raw_live hj]
    rw [Code.mask_same_of_keep (Code.mask_live_iff.mp hi).1 (Code.mask_live_iff.mp hj).1] at he
    exact congrArg (C (parent z.1)) (V.nameLaw.repOf_eq_of_same he)
  · have eqn := congrArg F.synth he
    rw [map_smul,H.read,H.read,raw_live hi,raw_live hj] at eqn
    have e := used_eq_of_proportional V hg (usedAt i hi) (usedAt j hj) (c := (c : ℝ)) eqn
    rw [Code.mask_same_of_keep (Code.mask_live_iff.mp hi).1 (Code.mask_live_iff.mp hj).1]
    exact (V.nameLaw.same_iff_repOf_eq (Code.mask_live_iff.mp hi).2 (Code.mask_live_iff.mp hj).2).mpr (congrArg Subtype.val e)
  · let s : Site z := ⟨p,(Code.mask_live_iff.mp hp).2,(Code.mask_live_iff.mp hp).1⟩
    refine ⟨N.coeffUnit (Scale.rowEdge s ab ad bd),N.coeffUnit (Scale.rowEdge s ad ab bd.symm),H.faithful ?_⟩
    rw [map_add,map_smul,map_smul,H.read,H.read,H.read,raw_live (i := (p,a)) hp,raw_live (i := (p,b)) hp,raw_live (i := (p,d)) hp]
    exact N.row s a b d ab ad bd
  · apply top_unique; rw [← H.span]; apply span_le.mpr; rintro _ ⟨i,rfl⟩
    cases hi : (output z).live i.1 with
    | false => rw [blank _ hi]; exact zero_mem _
    | true => exact subset_span ⟨i,hi,rfl⟩

end
end E101.Camera
