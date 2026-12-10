import Submission.MidColor
import Submission.ChipStates
import Submission.ChipTelescope
import Submission.ChipLabels
import Submission.ChipCloud

/-! Construct a polygon from orientations of the bipartite graph on consecutive subset layers.
Every legal flip moves the uniquely distinguished chip along a deletion edge. -/
open EuclideanGeometry Finset E97Mid ChipLabels ChipStates
namespace E97Construction
noncomputable section
private abbrev leftEnd : E → E97Mid.L := Prod.fst
private abbrev src (e : E) : C := .inl (leftEnd e)
private abbrev tgt (e : E) : C := .inr (dst e)
private def initialVotes : Finset E := univ.filter (fun e => vote e = true)

private theorem lcount (a : E97Mid.L) : (incoming leftEnd dst initialVotes (.inl a)).card = 3 := by
  have hh : incoming leftEnd dst initialVotes (.inl a) =
      univ.filter (fun e : E => e.1 = a ∧ vote e = false) := by
    apply Finset.ext; intro e; cases hv : vote e <;> simp [incoming, head, initialVotes, hv]
  rw [hh, left_count]
private theorem rcount (a : E97Mid.R) : (incoming leftEnd dst initialVotes (.inr a)).card = 4 := by
  have hh : incoming leftEnd dst initialVotes (.inr a) =
      univ.filter (fun e : E => dst e = a ∧ vote e = true) := by
    apply Finset.ext; intro e; cases hv : vote e <;> simp [incoming, head, initialVotes, hv]
  rw [hh, right_count]

/-- There is a nonempty set in strict convex position in the Euclidean plane whose
unit-distance graph has minimum degree at least four. -/
theorem polygon : ∃ A : Finset ℝ², A.Nonempty ∧ ConvexIndep A ∧
    ∀ p ∈ A, (A.filter (fun q => dist p q = 1)).card ≥ 4 := by
  classical
  let v₀ : E97Mid.R := Classical.arbitrary _
  let b := baseline leftEnd dst initialVotes (.inr v₀)
  let I := State leftEnd dst b
  have hr : 4 ≤ (incoming leftEnd dst initialVotes (.inr v₀)).card := (rcount v₀).ge
  let : Nonempty I := ⟨initial leftEnd dst initialVotes (.inr v₀) (by omega)⟩
  have hb : ∀ v, 3 ≤ b v := baseline_ge_three leftEnd dst initialVotes _ hr (by
    rintro (v | v)
    · exact (lcount v).ge
    · rw [rcount]; decide)
  let t (e : E) : ℝ := (10:ℝ) ^ (idx e).val
  apply E97Cloud.make (fun i : I => i.votes) (fun i => cap i.active)
      (fun i => H i.active) (fun i => X i.active) (fun e => H (src e)) (fun e => H (tgt e)) t
  · intro e; exact edgeSq (idx_mem e) (dst_val e)
  · intro e; dsimp [t]; positivity
  · intro i j
    have h (e : E) : X (src e) - X (tgt e) = t e := edgeX (idx_mem e) (dst_val e)
    simpa only [h] using ChipTelescope.diff src tgt b X i.votes j.votes i.active j.active
      i.property j.property
  · intro i j; exact margin _ _
  · intro i
    obtain ⟨J,hJ,hinj,hN⟩ := witnesses leftEnd dst b ends_inj hb i
    refine ⟨J,hJ,fun _ hu _ hv eq => hinj hu hv (H_injective eq),?_⟩
    intro j hj
    obtain ⟨e,hor,hs⟩ := hN j hj
    rcases hor with ⟨hi,hj'⟩ | ⟨hi,hj'⟩
    · refine ⟨by simp [hi,hj',cap], e, Or.inl ⟨congrArg H hi,congrArg H hj'⟩, hs⟩
    · refine ⟨by simp [hi,hj',cap], e, Or.inr ⟨congrArg H hi,congrArg H hj'⟩, hs⟩
end
end E97Construction
