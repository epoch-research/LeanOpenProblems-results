import Submission.FindSignalPositions
import Submission.Signals

/-! # From oriented path rows to an ordered path signal -/
namespace E571.FindSignal
open SimpleGraph Finset Abundance

/-- Forget the orientation evidence without identifying any labelled path
rows. `M+1` packed alternatives suffice to route around a set of size `M`,
even if it contains one or both endpoint labels. -/
theorem pathSignal_of_ampleCopies {n d j M L : ℕ} {H : Host n} {c : Fin (j+1) → Bool}
    (dense : n * d^j ≤ L * (ampleCopies (pathGraph (j+1)) H c (ends j) (M+1)).card) :
    PathSignal H d j M L := by
  classical
  let F := ampleCopies (pathGraph (j+1)) H c (ends j) (M+1)
  let path (f : ↥F) : PathCap.Path H j := (mem_ampleCopies.mp f.property).1.toCopy
  have inj : Function.Injective path := by
    intro f g he
    apply Subtype.ext
    funext i
    exact congrArg (fun q : PathCap.Path H j => q i) he
  let O := F.attach.image path
  have size : #O = #F := (card_image_of_injective _ inj).trans card_attach
  refine ⟨O, size.symm ▸ dense, ?_⟩
  intro p hp X hX
  obtain ⟨f,_,rfl⟩ := mem_image.mp hp
  have amp := (mem_ampleCopies.mp f.property).2
  obtain ⟨a,copy,fixed,avoid⟩ := amp.exists_avoiding X (Nat.lt_succ_of_le hX)
  have eqn (i : Fin (j+1)) (hi : i ∈ ends j) : a i = path f i := congrFun fixed ⟨i,hi⟩
  apply PathCap.Route.copy_iff.mpr
  refine ⟨copy.toCopy, ?_, ?_, ?_⟩
  · exact (eqn 0 (by simp [ends])).trans ((path f).pt_fin 0).symm
  · exact (eqn (Fin.last j) (by simp [ends])).trans ((path f).pt_fin (Fin.last j)).symm
  · intro i h₀ hj; exact avoid i (by simp [ends,h₀,hj])

end E571.FindSignal
