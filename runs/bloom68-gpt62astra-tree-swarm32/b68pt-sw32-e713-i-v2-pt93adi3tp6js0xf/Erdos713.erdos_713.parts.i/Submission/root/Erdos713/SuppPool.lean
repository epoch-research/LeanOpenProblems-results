import Submission.Erdos713.NativeData
import Submission.Erdos713.SuppData

/-! The pool of candidate mates is the image of the support neighborhood. -/
namespace Erdos713.BoolNet
open E713 SimpleGraph Finset
open scoped Classical
noncomputable section
variable {V W : Type*} [Fintype V] [Nonempty V]

def ctlOf (ι : V ↪ W) (pin : V → V → Finset W) (x : V) (z : W) : Finset W :=
  pin x (Function.invFun ι z)

@[simp] lemma ctlOf_img (ι : V ↪ W) (pin : V → V → Finset W) (x y) : ctlOf ι pin x (ι y) = pin x y := by
  rw [ctlOf,Function.leftInverse_invFun ι.injective]

lemma pool_certs {D : SimpleGraph V} {G : SimpleGraph W} (ι : V ↪ W) {q : ℕ} {pin : V → V → Finset W}
    (cert : ∀ x y, D.Adj x y → ∃ e : LinkConfig G q (ι x) (ι y), e.supportList ⊆ pin x y) :
    ∀ x z, z ∈ pool D ι x → ∃ e : LinkConfig G q (ι x) z, e.supportList ⊆ ctlOf ι pin x z := by
  intro x z hz
  obtain ⟨y,hy,rfl⟩ := mem_map.mp hz
  rw [ctlOf_img]; exact cert x y <| (D.mem_neighborFinset ..).mp hy

lemma q_role_room (F : Pattern) (k t : ℕ) : NativeSpec.len t + NativeSpec.cores F k ≤ certLen F k t := by
  dsimp [NativeSpec.len,certLen,NativeSpec.cores]; omega
end
end Erdos713.BoolNet
