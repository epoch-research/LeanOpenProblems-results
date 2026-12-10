import Submission.CapFit
import Submission.SeqCount

/-! Data of uniformly oriented paths with private interiors, all between the same hubs. -/
namespace E571

abbrev Pat.Simple (P : Pat) := Function.Injective (fun e => s(P.l e,P.r e))

def posA (k : ℕ) : Fin ((k+3)+1) := ⟨1,by omega⟩
def posB (k : ℕ) : Fin ((k+3)+1) := ⟨k+2,by omega⟩

structure Packed {X : Type} (G : SimpleGraph X) (k : ℕ) (u v : X) (S : Finset (Seq X (k+3))) : Prop where
  path : ∀ p ∈ S, Seq.path G p
  first : ∀ p ∈ S, Seq.first p = u
  last : ∀ p ∈ S, Seq.last p = v
  sep : ∀ p ∈ S, ∀ q ∈ S, ∀ i j, p i = q j → i = j
  pair : ∀ p ∈ S, ∀ q ∈ S, p (posA k) = q (posA k) → p (posB k) = q (posB k) → p = q
  inner : ∀ p ∈ S, ∀ q ∈ S, ∀ i : Fin ((k+3)+1), 1 < i.val → i.val < k+2 → p i = q i → p = q

end E571
