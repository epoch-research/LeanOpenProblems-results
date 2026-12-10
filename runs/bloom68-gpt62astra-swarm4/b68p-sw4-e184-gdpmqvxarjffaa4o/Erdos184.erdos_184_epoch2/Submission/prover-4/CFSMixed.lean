import Submission.CFSTypes
import Submission.EGPathPack

/-! # The CFS mixed path interface

Prover3's path packing is stronger than `Mixed`: no paid exception is needed.
Passing to a larger ambient vertex set changes only the cardinality bound.
-/

namespace EG.CFS

/-- No exception graph is needed and the absolute constant is one. -/
theorem mixed_one {V : Type*} [DecidableEq V] : Mixed V 1 := by
  intro E X hs hX
  obtain ⟨P,hc,hP,hd,he,_⟩ := linear_path_pack E hs
  exact ⟨∅, by simp, (cost_le_card _).trans (by simp), P,
    by simpa only [one_mul] using hc.trans (Finset.card_le_card hX),
    hP,hd,by simpa using he⟩

universe u
/-- The same `K` works over every vertex type in every universe. -/
theorem exists_mixed : ∃ K : ℕ, ∀ (V : Type u) [DecidableEq V], Mixed V K :=
  ⟨1,fun _ _ ↦ mixed_one⟩

end EG.CFS
