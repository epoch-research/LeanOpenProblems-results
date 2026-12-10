import Submission.Core

/-! # Moving a spoke color to a prescribed key -/

universe u
namespace Erdos595.Fusion
open Erdos595.Sizes

/-- A single injection works for all possible rows, old roles, and tags. -/
theorem exists_transport {A I K V : Type u} [LinearOrder A] [LinearOrder I]
    (uni : Uni A I K) {a : A} (p : Prior a (Data A I K V))
    (r : Master A I K → Tag I → A → ℕ) : ∃ e : I ↪ K, Transport p r e := by
  let f (k : K) : Tag I × A × ℕ → Prop := fun z =>
    ∃ m : Master A I K, Past p m ∧ m a z.1.src = k ∧ r m z.1 z.2.1 = z.2.2
  obtain ⟨e, he⟩ := uni f
  refine ⟨e, ?_⟩
  intro m hm hma t b i
  have h : f (e t.src) (t, b, r m t b) :=
    ⟨m, hm, congrArg (fun d : I ↪ K => d t.src) hma, rfl⟩
  rw [he t.src i] at h
  exact h

end Erdos595.Fusion
