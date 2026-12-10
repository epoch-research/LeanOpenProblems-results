import Submission.ClosureAssemble
import Submission.PathPartition

/-! # Public interface: deterministic closure of the parent graph (§D)

`EG.twoReservoirClosure` uses the proved bounded-end decomposition. For a different
bounded-end decomposition (possibly returning already finished parts) use
`EG.Closure.twoReservoirClosure_of_boundedEnds` from `Submission.ClosureAssemble`.
-/

namespace EG
open Finset
noncomputable section
variable {V : Type*} [DecidableEq V]

namespace Closure

/-- Adapter from the checked decomposition into nontrivial paths; it needs no
additional cycles/singles. Nonemptiness only supplies the dummy off-index endpoints. -/
theorem boundedEnds_two (V : Type*) [DecidableEq V] [Nonempty V] : BoundedEnds V 2 1 := by
  intro G T hon
  obtain ⟨I,a,b,p,hv,hs,hcover,hcount,hend⟩ := boundedEndsPathPartition G T hon
  refine ⟨⟨I,a,b,p,hv,hs,fun x _ => hend x,0,?_,by simpa using hcount⟩⟩
  simpa [hcover] using (Parts.empty (V := V))

end Closure

open Closure

/-- **Parent closure, §D.** Arbitrary cleanup on `A ∪ B` of cost `k` gives a
partition of the entire graph of cost `6*|S| + k`. The only routing hypotheses
are universal `Router`s in the two reservoirs of the supplied subgraph `H`. -/
theorem twoReservoirClosure {E H : Edges V} {S X A B : Finset V} {R : ℕ} {k : ℝ}
    (hE : On E S) (h : Split S X A B) (s : Spokes E X A B 2 R)
    (hH : H ⊆ E) (rA : Router H A R) (rB : Router H B R)
    (cleanup : ∀ F : Edges V, On F (A ∪ B) → Parts F k) : Parts E (6 * (S.card:ℝ) + k) := by
  rcases isEmpty_or_nonempty V with hempty | hne
  · have h0 : On E (A ∪ B) := fun x => isEmptyElim x
    exact (cleanup E h0).mono (by have := Nat.cast_nonneg (α := ℝ) S.card; linarith)
  · have p := twoReservoirClosure_of_boundedEnds (boundedEnds_two V) hE h s hH rA rB cleanup
    norm_num at p; exact p

end
end EG
