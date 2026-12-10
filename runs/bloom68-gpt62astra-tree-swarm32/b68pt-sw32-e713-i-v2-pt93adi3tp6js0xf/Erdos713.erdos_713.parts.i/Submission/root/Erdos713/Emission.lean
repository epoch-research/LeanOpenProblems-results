import Submission.Erdos713.ChooseTrace

/-! Reading the edges of each equality cell and the final crossing edge out of a selected trace. -/
open scoped Classical
namespace E713.Fine
open PPath RunKernel
variable {V W : Type*} [Fintype V] [DecidableEq V] [DecidableEq W]

/-- A positive selected path carries the six edges of every `K_{3,2}` cell and the last edge. -/
theorem emits (D : SimpleGraph V) {K : ℕ} {Δ : ℝ} {pin : V → V → Finset W} {near : W → Finset V}
    {k : ℕ} {a b : V} {r : Trace k V} (hS : Bi (A D Δ)) (h : 0 < wfun D K Δ pin near k a b r) :
    (∀ j : Fin k, Wedge.CellShape D K (states a r j.castSucc) (r j).1 (r j).2.1 (r j).2.2.1 (r j).2.2.2 ∧
       Wedge.safeRoles pin near (states a r j.castSucc) (r j).1 (r j).2) ∧
      D.Adj (states a r (Fin.last k)) b := by
  have q := (weight_pos_iff (fun _ => Wedge.strongRecord_nonneg D K Δ pin near) hS.nn a b r).mp h
  refine ⟨fun j => Wedge.strongRecord_support D (q.1 j), ?_⟩
  by_contra hz
  have := q.2
  simp [A,Wedge.adjWeight,Wedge.ind,hz] at this

end E713.Fine
