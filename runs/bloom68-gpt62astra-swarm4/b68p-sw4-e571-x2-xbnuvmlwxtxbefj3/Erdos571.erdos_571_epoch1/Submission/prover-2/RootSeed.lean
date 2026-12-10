import Submission.RootTemplate
import Submission.SeedBound

/-! The rooted seed is a path with two edges. Taking `t` copies at its common root
gives the subdivided star with `t` arms, including the isolated root when `t = 0`. -/

namespace Erdos571.RootTemplate

open SimpleGraph

/-- The root and the tip of an arm both point to its middle vertex. -/
def seedTemplate : RootTemplate where
  R := Fin 1
  U := Fin 2
  E := Fin 2
  l := fun e => if e = 0 then .inl 0 else .inr 1
  h := fun _ => .inr 0
  side := Sum.elim (fun _ => false) (fun a => decide (a = 0))
  side_l := by decide
  side_h := by decide
  inj := by decide
  nonroot := fun _ => Or.inr ⟨0, rfl⟩

/-- The rooted power is literally the spider graph on its named vertices. -/
theorem seed_graph (t : ℕ) : seedTemplate.graph t = spiderGraph t := by
  ext x y
  rcases x with a | ⟨i, a⟩ <;> rcases y with b | ⟨j, b⟩ <;>
    fin_cases a <;> fin_cases b <;>
      simp [graph, seedTemplate, spiderGraph, Fin.exists_fin_two, Prod.ext_iff, eq_comm]

theorem seed_both : seedTemplate.Both := by
  intro s
  cases s with
  | false => exact ⟨(1 : Fin 2), rfl⟩
  | true => exact ⟨(0 : Fin 2), rfl⟩

theorem seed_cardU : Fintype.card seedTemplate.U = 2 := Fintype.card_fin 2

theorem seed_cardE : Fintype.card seedTemplate.E = 2 := Fintype.card_fin 2

theorem seed_connected (t : ℕ) : (seedTemplate.graph t).Connected := by
  rw [seed_graph]
  exact (spiderGraph_isTree t).connected

theorem seed_linear (t : ℕ) :
    ∃ C : ℝ, ∀ n : ℕ, (extremalNumber n (seedTemplate.graph t) : ℝ) ≤ C * (n : ℝ) := by
  rw [seed_graph]
  exact spiderGraph_linear t

end Erdos571.RootTemplate
