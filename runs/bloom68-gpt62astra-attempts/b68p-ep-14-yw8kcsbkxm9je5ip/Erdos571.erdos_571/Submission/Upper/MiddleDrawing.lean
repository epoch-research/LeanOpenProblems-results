import Submission.Upper.MiddleGreedy
import Submission.Upper.MiddleRead

/-! # Drawing a parent forest in ordinary stars with a complete cross relation -/

namespace Erdos571.Local.Middle
open Finset SimpleGraph

variable {N V : Type*} {G : SimpleGraph V} {R : V → V → Prop} {t b D u : ℕ}

/-- `none` names the center of an ordinary star, `some i` its `i`th neighbor. -/
def starValue (s : Star V t) : Option (Fin t) → V
  | none => s.1
  | some i => s.2 i

structure StarDrawing (G : SimpleGraph V) (t : ℕ) (R : V → V → Prop) (parent : N → Option N) where
  star : N → Star V t
  distinct : Function.Injective (fun p : N × Option (Fin t) ↦ starValue (star p.1) p.2)
  ordinary : ∀ x i, G.Adj (star x).1 ((star x).2 i)
  cross : ∀ x p, parent x = some p → ∀ i j, R ((star p).2 i) ((star x).2 j)

/-- Reusable bounded greedy embedding from transitioned ordinary lists. The
state's block can be just its star, or include auxiliary positions to reserve.
Only active-to-active moves with a complete cross relation need be supplied. -/
theorem draw_stars {S J : Type*} [Fintype N] [Fintype J] (parent : N → Option N) (rank : N → ℕ)
    (earlier : ∀ x p, parent x = some p → rank p < rank x)
    (head : S → Star V t) (block : S → J → V) (port : Option (Fin t) ↪ J)
    (view : ∀ s j, block s (port j) = starValue (head s) j)
    (active : S → Prop) (seed : ∃ s, active s)
    (ordinary : ∀ s, active s → ∀ i, G.Adj (head s).1 ((head s).2 i))
    (step : ∀ s, active s → ∀ T : Finset V, T.card ≤ Fintype.card N * Fintype.card J →
      ∃ z, active z ∧ (∀ i j, R ((head s).2 i) ((head z).2 j)) ∧
        Function.Injective (block z) ∧ ∀ j, block z j ∉ T) : Nonempty (StarDrawing G t R parent) := by
  obtain ⟨f,ok,links,inj⟩ := greedy_blocks parent rank earlier block active
    (fun s z ↦ ∀ i j, R ((head s).2 i) ((head z).2 j)) seed step
  refine ⟨⟨fun x ↦ head (f x),?_,fun x ↦ ordinary _ (ok x),links⟩⟩
  rintro ⟨x,i⟩ ⟨y,j⟩ eq
  have he : (x,port i) = (y,port j) := inj (by simpa only [view] using eq)
  obtain ⟨hxy,hij⟩ := Prod.mk.inj he
  exact Prod.ext hxy (port.injective hij)

private def port (b t : ℕ) : Option (Fin t) ↪ Positions b t where
  toFun
    | none => centerPos b t
    | some i => listPos b i
  inj' := by
    rintro (_|i) (_|j) e <;> simp_all [centerPos,listPos,Fin.ext_iff] <;> omega

/-- Number of ways to specify a lost choice, with a blacklist large enough
for the blocks of an entire `N`-node forest. -/
def hitBudget (N b t : ℕ) := (b+t+1)*(N*(b+t+1)+(b+t+1))

/-- Application to the movable-middle multigraph: move from the current
star, including when several children are taken from one parent. -/
theorem Core.draw_stars [Fintype N] [Fintype V] [DecidableRel G.Adj] (C : Core G b t R u)
    (deg : ∀ v, G.degree v ≤ D) (parent : N → Option N) (rank : N → ℕ)
    (earlier : ∀ x p, parent x = some p → rank p < rank x)
    (room : hitBudget (Fintype.card N) b t * D^(b+t) < u) : Nonempty (StarDrawing G t R parent) := by
  apply Middle.draw_stars parent rank earlier dst read (port b t) (fun e j ↦ ?_)
    (fun e ↦ e ∈ C.family) C.nonempty (fun e he ↦ (mem_transitions.mp (C.valid he)).1)
  · intro e he T size
    have bound : T.card ≤ Fintype.card N * (b+t+1) := by simpa only [Positions,Fintype.card_fin] using size
    obtain ⟨z,hz,moved,inj,fresh⟩ := C.extend deg he T (lt_of_le_of_lt (by unfold hitBudget; gcongr) room)
    exact ⟨z,hz,fun i j ↦ moved ▸ (mem_transitions.mp (C.valid hz)).2.2 i j,inj,fresh⟩
  · cases j with
    | none => exact read_center e
    | some i => exact read_list e i

end Erdos571.Local.Middle
