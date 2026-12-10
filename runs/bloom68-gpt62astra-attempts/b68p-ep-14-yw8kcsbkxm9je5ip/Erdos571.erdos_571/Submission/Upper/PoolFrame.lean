import Submission.Upper.PoolBoard
import Submission.Upper.MiddleFrame

/-! Ordinary stars with a complete rich relation across the two colors of
the *unsplit* core. A spare slot handles terminals even when there are no
sheets; short roots, hub copies and shared terminals all have distinct names. -/

namespace Erdos571.Local.Pool
open Finset SimpleGraph Batch Hub

variable {N V : Type} {G : SimpleGraph V} {h b k t Q : ℕ} {a : Hubs h → ℕ}

abbrev StarPos (N : Type) (b : ℕ) := N × Option (Fin b)

structure Stars (G : SimpleGraph V) (N : Type) (b : ℕ) where
  name : StarPos N b ↪ V
  edge : ∀ i j, G.Adj (name (i,none)) (name (i,some j))

lemma Board.stars [Fintype N] {Y : Finset V} {M : ℕ} (B : Board G Y M) (col : N → Bool)
    (T : Finset V) (room : T.card + Fintype.card (StarPos N b) < M) :
    ∃ S : Stars G N b, (∀ i j, S.name (i,some j) ∈ B.side (col i)) ∧ ∀ p, S.name p ∉ T := by
  let par : StarPos N b → Option (StarPos N b) := fun (i,j) ↦ j.map fun _ ↦ (i,none)
  let rank : StarPos N b → ℕ := fun p ↦ if p.2.isSome then 1 else 0
  let side : StarPos N b → Bool := fun (i,j) ↦ if j.isSome then col i else !(col i)
  obtain ⟨f,ok,avoid,adj⟩ := B.forest par rank side (by
    rintro ⟨i,_|j⟩ p he <;> simp [par] at he; subst p; exact Nat.zero_lt_one) (by
    rintro ⟨i,_|j⟩ p he <;> simp [par] at he; subst p; simp [side]) T room
  exact ⟨⟨f,fun i j ↦ adj (i,some j) (i,none) rfl⟩,fun i j ↦ ok (i,some j),avoid⟩

/-- Forget unused stars after choosing which family supplies each core node. -/
def Stars.splice (S U : Stars G N b) (col : N → Bool) (apart : ∀ p q, S.name p ≠ U.name q) : Stars G N b where
  name := ⟨fun p ↦ if col p.1 then U.name p else S.name p,by
    intro p q eq; dsimp only at eq; split_ifs at eq
    · exact U.name.injective eq
    · exact (apart _ _ eq.symm).elim
    · exact (apart _ _ eq).elim
    · exact S.name.injective eq⟩
  edge i j := by
    change G.Adj (if col i then U.name (i,none) else S.name (i,none)) (if col i then U.name (i,some j) else S.name (i,some j))
    cases he : col i
    · exact S.edge i j
    · exact U.edge i j

def color (x : Root a) : Bool := decide (Middle.coreRank x % 2 = 1)

private lemma flip_rank (u v : Root a) (he : Middle.coreRank v = Middle.coreRank u + 1) : color u ≠ color v := by
  unfold color; rw [he]; by_cases hu : Middle.coreRank u % 2 = 1 <;> simp [hu] <;> omega

private def slotPos : Slots a t ↪ StarPos (Root a) (t+1) where
  toFun
    | .inl (.inl i) => (.inl i,none)
    | .inl (.inr l) => (.inr l,some (Fin.last t))
    | .inr (z,i) => (.inl i,some z.castSucc)
  inj' := by rintro ((i|l)|⟨z,i⟩) ((j|m)|⟨w,j⟩) e <;> simp_all

/-- All that is used of rich pairs is a complete relation from the first
color's active list slots to the second color's active list slots. -/
def Stars.frame [Fintype V] (S : Stars G (Root a) (t+1))
    (cross : ∀ u v, color u = false → color v = true → ∀ i j,
      RichEnds G k Q (S.name (u,some i)) (S.name (v,some j))) : Frame a k t G Q := by
  refine ⟨slotPos.trans S.name,fun z i ↦ (S.edge (.inl i) z.castSucc).symm,?_⟩
  have both (u v : Root a) (diff : color u ≠ color v) (i j) :
      RichEnds G k Q (S.name (u,some i)) (S.name (v,some j)) := by
    cases hu : color u <;> cases hv : color v
    · exact (diff (hu.trans hv.symm)).elim
    · exact cross u v hu hv i j
    · exact Middle.rich_reverse (cross v u hv hu j i)
    · exact (diff (hu.trans hv.symm)).elim
  rintro z (i|l)
  · exact both (.inl i.castSucc) (.inl i.succ) (flip_rank _ _ rfl) _ _
  · exact both (.inl l.1) (.inr l) (flip_rank _ _ rfl) _ _

end Erdos571.Local.Pool
