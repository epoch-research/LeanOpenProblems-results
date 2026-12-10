import Submission.StepTile

/-! # Containment of a stepped power in the unrestricted span

The old roots remain shared, and private interiors belong to the copy of the
old edge that generated them. A fresh shared root maps to its old color.
-/
namespace E571.Tile
open SimpleGraph

namespace StepModel
variable (T : Tile) (l p : ℕ)

/-- Send a copy of an edge interior to the interior of the corresponding power edge. -/
def embed : (T.step l).PowerV p → Net.SpanV (T.PowerV p) (Fin p × T.E) l
  | .inl (.inl r) => .inr (.inl (.inl r))
  | .inl (.inr c) => .inl c.val
  | .inr (i,.inl u) => .inr (.inl (.inr (i,u)))
  | .inr (i,.inr (e,j)) => .inr (.inr ((i,e),j))

private theorem embed_inj : Function.Injective (embed T l p) := by
  rintro ((r | c) | ⟨i, u | ⟨e,j⟩⟩) ((s | b) | ⟨m, v | ⟨f,k⟩⟩) h <;>
    simp_all [embed]
  rw [show c = b from Subtype.ext h]

private theorem embed_old (i : Fin p) (v : T.R ⊕ T.U) :
    embed T l p ((T.step l).slot i (oldV T l v)) = .inr (.inl (T.slot i v)) := by
  cases v <;> rfl

private theorem embed_route (i : Fin p) (e : T.E) (a : Fin (l+2)) :
    embed T l p ((T.step l).slot i (route T l e a)) = (T.powerNet p).point l (i,e) a := by
  refine Fin.cases ?_ (Fin.lastCases ?_ (fun j => ?_)) a
  · exact embed_old T l p i (T.net.src e)
  · change embed T l p ((T.step l).slot i (route T l e (Fin.last (l+1)))) =
        (T.powerNet p).point l (i,e) (Fin.last (l+1))
    rw [route_last, Net.point, Net.along_last]
    exact embed_old T l p i (T.net.dst e)
  · rw [route_mid, Net.point, Net.along_mid]; rfl

private theorem embed_adj (i : Fin p) (d : Edge T l) :
    ((T.powerNet p).span l).Adj (embed T l p ((T.step l).slot i (ends T l d).1))
      (embed T l p ((T.step l).slot i (ends T l d).2)) := by
  constructor
  · intro h
    apply (ends_adj T l d).ne
    have hslot : Function.LeftInverse (T.step l).old ((T.step l).slot i) := (T.step l).old_slot i
    exact hslot.injective (embed_inj T l p h)
  · apply Or.inl
    rcases d with u | ⟨e,j⟩
    · exact Or.inl ⟨T.slot i (.inr u), rfl, rfl⟩
    · exact Or.inr ⟨(i,e), j, embed_route T l p i e j.castSucc, embed_route T l p i e j.succ⟩

end StepModel

theorem step_sub (T : Tile) (l p : ℕ) : ((T.step l).powerNet p).graph ⊑ (T.powerNet p).span l := by
  refine ⟨⟨⟨StepModel.embed T l p, ?_⟩, StepModel.embed_inj T l p⟩⟩
  intro x y h
  obtain ⟨⟨i,d⟩,he⟩ := h
  have hp : s((T.step l).slot i (StepModel.ends T l d).1, (T.step l).slot i (StepModel.ends T l d).2) =
      s(x,y) := (congrArg (Sym2.map ((T.step l).slot i)) (StepModel.net_pair T l d)).symm.trans he
  rcases Sym2.eq_iff.mp hp with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact StepModel.embed_adj T l p i d
  · exact (StepModel.embed_adj T l p i d).symm

end E571.Tile
