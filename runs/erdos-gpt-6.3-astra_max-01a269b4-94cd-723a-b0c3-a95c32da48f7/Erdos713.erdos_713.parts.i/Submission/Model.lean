import Submission.Skolem
import Submission.Replicate
import Submission.Restrict
import Submission.Mass
import Submission.Select
import Submission.Budget
import Submission.Guards

/-!
# A model of all the finite incidence estimates

Pass to a countable subset closed under one-point extensions, retaining a
repeated wedge of full dimension. This allows the copy operation to act on
all of the resulting structure, not just on individual finite configurations.
-/

namespace EP713
open Finset
open scoped Classical

namespace Tower

theorem model (T : Tower) : ∃ V : Type, Nonempty (World V) := by
  obtain ⟨a,b,x,⟨hne,ha,hb,y,hy,hya,hyb⟩,hd⟩ := T.rank_repeated
  obtain ⟨S,hS,hc,h⟩ := T.rich_set {a,b,x,y}
  let : Countable S := hc.to_subtype
  let a' : S := ⟨a,hS (by simp)⟩
  let b' : S := ⟨b,hS (by simp)⟩
  let x' : S := ⟨x,hS (by simp)⟩
  let y' : S := ⟨y,hS (by simp)⟩
  refine ⟨S, ⟨T.subgraph S, T.subrank S, T.subrank_isDim S, T.subrank_vertex S,
    T.subrank_inc S, T.rich_replicate S h, T.subrank_locked S, ?_⟩⟩
  refine ⟨a',b',x',⟨fun e => hne (congrArg Subtype.val e), ha, hb,
    y',fun e => hy (congrArg Subtype.val e), hya, hyb⟩, ?_⟩
  rw [subrank, image_insert, image_insert, image_singleton]
  exact hd

end Tower

theorem world_of_powerLaw (h : PowerLaw) : ∃ V : Type, Nonempty (World V) := by
  obtain ⟨T⟩ := selectTower h guardsExist budgetsExist
  exact T.model

end EP713
