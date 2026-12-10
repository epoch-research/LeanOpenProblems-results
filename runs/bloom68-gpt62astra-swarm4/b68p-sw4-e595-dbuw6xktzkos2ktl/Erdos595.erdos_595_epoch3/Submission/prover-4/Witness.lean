import Submission.Clock
import Submission.Replay
import Submission.Palette

/-! Combining the clock, the K₄-free ticket graph, and the palette contradiction. -/
namespace Erdos595.Protocol
open SimpleGraph
universe u

theorem witness : ∃ (V : Type u) (_ : Infinite V) (G : SimpleGraph V),
    G.CliqueFree 4 ∧ ¬Cover.HasCover G := by
  classical
  obtain ⟨I, R, _, _, ⟨F⟩⟩ := exists_frame
  obtain ⟨B, hB, hr⟩ := exists_replay I R F
  let W := Point I R B
  let G : SimpleGraph W := Trace.graph F.geom
  have h4 : G.CliqueFree 4 := Trace.graph_cliqueFree F.geom
  have bad (c : W → W → ℕ) (s : ∀ x y, c x y = c y x) : ¬ Cover.TriSafe G c := by
    obtain ⟨p,hp⟩ := hr c
    exact impossible_play F c p hp s
  -- Adjoin isolated vertices, and lift to the universe of the statement.
  obtain ⟨q,hq⟩ := hr (fun _ _ => 0)
  obtain ⟨a, _⟩ := F.late (fun j => (q j).winner) (win_bound F _ q hq)
  let : Nonempty W := ⟨vertex q a (q a).rep⟩
  let V := ULift.{u} (W ⊕ ℕ)
  let f : W ↪ V := Function.Embedding.inl.trans Equiv.ulift.symm.toEmbedding
  refine ⟨V, inferInstance, G.map f, cliqueFree_map_iff.mpr h4, ?_⟩
  intro cover
  obtain ⟨c, sym, safe⟩ := Cover.hasCover_iff.mp cover
  apply bad (fun x y => c (f x) (f y)) (fun x y => sym _ _)
  intro x y z xy yz zx
  exact safe _ _ _ (map_adj_apply.mpr xy) (map_adj_apply.mpr yz) (map_adj_apply.mpr zx)

end Erdos595.Protocol
