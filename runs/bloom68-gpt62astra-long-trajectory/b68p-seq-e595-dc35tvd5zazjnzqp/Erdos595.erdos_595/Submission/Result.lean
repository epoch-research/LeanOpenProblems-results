import Submission.Advance
import Submission.Blocks
import Submission.Diagonal
import Submission.Host
import Submission.Ramsey

/-!
# A four-clique-free graph with a monochromatic triangle in every countable edge coloring

The index type admits no safe coloring of its complete graph. Block matching
and the simultaneous tagged cones transfer that obstruction to the host graph.
-/

namespace Erdos595.Construction

universe u

private theorem level_surjective {I : Type u} [LinearOrder I] {B : Base I} (U : Arena B)
    [Nonempty U.V] [Nonempty (Hist B)] : Function.Surjective U.lev := by
  classical
  intro j
  let v := Classical.arbitrary U.V
  obtain ⟨a, _, stage, _⟩ := U.spawn (fun _ _ => 0) j (fun _ _ => v) (fun _ _ _ => False)
    (fun _ _ _ h => h.elim) (fun _ _ _ _ _ _ _ h => h.elim)
  exact ⟨_, stage (Classical.arbitrary (Request B)) (Classical.arbitrary (Hist B))⟩

/-- The constructed host is infinite and has no triangle-avoiding countable cover. -/
theorem exists_witness : ∃ (V : Type u) (_ : Infinite V) (g : SimpleGraph V),
    g.CliqueFree 4 ∧ ¬∃ H : ℕ → SimpleGraph V, (∀ i, (H i).CliqueFree 3) ∧ g = ⨆ i, H i := by
  classical
  obtain ⟨I, lo, wf, inf, mono⟩ := ramsey_index.{u}
  obtain ⟨B⟩ := blocks_exist I (Code I)
  obtain ⟨x, _⟩ := B.avoid (fun _ _ => ∅)
  have : Nonempty (Hist B) := ⟨(x, fun _ => Sum.inl ∅)⟩
  obtain ⟨U, nv⟩ := host_exists I (Hist B) (Request B)
  refine ⟨U.V, Infinite.of_surjective U.lev (level_surjective U), U.g, U.free, ?_⟩
  rintro ⟨H, h₃, hcov⟩
  obtain ⟨c, safe⟩ := cover_safe H h₃ hcov
  exact diagonal_false (U := U) (c := c) mono (advance safe)

end Erdos595.Construction
