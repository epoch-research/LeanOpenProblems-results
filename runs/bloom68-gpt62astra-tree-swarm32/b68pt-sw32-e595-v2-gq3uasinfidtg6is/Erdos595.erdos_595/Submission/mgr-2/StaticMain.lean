import Submission.StaticEnd
import Submission.Sizes
import Submission.Cover

/-! Assembling the arrow graph using the static history construction. -/
namespace Erdos595.Static
open Erdos595.Sizes
universe u

theorem exists_graph : ∃ (V : Type u) (_ : Infinite V) (G : SimpleGraph V),
    G.CliqueFree 4 ∧ ¬∃ H : ℕ → SimpleGraph V, (∀ i, (H i).CliqueFree 3) ∧ G = ⨆ i, H i := by
  classical
  obtain ⟨A, loA, woA, htri⟩ := large_triangle.{u}
  let _ := loA
  let _ := woA
  obtain ⟨I, loI, _, hsh⟩ := large_shift (A → A → ℕ)
  let _ := loI
  obtain ⟨L, hL⟩ := uniform_injection I ((A → Tag I → A → ℕ) → I → Prop)
  obtain ⟨J, hJ⟩ := uniform_injection (Slot A I L) (L → A → Slot A I L → ℕ)
  let G := graph A I L J
  have hmk (c : Point A I L J → Point A I L J → ℕ) : ∃ x y z,
      G.Adj x y ∧ G.Adj y z ∧ G.Adj x z ∧ c x y = c y z ∧ c y z = c x z := by
    obtain ⟨f, hf⟩ := exists_run c hL hJ
    exact mono_of_run c f hf htri hsh
  exact ⟨Point A I L J, infinite_of_mono G hmk, G, graph_four_free A I L J,
    bad_of_mono G hmk⟩

end Erdos595.Static
