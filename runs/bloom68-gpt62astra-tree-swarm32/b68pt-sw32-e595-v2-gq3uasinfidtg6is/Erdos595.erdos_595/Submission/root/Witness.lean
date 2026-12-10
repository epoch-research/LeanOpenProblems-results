import Submission.Final
import Submission.Host
import Submission.Recursion
import Submission.Sizes
import Submission.Stage

/-!
# A graph with the countable edge-Ramsey property for triangles

Choose the role order large enough to force a monochromatic triangle in a
virtual table of colors. The shift graph on tags is chosen afterwards, so
that two composable tags must share their whole table. Finally the keys are
chosen large enough to transport a color from one prescribed key to another.
All three parameters are fixed before constructing the layered graph.
-/

universe u

namespace Erdos595.Fusion
open Erdos595.Sizes

theorem witness : ∃ (V : Type u) (_ : Infinite V) (G : SimpleGraph V),
    G.CliqueFree 4 ∧ ¬∃ c, SafeColor G c := by
  classical
  obtain ⟨A, ordA, wfA, ramsey⟩ := large_triangle.{u}
  let _ : LinearOrder A := ordA
  let _ : WellFoundedLT A := wfA
  obtain ⟨a₀, -, -, -⟩ := ramsey (fun _ _ => 0)
  let _ : Nonempty A := ⟨a₀⟩
  obtain ⟨I, ordI, _, shift⟩ := large_shift (A → A → ℕ)
  let _ : LinearOrder I := ordI
  obtain ⟨K, uni⟩ := uniform_injection I (Tag I × A × ℕ → Prop)
  have hu : Uni A I K := uni
  obtain ⟨e, -⟩ := hu (fun _ _ => False)
  obtain ⟨t, -, -⟩ := shift (fun _ _ _ => 0)
  let _ : Nonempty (Site A I K) := ⟨(fun _ => e, t)⟩
  obtain ⟨H⟩ := exists_host A K (Site A I K)
  refine ⟨H.V, H.inf, H.G, H.free, ?_⟩
  rintro ⟨c, hc⟩
  obtain ⟨d, hd⟩ := realize_stages (Good H c) (exists_good H c hu)
  exact final_contra H c hc d hd shift ramsey

end Erdos595.Fusion
