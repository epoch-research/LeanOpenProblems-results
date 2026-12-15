import Submission.Diagrams
import Submission.Header
import Submission.Transport
import Submission.Move

/-! # Simultaneous entropy bound for short distances -/
namespace Erdos66.Book
open Filter Real Finset

theorem few (q : Params) : ∀ᶠ b : ℕ in atTop, ∀ B : Book, B.Valid q b → B.Few q b := by
  classical
  have hlim : Tendsto (fun b : ℕ ↦ q.c * b) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop q.hc
  filter_upwards [hlim.eventually_ge_atTop q.R, sites q, header_count q, diagram_count q]
    with b hR hs hh hd
  intro B hv τ u p f I hI
  have had : ∀ a ∈ I, B.Adjacent q a b := by
    intro a ha
    have h := mem_neighborhood.mp (hI.1 ha)
    have d : (b:ℝ)-a ≤ q.c*b := by
      rw [← Nat.cast_sub h.1]
      exact le_trans (Nat.cast_le.mpr (hI.2 _ ha)) hR
    exact ⟨(hv a h).toGeo.align d, hv a h, h, hI.2 _ ha, d⟩
  refine code_count hI (B.header b) (fun a ↦ B.diagram τ u f a b) _ (hh B hv)
    (fun a ha ↦ hd (had a ha) τ u f) ?_
  intro n n' hn hm
  funext i j
  refine sum_congr rfl fun a ha ↦ ?_
  have h := had a ha
  exact le_antisymm (move_line h (hs B hv) (transport h) hn (matched (hm a ha)) i j)
    (move_line h (hs B hv) (transport h) hn.symm (matched (hm a ha).symm) i j)

end Erdos66.Book
