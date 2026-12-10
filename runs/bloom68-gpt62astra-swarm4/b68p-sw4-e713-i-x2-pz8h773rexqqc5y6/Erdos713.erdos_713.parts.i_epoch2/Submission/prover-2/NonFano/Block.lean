import Submission.NonFano.Pattern

namespace NonFano
open SimpleGraph

/-- Three coordinate sorts and their disjoint transversals. -/
structure Block (V : Type*) (G : SimpleGraph V) where
  root : V
  axis : Fin 3 → V
  side : Fin 3 → Finset V
  lines : Finset V
  val : (w : lines) → (i : Fin 3) → side i
  axis_inj : Function.Injective axis
  root_adj : ∀ i, G.Adj root (axis i)
  side_adj : ∀ i (x : side i), G.Adj x (axis i)
  line_adj : ∀ w i, G.Adj (val w i) w
  root_off : ∀ i, root ∉ side i
  axes_off : ∀ i j, axis i ∉ side j
  sides_disj : ∀ i j, i ≠ j → Disjoint (side i) (side j)
  root_out : root ∉ lines
  axes_out : ∀ i, axis i ∉ lines
  side_out : ∀ i, Disjoint (side i) lines
  pair_det : ∀ (w v : lines) i j, i ≠ j → val w i = val v i → val w j = val v j → w = v

end NonFano
