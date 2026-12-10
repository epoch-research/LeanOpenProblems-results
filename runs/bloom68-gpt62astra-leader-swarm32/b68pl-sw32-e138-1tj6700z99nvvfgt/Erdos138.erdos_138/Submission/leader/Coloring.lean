import Submission.Endgame
import Submission.Macro
import Submission.TagSmall
import Submission.CountNear
import Submission.Params
import Submission.SpliceAdapter

/-! # Two-colorings of intervals of arbitrary geometric size

The torus macro-coloring splits arithmetic progressions into balanced ones and
ones with nearly integral scaled slopes. A sparse table of independent flips
at the digit-energy keys handles the latter without making the former
monochromatic. See `Assembly` for the two counts, and `Endgame` for the
passage to all sufficiently large lengths.
-/

namespace E138
open Filter

theorem interval_coloring (b : ℕ) : ∀ᶠ k : ℕ in atTop, ∃ f : ℕ → Fin 2,
    ∀ a d, 1 ≤ a → 0 < d → a+(k-1)*d ≤ b^k → ∀ c, ¬∀ i < k, f (a+i*d) = c := by
  apply geometric_avoidance macro_theorem _ _ parameters splice_spec
  · intro B m k K R N a d q hB hm hk hK hR _hq hcop hprod hKN hd hbd
    exact tag_le_two q hk hm hB hK hR hcop hprod hKN hd hbd
  · exact fun B m K _hB hm _hK => count_near B m K hm
end E138
