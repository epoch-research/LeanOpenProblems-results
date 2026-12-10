import Submission.Clean
import Submission.Shadow
import Submission.Regularize
import Submission.Shapes

/-! # The two-pole exponent transfer

Stretch the edges of a bipartite graph to private paths of length `h+1`, then add two
poles adjacent to the original vertices of their respective color classes. The excess
of the upper-bound exponent over one transforms by `x ↦ 1/(h+2-x)`.

In an almost regular host, many short paths over the same endpoints either give the
routing directly (`heavy_core`, `rich_routes`), or their extensions can be discarded
(`clean_supply`). In the remaining long paths, fix both endpoints as poles. Bounded
multiplicity on shorter intervals controls collisions at each interior position, leaving
a dense bipartite shadow with disjoint interiors that realizes the old graph.
-/

namespace TuranReal

/-- Upper bound for the two-pole shape with `h` private interior vertices per edge. -/
theorem twoPole_upper (F : Shape) (h : ℕ) (x : ℝ) (hx : 0 ≤ x) (hx' : x < 1)
    (hc : Coherent F) (hi : Function.Injective (fun e : F.E => (F.src e, F.dst e)))
    (hu : Upper F x) : Upper (TwoPole.shape F h) (1 / ((h : ℝ) + 2 - x)) := by
  have hd : 1 < (h : ℝ) + 2 - x := by linarith [Nat.cast_nonneg (α := ℝ) h]
  have hpos := zero_lt_one.trans hd
  have reg := shadow_transfer F h x hx hx' hc hu (clean_supply F h) (fun _ => hi)
  obtain ⟨C,hC,force⟩ := unregularize F h _ (one_div_pos.mpr hpos) ((div_lt_one hpos).mpr hd) reg
  exact ⟨C, hC, fun V _ G _ hg => TwoPole.occurs_of_routes F h G (force V G hg)⟩

end TuranReal
