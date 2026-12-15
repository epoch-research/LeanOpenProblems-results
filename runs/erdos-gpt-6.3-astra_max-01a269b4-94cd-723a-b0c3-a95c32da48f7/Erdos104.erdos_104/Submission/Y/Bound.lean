import Submission.Y.Diameter
import Submission.Y.Regular
import Submission.Y.Euclidean
import Submission.X.Final

/-!
# Uniform estimates for all finite point sets in the original Euclidean plane

## Guide to the proof

Interchange points and centers: a point of the given set now indexes a unit circle,
and a circle being counted now gives a point common to at least three circles.
`Count.original` implements this in coordinates. The estimates below use two cases:

* `Count.diameter` bounds the number of centers witnessed by a diameter by counting
  common neighbors in the distance-two graph.
* For all other centers select a transverse triple. Fixing three choices of side
  makes every pair projection injective (`Count.extract`). Thus a counterexample
  would give `A.Dense (fun _ _ => True)`, with size measured by the largest of
  the three vertex classes. The main theorem used here is `Flex.no_dense` in
  `Submission.X.Final`.

The argument for `Flex.no_dense` has the following dependencies:

1. `Cu.grid_bound` (`Submission.Grid`) rules out arbitrarily large incidence grids
   indexed by pairs of disjoint subsets, with union as third index. An ultrapower
   and a diagram of algebraic dependencies give compatible variations of three
   centers. Their normal velocities yield a forbidden relation on finite orbits.
   The `D` files turn this into a density obstruction: one cannot split every
   nontrivial subsystem by additive labels (`D.no_hereditary`). Its localized
   version `D.no_patch` and the analytic covering `D.secant_cover` are used later
   to extend identities from triples to whole lines.
2. `A.get_band` and `M.stages` find transverse families in charts with vanishing
   chord errors. `W.window` controls the magnification using a prescribed population
   scale and a budget on crossings. The `T` and `Z` files use rank order along the
   curves and iterated ultrafilters to take limits in those windows. In particular
   the population scale can be held fixed while the chart error goes to zero.
   `H.flat` gives constant crossing density along each active limiting line.
3. A label is required to vary slowly in rank and satisfy the affine relation in
   slope at the selected triples, up to vanishing mean error. The coordinates
   include 1 and slope. `B.highest` allows a choice of maximal supported rank.
   `G.mix` uses this maximality for extra labels and products evaluated on partner
   lines. `N.compatible` then represents continuously varying velocities by a
   single vector field paired with the labels.
4. `I.sane` packages the maximal arrangement. `I.ruled` extends analytic identities
   along the lines through its supported triples; `I.seed` gives exact finite lifts
   of the central incidences. In `J.rigid`, the directional second differences of
   the field are smoothed and differentiated. Extension along a pencil forces a
   cubic identity. The possible curvature terms are excluded by that identity and
   a finite difference argument. What remains is quadratic and admits the exact
   affine extension `J.affine_rel` on each lifted triple.
5. `U.exclude_source` normalizes the discrepancy of the true contacts from those
   lifts, minimizing over the affine corrections. The rigidity result would give
   a further correction improving the minimum. Here one needs to pass from the
   support back to individual central lines: `U.gather` finds separated contacts
   with both partners meeting a smaller concentric disk. `U.Motion.spread` propagates the
   polynomial identity outwards.
6. The `V` and `X` files supply the curvature data used in that contradiction.
   The ordinary and opposite-orientation cases use the first circular bend.
   For the common orientation the chart removes lower order terms; the relevant
   scale is `qr(q²+r²)` for angular scale `q` and zoom radius `r`. A third family
   may be vertical before the shear. For these lines no curvature prescription is needed,
   but `Flex.Pole.steep_develop` still obtains a polynomial velocity by rationalizing
   the chord equation and interpolating at sixteen contacts.
-/

noncomputable section
namespace Erdos104.Count
open Erdos104 Cu A D Filter Topology Finset
open scoped Classical EuclideanGeometry
variable {P Q : Finset Pt} {a b c p x y : Pt}

private lemma regular_bound {ε : ℝ} (he : 0 < ε) : ∀ᶠ n : ℕ in atTop,
    ∀ (d : Draw) (E : System), Good d E → N E ≤ n → (E.card:ℝ) ≤ ε * (n:ℝ)^2 := by
  obtain ⟨L,hL⟩ : ∃ L : ℕ, ∀ (d : Draw) (E : System), Good d E → L ≤ N E →
      (E.card:ℝ) ≤ ε * (N E:ℝ)^2 := by
    by_contra! hn
    apply Flex.no_dense
    refine ⟨ε,he,fun L => ?_⟩
    obtain ⟨d,E,hg,hl,hc⟩ := hn L
    exact ⟨d,E,hg,trivial,hl,hc.le⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ((L:ℝ)^2/ε))]
    with n hn d E hg hsize
  by_cases h : L ≤ N E
  · exact (hL d E hg h).trans (by gcongr)
  have h' := le_of_not_ge h
  have hcard : (E.card:ℝ) ≤ (N E:ℝ)^2 := (ratio_bounds hg.slim).1.trans (ratio_bounds hg.slim).2
  have hnn : (n:ℝ) ≤ (n:ℝ)^2 := by exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) n
  exact hcard.trans ((show (N E:ℝ)^2 ≤ (L:ℝ)^2 by gcongr).trans
    (((div_le_iff₀' he).mp hn).trans (mul_le_mul_of_nonneg_left hnn he.le)))

lemma rich_bound {ε : ℝ} (he : 0 < ε) : ∀ᶠ n : ℕ in atTop, ∀ (P Q : Finset Pt), P.card = n →
    (∀ p ∈ Q, Rich P p) → (Q.card:ℝ) ≤ ε * (n:ℝ)^2 := by
  filter_upwards [regular_bound (show 0 < ε/16 by positivity),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (3/(ε/2)^2))] with n hn hn' P Q hp hq
  let S := Q.filter (Transverse P)
  let T := Q.filter fun x => ¬ Transverse P x
  obtain ⟨d,E,hg,hm,hc⟩ := Count.extract (P:=P) (Q:=S) fun _ h => (mem_filter.mp h).2
  have hS := hn d E hg (hm.trans_eq hp)
  have hT : (T.card:ℝ)^2 ≤ 3 * (n:ℝ)^3 := by
    rw [← hp]
    apply diameter
    intro p h
    exact (cases_of_rich (hq p (mem_filter.mp h).1)).resolve_left (mem_filter.mp h).2
  have hT' : (T.card:ℝ) ≤ ε/2 * (n:ℝ)^2 := by
    apply le_of_sq_le_sq _ (by positivity)
    calc
      _ ≤ 3 * (n:ℝ)^3 := hT
      _ ≤ (ε/2)^2 * n * (n:ℝ)^3 := mul_le_mul_of_nonneg_right ((div_le_iff₀' (by positivity)).mp hn')
        (by positivity)
      _ = _ := by ring
  have heq : S.card + T.card = Q.card := card_filter_add_card_filter_not _
  rw [← heq,Nat.cast_add]
  linarith only [hc,hS,hT']

theorem uniform {ε : ℝ} (he : 0 < ε) : ∀ᶠ n : ℕ in atTop, ∀ (P : Finset ℝ²), P.card = n →
    ((circles P).ncard:ℝ) ≤ ε * (n:ℝ)^2 := by
  filter_upwards [rich_bound he] with n hn P hp
  obtain ⟨U,V,hU,hV,h⟩ := original P
  rw [← hV]
  exact hn U V (hU.trans hp) h
end Erdos104.Count
