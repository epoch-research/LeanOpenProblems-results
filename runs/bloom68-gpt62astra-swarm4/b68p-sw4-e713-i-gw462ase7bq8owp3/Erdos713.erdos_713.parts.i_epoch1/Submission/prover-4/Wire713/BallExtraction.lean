import Submission.Wire713.BallLocal

/-!
# Ball extraction for the rigidity step

`Wire713.ball_extraction` converts the variance, missed-wedge count and directed
partner cap into simultaneous full-ball estimates with uniform integer radii
and sizes. Only `δ d ≥ 1` and `δ s ≥ 1` are needed for rounding; the scale identity
`d² = s n` is not needed once the two budgets have been obtained.

For `0 < δ ≤ 1/100`, at most `δ n` centers are excluded, with total excluded
degree at most `δ n d`. The result plugs directly into `makeClusters` and
`round_from_balls`, or one can use the methods `BallEstimates.clusters` and
`BallEstimates.round`.
-/

open Finset Erdos713.ClusterRounding
open scoped Classical

namespace Wire713
noncomputable section

variable {V : Type*} [Fintype V]

/-- Integer and metric estimates on one and the same set of centers. The balls
are in the ambient vertex type, not in the induced graph on `good`. -/
structure BallEstimates (G : SimpleGraph V) (d s δ : ℝ) (good : Finset V) (h L U : ℕ) : Prop where
  good_card : (1 - δ) * (Fintype.card V : ℝ) ≤ (good.card : ℝ)
  outside_degree : (∑ v ∈ goodᶜ, (G.degree v : ℝ)) ≤ δ * (Fintype.card V : ℝ) * d
  degree_bounds : ∀ y ∈ good, (1 - δ ^ 2) * d ≤ (G.degree y : ℝ) ∧
    (G.degree y : ℝ) ≤ (1 + δ ^ 2) * d
  radius_le : (h : ℝ) ≤ 6 * δ * d
  lower_ge : (1 - 10 * δ) * s ≤ (L : ℝ)
  upper_le : (U : ℝ) ≤ (1 + 40 * δ) * s
  lower_pos : 0 < L
  upper_pos : 0 < U
  lo : ∀ y ∈ good, L ≤ (ball G y h).card
  hi : ∀ y ∈ good, (ball G y (2 * h)).card ≤ U

/-- Quantitative ball extraction from the two cleaned-graph budgets. We round
`4δd` up, `(1−6δ)s` down and `(1+30δ)s` up. -/
theorem ball_extraction (G : SimpleGraph V) (M : ℕ) {d s δ : ℝ}
    (hd : 0 < d) (hs : 0 < s) (hδ : 0 < δ) (hδmax : δ ≤ 1 / 100)
    (hdlarge : 1 ≤ δ * d) (hslarge : 1 ≤ δ * s) (hM : (M : ℝ) < d / 4)
    (hpartners : ∀ y x, G.Adj y x → ((partners G M y x).card : ℝ) ≤ (1 + δ ^ 10) * s)
    (hvar : (∑ v, ((G.degree v : ℝ) - d) ^ 2) ≤ 6 * δ ^ 10 * (Fintype.card V : ℝ) * d ^ 2)
    (hmiss : (missedWedges G M ((1 - δ ^ 2) * s) : ℝ) ≤
      10 * δ ^ 8 * (Fintype.card V : ℝ) * d ^ 2) :
    ∃ (good : Finset V) (h L U : ℕ), BallEstimates G d s δ good h L U := by
  obtain ⟨good, hcard, hout, hgood⟩ :=
    BallBudget.good_seed_budget G M hd hs hδ hδmax hpartners hvar hmiss
  let h := ⌈4 * δ * d⌉₊
  let L := ⌊(1 - 6 * δ) * s⌋₊
  let U := ⌈(1 + 30 * δ) * s⌉₊
  have hh : (h : ℝ) ≤ 5 * δ * d := by
    have hc := Nat.ceil_lt_add_one (by positivity : 0 ≤ 4 * δ * d)
    dsimp only [h]; linarith only [hc, hdlarge]
  have hL : (1 - 10 * δ) * s ≤ (L : ℝ) := by
    have hf := Nat.lt_floor_add_one ((1 - 6 * δ) * s)
    dsimp only [L]; linarith only [hf, hslarge]
  have hU : (U : ℝ) ≤ (1 + 40 * δ) * s := by
    have hc := Nat.ceil_lt_add_one (by positivity : 0 ≤ (1 + 30 * δ) * s)
    dsimp only [U]; linarith only [hc, hslarge]
  refine ⟨good, h, L, U, hcard, hout, fun y hy ↦ BallBudget.degree_bounds G (hgood y hy).1,
    ?_, hL, hU, ?_, ?_, ?_, ?_⟩
  · linarith only [hh, mul_nonneg hδ.le hd.le]
  · exact Nat.cast_pos.mp ((mul_pos (by linarith only [hδmax]) hs).trans_le hL)
  · exact Nat.ceil_pos.mpr (by positivity)
  · intro y hy
    obtain ⟨htyp, x, hseed⟩ := hgood y hy
    exact Nat.floor_le_of_le (BallLocal.small_ball G M hd hs hδ hδmax htyp hseed (Nat.le_ceil _)
      (hpartners y x hseed.1))
  · intro y hy
    exact Nat.cast_le.mp ((BallLocal.large_ball G M hd hs hδ hδmax (hgood y hy).1 hh hM
      (hpartners y)).trans (Nat.le_ceil _))

namespace BallEstimates

variable {G : SimpleGraph V} {d s δ : ℝ} {good : Finset V} {h L U : ℕ}

/-- Obtain the actual disjoint clusters without any further parameters. -/
theorem clusters (P : BallEstimates G d s δ good h L U) : Nonempty (Clusters G good h L U) :=
  makeClusters G good h L U P.lo P.hi

/-- Obtain both the unordered loss and the quotient edge lower bound directly
from the extraction certificate at any positive rounding tolerance. -/
theorem round (P : BallEstimates G d s δ good h L U) (η : ℝ) (hη : 0 < η) :
    ∃ Q : Clusters G good h L U,
      ((lostEdges G Q.C η).card : ℝ) ≤ ballLoss G good h U η ∧
      ((G.edgeFinset.card : ℝ) - ballLoss G good h U η) / (U : ℝ) ^ 2 ≤
        (quotient G Q.C η).edgeFinset.card :=
  round_from_balls G good h L U η P.lo P.hi hη P.upper_pos

end BallEstimates
end
end Wire713
