import Submission.EuclideanThreeRowInputs
import Submission.RetainedMargin
import Submission.DistanceSlice

/-! # A common clipped cloud and dense physical direction rows in Euclidean three-space

The point set is chosen by the genuine square-root line-clipping theorem, *before* selecting
good pins. `eventually_prepared` is unconditional. `eventually_rows` makes the radial pin and
plane-selector inputs explicit. It does not assume a Householder profile, rank estimate, dense
graph, or a second selection of the retained point set.
-/

noncomputable section
namespace Erdos1083.EuclideanThreeRows
open Finset Filter

/-- Natural selector budget on the original, not the retained, population scale. -/
def degreeLimit (n : ℕ) (η : ℝ) : ℕ := ⌊(n:ℝ)^((2:ℝ)/3+η)⌋₊

theorem degreeLimit_le (n : ℕ) (η : ℝ) : (degreeLimit n η : ℝ) ≤ (n:ℝ)^((2:ℝ)/3+η) :=
  Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg _) _)

/-- A clipped subset of an `n`-point cloud and all the finite margins used by the physical
row and motion estimates. In particular, the square-root cap is on lines of this same `Q`. -/
structure Prepared (n : ℕ) (δ : ℝ) (P Q : Finset Point) : Prop where
  subset : Q ⊆ P
  upper : Q.card ≤ n
  half : n ≤ 2*Q.card
  line_cap : ∀ a u : Point, ‖u‖=1 → (EuclideanLineClip.bag Q a u).card ≤ n.sqrt
  original_palette : (distinctDistances Q : ℝ) ≤ (n : ℝ)^((2:ℝ)/3)
  retained_palette : (distinctDistances Q : ℝ) < (Q.card : ℝ)^((2:ℝ)/3-min (δ/2) (1/3))
  cube : (distinctDistances Q+1)^3 ≤ Q.card^2
  linear : 256*(distinctDistances Q+1) ≤ Q.card

/-- No good-pin or interpolation assumption is needed to obtain this `Q`. -/
theorem eventually_prepared {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ P : Finset Point, P.card = n →
      (distinctDistances P : ℝ) < (n:ℝ)^((2:ℝ)/3-δ) → ∃ Q, Prepared n δ P Q := by
  filter_upwards [EuclideanLineClip.eventual_prune_half hδ,
    RetainedMargin.three 2 256 (by decide) hδ, eventually_ge_atTop (1:ℕ)] with n hpr hmar h1 P hp hs
  obtain ⟨Q,hQ,hsize,hcap⟩ := hpr P hp hs
  have hsub := DistanceSlice.subset_palette hQ
  have hgap := lt_of_le_of_lt (Nat.cast_le.mpr hsub) hs
  obtain ⟨hr,hc,hl⟩ := hmar Q.card (distinctDistances Q) hsize hgap
  have hn : (1:ℝ) ≤ n := by exact_mod_cast h1
  exact ⟨Q,hQ,hp ▸ card_le_card hQ,hsize,hcap,
    hgap.le.trans (Real.rpow_le_rpow_of_exponent_le hn (by linarith)),hr,hc,hl⟩

/-- Exact eventual geometric input: P5 selects good pins for *any* `Q` in the half-retention
range with the unshrunk original-scale palette bound. `G` and its budget may depend on `Q`.
The allowance only needs to pay for the `16*(B+1)+1` physical unit selectors. -/
def GoodPinSupply (η : ℝ) : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ Q : Finset Point, Q.card ≤ n → n ≤ 2*Q.card →
    (distinctDistances Q : ℝ) ≤ (n:ℝ)^((2:ℝ)/3) →
    ∃ (G : Finset Point) (B : ℕ), GoodPins Q G B ∧ 16*(B+1)+1 ≤ degreeLimit n η

/-- Convert the uniform `T=16` output of radial counting into the exact input of the
physical row constructor. This conversion selects no further points or pins. -/
theorem GoodPinSupply.of_counting {η : ℝ} {b : ℕ → ℕ}
    (h : ∀ᶠ n : ℕ in atTop, ∀ Q : Finset Point, Q.card ≤ n → n ≤ 2*Q.card →
      (distinctDistances Q : ℝ) ≤ (n:ℝ)^((2:ℝ)/3) →
      ∃ G ⊆ Q, Q.card ≤ 2*G.card ∧ (∀ p ∈ Q, 100*(excluded Q p).card ≤ Q.card) ∧
        (∀ p ∈ G, CurveBudget (patch Q p) (b n)) ∧ 16*(b n+1)+16 ≤ degreeLimit n η) :
    GoodPinSupply η := by
  filter_upwards [h] with n hn Q hq hq' hs
  obtain ⟨G,hG,hd,hp,hc,hB⟩ := hn Q hq hq' hs
  exact ⟨G,b n,GoodPins.of_counting hG hd hp hc,by omega⟩

/-- Fixed-cloud constructor. In applications the same `Q` may already carry a high-motion
cover: the row construction never changes this `Q` or its palette. -/
theorem Prepared.rows {n B D : ℕ} {δ : ℝ} {P Q G : Finset Point} (h : Prepared n δ P Q)
    (pins : GoodPins Q G B) (hD : 16*(B+1)+1 ≤ D) (ci : PatchSelectors) :
    Rows Q (segments Q G) D ∧ n^2 ≤ 16*(segments Q G).card := by
  have H := rows_of_goodPins pins h.linear hD ci
  exact ⟨H,H.original_mass h.half⟩

/-- Final original-scale retention and simultaneous dense rows, at any requested selector
slack for which the good-pin budget is supplied. No extra factor of two in the degree or
loss of points is charged for pairing the two endpoint queries. -/
theorem eventually_rows {δ η : ℝ} (hδ : 0 < δ) (hpins : GoodPinSupply η) (ci : PatchSelectors) :
    ∀ᶠ n : ℕ in atTop, ∀ P : Finset Point, P.card = n →
      (distinctDistances P : ℝ) < (n:ℝ)^((2:ℝ)/3-δ) →
      ∃ (Q G : Finset Point) (S : Finset (Point × Point)), Prepared n δ P Q ∧
        G ⊆ Q ∧ S = segments Q G ∧ Rows Q S (degreeLimit n η) ∧ n^2 ≤ 16*S.card := by
  filter_upwards [eventually_prepared hδ,hpins] with n hprep hgood P hp hs
  obtain ⟨Q,hQ⟩ := hprep P hp hs
  obtain ⟨G,B,hG,hD⟩ := hgood Q hQ.upper hQ.half hQ.original_palette
  exact ⟨Q,G,segments Q G,hQ,hG.subset,rfl,hQ.rows hG hD ci⟩

end Erdos1083.EuclideanThreeRows
