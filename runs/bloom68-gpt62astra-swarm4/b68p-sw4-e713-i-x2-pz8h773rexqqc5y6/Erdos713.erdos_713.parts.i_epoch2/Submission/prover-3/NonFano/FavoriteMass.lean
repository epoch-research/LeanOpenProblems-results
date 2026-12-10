import Submission.NonFano.FavoriteSlice
import Submission.NonFano.Favorite

/-! # From the star test to unweighted typical roots

This is the interface between the degree-biased sampler and the four-leaf
count in `Favorite`. In particular `failureMass` is *not* an additional
hypothesis: it is computed from the star law.
-/

namespace NonFano.StarTest
open Finset Filter Favorite

section Host
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem testedTriples_listFailure (w : V) : testedTriples G (ListFailure G) w = badTriples G w := by
  classical
  ext p; exact ⟨fun h => mem_filter.mpr (mem_filter.mp h), fun h => mem_filter.mpr (mem_filter.mp h)⟩

theorem probStar_listFailure_eq :
    probStar G (fun s : Star 4 V => ListFailure G s.red (s.blue 0) (s.blue 1)) = failureMass G / Z G := by
  rw [probStar_three_eq G (ListFailure G)]; simp only [testedTriples_listFailure, failureMass, rootMass]

/-- Finite extraction from a star-test probability and a variance bound.
The complement count is absolute, not root-weighted. -/
theorem favorites_of_star_error (d u : ℝ) (hd : 0 < d) (hu : 0 < u) (hu' : u ≤ 1/4)
    (hZ : 0 < Z G) (hvar : degreeVariance G d ≤ u^3 * (Fintype.card V : ℝ) * d^2)
    (htest : probStar G (fun s : Star 4 V => ListFailure G s.red (s.blue 0) (s.blue 1)) * Z G ≤
      u^2 * (Fintype.card V : ℝ) * d^2) :
    ∃ (X : Finset V) (S : V → Finset V), GoodCenters G d u X S ∧
      ((univ \ X).card : ℝ) ≤ 3*u*(Fintype.card V : ℝ) := by
  rw [probStar_listFailure_eq, div_mul_cancel₀ _ hZ.ne'] at htest
  exact extract_small G d u hd hu hu' hvar htest

end Host

variable {I : Type*} {V : I → Type*} [(t : I) → Fintype (V t)] [(t : I) → DecidableEq (V t)]
variable (l : Filter I) (G : (t : I) → SimpleGraph (V t)) [(t : I) → DecidableRel (G t).Adj]

/-- Unnormalized failing triple mass is little-o of `n²` on the given hosts.
No lower bound on *individual* degrees is used to pass from the star law. -/
theorem tendsto_failureMass_ratio
    (hn : Tendsto (fun t => Fintype.card (V t)) l atTop)
    (hD : ∀ᶠ t in l, ((G t).maxDegree : ℝ) ≤ 6 * Real.sqrt (Fintype.card (V t)))
    (hZ : Tendsto (fun t => Z (G t)/(Fintype.card (V t) : ℝ)^2) l (nhds 9))
    (hdev : Tendsto (fun t => dev (G t) 9/(Fintype.card (V t) : ℝ)^2) l (nhds 0))
    (hw : ∀ᶠ t in l, NoGroupWire 23 4 1000 (G t)) (hr : ∀ᶠ t in l, NoReadySample (G t)) :
    Tendsto (fun t => failureMass (G t)/(Fintype.card (V t) : ℝ)^2) l (nhds 0) := by
  have hlow := eventually_sq_le_Z l G hn hZ
  have hf := tendsto_probStar_listFailure l G hn hD hlow hdev hw hr
  have hprod := hf.mul hZ
  rw [zero_mul] at hprod
  apply hprod.congr'
  filter_upwards [hn.eventually_gt_atTop 0,hlow] with t ht hz
  have hz' := (sq_pos_of_pos (Nat.cast_pos.mpr ht)).trans_le hz
  rw [probStar_listFailure_eq, ← mul_div_assoc, div_mul_cancel₀ _ hz'.ne']

end NonFano.StarTest
