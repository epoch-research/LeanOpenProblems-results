import Submission.PolarCore
import Submission.PolarTurn
import Submission.TwinPartitionHamCore

/-! # Plane partition: TwinPolarWalls -/
noncomputable section
namespace Erdos104.Polar
open MvPolynomial Filter
open scoped BigOperators
attribute [local instance low] Classical.propDecidable
private abbrev Pt := Fin 2 → ℝ
private abbrev Poly := MvPolynomial (Fin 2) ℝ
def RawCut.reframe {S : Finset Pt} {K r : ℕ} (d : RawCut S K r) (t : ℝ) :
    RawCut (frameFinset t S) K r where
  len := d.len
  P i := turn t (d.P i)
  ne i h := d.ne i ((turn t).injective (h.trans (map_zero _).symm))
  weight := by simpa only [totalDegree_turn] using d.weight
  width w hw := by
    refine (Finset.card_le_card_of_injOn (rot t) ?_ (rot t).injective.injOn).trans (d.width w hw)
    intro x hx
    obtain ⟨hx,hx'⟩ := Finset.mem_filter.mp hx
    refine Finset.mem_filter.mpr ⟨mem_frameFinset.mp hx,?_⟩
    funext i
    exact (congrArg SignType.sign (eval_turn t x (d.P i))).symm.trans (congrFun hx' i)
structure Wall (S : Finset Pt) (K r : ℕ) extends RawCut S K r where
  F : Poly
  degree : F.totalDegree ≤ 32*r
  on_iff : ∀ x, eval x F = 0 ↔ ∃ i, eval x (P i) = 0
  finite : {x : Pt | eval x F = 0 ∧ eval x (pderiv 1 F) = 0}.Finite
theorem RawCut.eventually_wall {S K r} (d : RawCut S K r) :
    ∀ᶠ t : ℝ in cofinite, Nonempty (Wall (frameFinset t S) K r) := by
  let f := ∏ i, d.P i
  have hf : f ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => d.ne i)
  obtain ⟨q,_,hd,hz,_,hcop⟩ := exists_reduced f hf
  filter_upwards [hcop] with t ht
  have hpre := (finite_meet q (direction t q) ht).preimage (rot t).injective.injOn
  refine ⟨{ d.reframe t with F := turn t q, degree := ?_, on_iff := ?_, finite := ?_ }⟩
  · rw [totalDegree_turn]; apply hd.trans
    exact (totalDegree_finsetProd ..).trans ((Finset.sum_le_sum fun _ _ => Nat.le_add_left ..).trans d.weight)
  · intro x
    change eval x (turn t q) = 0 ↔ ∃ i, eval x (turn t (d.P i)) = 0
    simp only [eval_turn,hz,f,map_prod,Finset.prod_eq_zero_iff,Finset.mem_univ,true_and]
  · apply hpre.subset
    intro x hx
    exact ⟨(eval_turn_eq_zero_iff ..).mp hx.1,(eval_pderiv_one_turn_eq_zero_iff ..).mp hx.2⟩
end Erdos104.Polar
