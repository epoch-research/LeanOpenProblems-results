import Submission.TreeCountGraphFamily
import Submission.TreeCountAsymptotic

/-!
# The standard distinct-subgraph finite-family upper bound

The forbidden family here consists of unions of distinct *unlabelled* graph
copies, not merely differently labelled parametrisations.  A fixed vertex
image supports at most `|V(T)|^|V(T)|` labelled maps, so the labelled-copy
peeling result applies with this harmless constant-factor loss.
-/

open Finset Filter Asymptotics
open scoped Classical

namespace E571TreeCount

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- The finite-family extremal number for genuinely distinct graph-copy
unions, defined as the maximum over `n`-vertex hosts avoiding every member. -/
noncomputable def graphDistinctExtremalNumber (T : SimpleGraph W) (R : Finset W)
    (p n : ℕ) : ℕ :=
  ({G : SimpleGraph (Fin n) | ∀ K ∈ graphDistinctFamily T R p, K.2.Free G} :
    Finset (SimpleGraph (Fin n))).sup (fun G => G.edgeFinset.card)

/-- Graph-copy family freeness implies freeness of a labelled-power family
with an explicit finite multiplicity loss. -/
theorem graphDistinctExtremalNumber_le_labelled (T : SimpleGraph W) (R : Finset W)
    (p n : ℕ) :
    graphDistinctExtremalNumber T R (p+1) n ≤
      overlapExtremalNumber T R (p * (Fintype.card W)^Fintype.card W + 1) n := by
  classical
  unfold graphDistinctExtremalNumber
  apply Finset.sup_le
  intro G hG
  have hfreeG : ∀ K ∈ graphDistinctFamily T R (p+1), K.2.Free G := by simpa using hG
  let c := p * (Fintype.card W)^Fintype.card W
  have hlabel : ¬ E571Rooted.HasRootedPower T G Rᶜ (c+1) :=
    E571Rooted.no_rootedPower_of_card_bound T G Rᶜ c
      (graph_family_free_root_fibre_le T G R p hfreeG)
  have hfreeL : ∀ K ∈ overlapUnionFamily T R (c+1), K.2.Free G :=
    (family_free_iff_no_power T G R (c+1) (by omega)).mpr hlabel
  unfold overlapExtremalNumber
  refine @Finset.le_sup ℕ (SimpleGraph (Fin n)) _ _
    {H : SimpleGraph (Fin n) | ∀ K ∈ overlapUnionFamily T R (c+1), K.2.Free H}
    (fun H => H.edgeFinset.card) G ?_
  simpa using hfreeL

/-- Explicit all-`n` peeling bound for the ordinary graph-copy family. -/
theorem graphDistinctExtremalNumber_le_nthRoot (T : SimpleGraph W) (htree : T.IsTree)
    (hb : T.edgeFinset.card ≠ 0) (R : Finset W) (p n : ℕ) :
    graphDistinctExtremalNumber T R (p+1) n ≤
      (Fintype.card W + (Nat.nthRoot T.edgeFinset.card
        ((p * (Fintype.card W)^Fintype.card W) * n^(R.card-1)) + 1)) * n :=
  (graphDistinctExtremalNumber_le_labelled T R p n).trans
    (overlapExtremalNumber_le_nthRoot T htree hb R
      (p * (Fintype.card W)^Fintype.card W) n)

/-- Real-power form, with an explicit constant and no balance assumption. -/
theorem graphDistinctExtremalNumber_le_rpow (T : SimpleGraph W) (htree : T.IsTree)
    (hb : T.edgeFinset.card ≠ 0) (R : Finset W) (p n : ℕ) (hn : 0 < n) :
    (graphDistinctExtremalNumber T R (p+1) n : ℝ) ≤
      ((Fintype.card W+2)*(p * (Fintype.card W)^Fintype.card W + 1) : ℕ) *
        (n : ℝ) ^ (((T.edgeFinset.card + (R.card-1) : ℕ) : ℝ) / T.edgeFinset.card) := by
  have hc : (graphDistinctExtremalNumber T R (p+1) n : ℝ) ≤
      (overlapExtremalNumber T R (p * (Fintype.card W)^Fintype.card W + 1) n : ℝ) := by
    exact_mod_cast graphDistinctExtremalNumber_le_labelled T R p n
  exact hc.trans (overlapExtremalNumber_le_rpow T htree hb R
    (p * (Fintype.card W)^Fintype.card W) n hn)

/-- The ordinary distinct-copy Bukh–Conlon finite-family upper bound:
`ex(n, family) = O(n^(1+(r-1)/b))`. -/
theorem graphDistinctExtremalNumber_isBigO (T : SimpleGraph W) (htree : T.IsTree)
    (hb : T.edgeFinset.card ≠ 0) (R : Finset W) (p : ℕ) :
    (fun n : ℕ => (graphDistinctExtremalNumber T R (p+1) n : ℝ)) =O[atTop]
      (fun n : ℕ => (n : ℝ) ^
        (((T.edgeFinset.card + (R.card-1) : ℕ) : ℝ) / T.edgeFinset.card)) := by
  have hcomp :
      (fun n : ℕ => (graphDistinctExtremalNumber T R (p+1) n : ℝ)) =O[atTop]
      (fun n : ℕ =>
        (overlapExtremalNumber T R (p * (Fintype.card W)^Fintype.card W + 1) n : ℝ)) := by
    apply Asymptotics.isBigO_of_le
    intro n
    have hn := graphDistinctExtremalNumber_le_labelled T R p n
    have hnr : (graphDistinctExtremalNumber T R (p+1) n : ℝ) ≤
        (overlapExtremalNumber T R (p * (Fintype.card W)^Fintype.card W + 1) n : ℝ) := by
      exact_mod_cast hn
    have ha : (0 : ℝ) ≤ (graphDistinctExtremalNumber T R (p+1) n : ℝ) := Nat.cast_nonneg _
    have hb' : (0 : ℝ) ≤
        (overlapExtremalNumber T R (p * (Fintype.card W)^Fintype.card W + 1) n : ℝ) :=
      Nat.cast_nonneg _
    simpa only [Real.norm_eq_abs, abs_of_nonneg ha, abs_of_nonneg hb'] using hnr
  exact hcomp.trans (overlapExtremalNumber_isBigO T htree hb R
    (p * (Fintype.card W)^Fintype.card W))

end E571TreeCount

#print axioms E571TreeCount.graphDistinctExtremalNumber_le_labelled
#print axioms E571TreeCount.graphDistinctExtremalNumber_le_nthRoot
#print axioms E571TreeCount.graphDistinctExtremalNumber_isBigO
#print axioms E571TreeCount.graph_power_iff_contains_family
#print axioms E571TreeCount.graphSignature_eq_iff_toSubgraph_eq
