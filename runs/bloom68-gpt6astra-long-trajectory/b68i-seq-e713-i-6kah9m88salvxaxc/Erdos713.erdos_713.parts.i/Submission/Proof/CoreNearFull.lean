import Submission.Proof.CoreEndpoint

/-! Collateral recycling on the ACTUAL interleaved whole-square Run.
All bills below are computed from its successive masks, not supplied oracles.
Original node references include the vertex mass L/2 and all four root triples.
The final pack is a restriction, never a refilled product. -/
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
namespace SquareCore
open Finset SimpleGraph Balance713
open scoped Classical
universe u
variable {V : Type u} [Fintype V]
attribute [local instance] Classical.propDecidable
noncomputable section

/-- First-deletion mass at numerical events, using the actual current mask.
A primitive list fold of state functions avoids partial/unsafe recursion auxiliaries. -/
def nodeDebit {G : SimpleGraph V} (w : SquareWeight G)
    (A : Finset (SquareKey V)) (L : List (Event V)) : ℝ :=
  L.foldr (fun e next X => match e with
    | .inl i => nodeMass (w.restrict X) i + next (cut (G := G) X i)
    | .inr r => next (cut (G := G) X r.node)) (fun _ => 0) A

/-- First-deletion mass at geometric events, NOT their original upper charges. -/
def geoDebit {G : SimpleGraph V} (w : SquareWeight G)
    (A : Finset (SquareKey V)) (L : List (Event V)) : ℝ :=
  L.foldr (fun e next X => match e with
    | .inl i => next (cut (G := G) X i)
    | .inr r => nodeMass (w.restrict X) r.node + next (cut (G := G) X r.node)) (fun _ => 0) A

/-- Previously removed incident mass, read just BEFORE each numerical event. -/
def collateralDebit {G : SimpleGraph V} (w : SquareWeight G)
    (A : Finset (SquareKey V)) (L : List (Event V)) : ℝ :=
  L.foldr (fun e next X => match e with
    | .inl i => (nodeMass w i - nodeMass (w.restrict X) i) + next (cut (G := G) X i)
    | .inr r => next (cut (G := G) X r.node)) (fun _ => 0) A

@[simp] theorem nodeDebit_nil {G : SimpleGraph V} (w : SquareWeight G) (A : Finset (SquareKey V)) :
    nodeDebit w A [] = 0 := rfl
@[simp] theorem nodeDebit_node {G : SimpleGraph V} (w : SquareWeight G) (A : Finset (SquareKey V))
    (i : Node V) (L : List (Event V)) :
    nodeDebit w A (.inl i :: L) = nodeMass (w.restrict A) i + nodeDebit w (cut (G := G) A i) L := rfl
@[simp] theorem nodeDebit_geo {G : SimpleGraph V} (w : SquareWeight G) (A : Finset (SquareKey V))
    (r : GeoRecord V) (L : List (Event V)) :
    nodeDebit w A (.inr r :: L) = nodeDebit w (cut (G := G) A r.node) L := rfl
@[simp] theorem geoDebit_nil {G : SimpleGraph V} (w : SquareWeight G) (A : Finset (SquareKey V)) :
    geoDebit w A [] = 0 := rfl
@[simp] theorem geoDebit_node {G : SimpleGraph V} (w : SquareWeight G) (A : Finset (SquareKey V))
    (i : Node V) (L : List (Event V)) :
    geoDebit w A (.inl i :: L) = geoDebit w (cut (G := G) A i) L := rfl
@[simp] theorem geoDebit_geo {G : SimpleGraph V} (w : SquareWeight G) (A : Finset (SquareKey V))
    (r : GeoRecord V) (L : List (Event V)) :
    geoDebit w A (.inr r :: L) = nodeMass (w.restrict A) r.node + geoDebit w (cut (G := G) A r.node) L := rfl
@[simp] theorem collateralDebit_nil {G : SimpleGraph V} (w : SquareWeight G) (A : Finset (SquareKey V)) :
    collateralDebit w A [] = 0 := rfl
@[simp] theorem collateralDebit_node {G : SimpleGraph V} (w : SquareWeight G) (A : Finset (SquareKey V))
    (i : Node V) (L : List (Event V)) :
    collateralDebit w A (.inl i :: L) = (nodeMass w i-nodeMass (w.restrict A) i) + collateralDebit w (cut (G := G) A i) L := rfl
@[simp] theorem collateralDebit_geo {G : SimpleGraph V} (w : SquareWeight G) (A : Finset (SquareKey V))
    (r : GeoRecord V) (L : List (Event V)) :
    collateralDebit w A (.inr r :: L) = collateralDebit w (cut (G := G) A r.node) L := rfl

namespace Run
variable {G B : SimpleGraph V} {w : SquareWeight G} {α : ℝ} {f : ℕ}
    {A C : Finset (SquareKey V)} {L : List (Event V)}

/-- Every acted-on key is permanently empty, including keys emptied geometrically. -/
theorem final_zero (run : Run w B α f A C L) {e : Event V} (he : e ∈ L) :
    nodeMass (w.restrict C) e.node = 0 := by
  induction run with
  | nil => simp at he
  | @node A C L i test tail ih =>
    rcases List.mem_cons.mp he with rfl | he
    · exact node_zero_of_subset w tail.subset (node_zero_after_cut w A i)
    · exact ih he
  | @geo A C L r test tail ih =>
    rcases List.mem_cons.mp he with rfl | he
    · exact node_zero_of_subset w tail.subset (node_zero_after_cut w A r.node)
    · exact ih he

theorem nodeDebit_nonneg (run : Run w B α f A C L) : 0 ≤ nodeDebit w A L := by
  induction run with
  | nil => exact le_rfl
  | node i test tail ih => exact add_nonneg (nodeMass_nonneg _ _) ih
  | geo r test tail ih => exact ih

theorem geoDebit_nonneg (run : Run w B α f A C L) : 0 ≤ geoDebit w A L := by
  induction run with
  | nil => exact le_rfl
  | node i test tail ih => exact ih
  | geo r test tail ih => exact add_nonneg (nodeMass_nonneg _ _) ih

/-- Exact first-deletion partition, regardless of geometric/numerical interleaving. -/
theorem debit_split (run : Run w B α f A C L) (hA : A ⊆ squares G) :
    maskMass w A - maskMass w C = nodeDebit w A L + geoDebit w A L := by
  induction run with
  | nil => simp [nodeDebit_nil,geoDebit_nil]
  | @node A C L i test tail ih =>
    have ht := ih ((cut_subset A i).trans hA)
    have hc := mass_cut w A hA i
    simp only [nodeDebit_node,geoDebit_node]
    linarith
  | @geo A C L r test tail ih =>
    have ht := ih ((cut_subset A r.node).trans hA)
    have hc := mass_cut w A hA r.node
    simp only [nodeDebit_geo,geoDebit_geo]
    linarith

/-- The previous chronological geometry theorems charge an upper bound on
these ACTUAL geometric first deletions, not an independent loss account. -/
theorem geoDebit_le_ledger (run : Run w B α f A C L) :
    geoDebit w A L ≤ geoLedger w L := by
  induction run with
  | nil => simp [geoDebit_nil,geoLedger]
  | node i test tail ih => simpa only [geoDebit_node,geoLedger_node] using ih
  | @geo A C L r test tail ih =>
    simp only [geoDebit_geo,geoLedger_geo]
    have hc := w.q_mono (w.restrict_le A) s(r.anchor,r.partner) r.root
    have he : nodeMass (w.restrict A) r.node = (w.restrict A).q s(r.anchor,r.partner) r.root :=
      nodeMass_triple _ _
    rw [he]
    exact add_le_add hc ih

/-- Each node occurs once, so original demands equal prior collateral plus
its current first-deletion bill, with no repeated node reference. -/
theorem collateral_split (run : Run w B α f A C L) :
    collateralDebit w A L + nodeDebit w A L = ∑ i ∈ nodeKeys L, nodeMass w i := by
  induction run with
  | nil => simp [collateralDebit_nil,nodeDebit_nil,nodeKeys,List.foldr_nil]
  | @node A C L i test tail ih =>
    have hi : i ∉ nodeKeys L := by
      intro hm
      exact tail.zero_start_no_key (node_zero_after_cut w A i) (.inl i) (nodeKeys_mem hm) rfl
    simp only [collateralDebit_node,nodeDebit_node,nodeKeys_node,sum_insert hi]
    linarith
  | geo r test tail ih => simpa only [collateralDebit_geo,nodeDebit_geo,nodeKeys_geo] using ih

/-- Summing the original-reference trigger inequality at the actual times. -/
theorem node_collateral (run : Run w B α f A C L) :
    (1-α)*nodeDebit w A L ≤ α*collateralDebit w A L := by
  induction run with
  | nil => simp [nodeDebit_nil,collateralDebit_nil]
  | @node A C L i test tail ih =>
    simp only [nodeDebit_node,collateralDebit_node]
    nlinarith only [test.2,ih]
  | geo r test tail ih => exact ih

/-- All original references of acted-on numerical nodes belong to the
FINAL lost mass. The physical incidence identity gives exactly 14, not 18. -/
theorem references_le_fourteen_loss (run : Run w B α f A C L) :
    (∑ i ∈ nodeKeys L, nodeMass w i) ≤ 14*(w.mass-(w.restrict C).mass) := by
  calc
    _ = ∑ i ∈ nodeKeys L, (nodeMass w i-nodeMass (w.restrict C) i) := by
      apply sum_congr rfl
      intro i hi
      have hz := run.final_zero (nodeKeys_mem hi)
      change nodeMass (w.restrict C) i = 0 at hz
      rw [hz,sub_zero]
    _ ≤ ∑ i : Node V, (nodeMass w i-nodeMass (w.restrict C) i) := by
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _)
        (fun i _ _ => sub_nonneg.mpr (nodeMass_mono (w.restrict_le C) i))
    _ = _ := by rw [sum_sub_distrib,total_nodeMass,total_nodeMass]; ring

/-- Previously removed mass is charged at most fourteen times over the
entire ACTUAL chronology. Initial missing squares are included. -/
theorem collateral_le_fourteen_loss (run : Run w B α f A C L) :
    collateralDebit w A L ≤ 14*(w.mass-(w.restrict C).mass) := by
  have hs := run.collateral_split
  have hb := run.references_le_fourteen_loss
  linarith [run.nodeDebit_nonneg]

/-- R135 §7 collateral ledger, on actual Run and whole-square masks. -/
theorem node_recycling (run : Run w B α f A C L) (hα : 0 ≤ α) (hα1 : α < 1) :
    nodeDebit w A L ≤ (14*α/(1-α))*(w.mass-(w.restrict C).mass) := by
  have hd : 0 < 1-α := by linarith
  calc
    _ ≤ (α*collateralDebit w A L)/(1-α) :=
      (le_div_iff₀ hd).mpr (by nlinarith only [run.node_collateral])
    _ ≤ (α*(14*(w.mass-(w.restrict C).mass)))/(1-α) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left run.collateral_le_fourteen_loss hα) hd.le
    _ = _ := by ring

/-- Exact total loss E+G+N, with all three terms computed on the same run. -/
theorem total_loss_split (run : Run w B α f A C L) (hA : A ⊆ squares G) :
    w.mass-(w.restrict C).mass =
      (w.mass-maskMass w A) + geoDebit w A L + nodeDebit w A L := by
  have hC : (w.restrict C).mass = maskMass w C := w.restrict_mass C (run.subset.trans hA)
  rw [hC]
  linarith only [run.debit_split hA]

/-- The displayed R135 ledger N ≤ 14α/(1-α)·(E+G+N), now with no
abstract input ledger: E,G,N are the actual first-deletion accounts. -/
theorem node_recycling_debits (run : Run w B α f A C L) (hA : A ⊆ squares G)
    (hα : 0 ≤ α) (hα1 : α < 1) :
    nodeDebit w A L ≤ (14*α/(1-α))*
      ((w.mass-maskMass w A)+geoDebit w A L+nodeDebit w A L) := by
  rw [← run.total_loss_split hA]
  exact run.node_recycling hα hα1

/-- Generic alpha<1/15 version, with the EXACT actual geometric debit. -/
theorem loss_recycling (run : Run w B α f A C L) (hA : A ⊆ squares G)
    (hα : 0 ≤ α) (hα15 : α < 1/15) :
    w.mass-(w.restrict C).mass ≤ ((1-α)/(1-15*α)) *
      (w.mass-maskMass w A+geoDebit w A L) := by
  have hd : 0 < 1-15*α := by linarith
  have hC : (w.restrict C).mass = maskMass w C := w.restrict_mass C (run.subset.trans hA)
  have hs := run.debit_split hA
  have hb := mul_le_mul_of_nonneg_left run.collateral_le_fourteen_loss hα
  have hn := run.node_collateral
  have hE : w.mass-maskMass w A+geoDebit w A L =
      (w.mass-(w.restrict C).mass)-nodeDebit w A L := by rw [hC]; linarith only [hs]
  have hx : (w.mass-(w.restrict C).mass)*(1-15*α) ≤
      (1-α)*(w.mass-maskMass w A+geoDebit w A L) := by
    rw [hE]
    nlinarith only [hb,hn]
  calc
    _ ≤ ((1-α)*(w.mass-maskMass w A+geoDebit w A L))/(1-15*α) :=
      (le_div_iff₀ hd).mpr hx
    _ = _ := by ring

/-- alpha=1/64: N≤2/7(E+G), LOSS≤9/7(E+G); G is the actual
geometric first-deletion mass and E is the actual initial mask loss. -/
theorem near_full_actual (run : Run w B alpha f A C L) (hA : A ⊆ squares G) :
    nodeDebit w A L ≤ (2/7:ℝ)*(w.mass-maskMass w A+geoDebit w A L) ∧
    w.mass-(w.restrict C).mass ≤ (9/7:ℝ)*(w.mass-maskMass w A+geoDebit w A L) := by
  have hC : (w.restrict C).mass = maskMass w C := w.restrict_mass C (run.subset.trans hA)
  have hs := run.debit_split hA
  have hn := run.node_collateral
  have hb := run.collateral_le_fourteen_loss
  norm_num only [alpha] at hn
  constructor <;> rw [hC] at * <;> linarith

/-- The same near-full bound using the ORIGINAL geometric upper ledger,
which is bounded by the already-proved earliest-edge C6/C8 chronology. -/
theorem near_full_billed (run : Run w B alpha f A C L) (hA : A ⊆ squares G) :
    w.mass-(w.restrict C).mass ≤ (9/7:ℝ)*(w.mass-maskMass w A+geoLedger w L) := by
  have h := (run.near_full_actual hA).2
  linarith [run.geoDebit_le_ledger]

end Run
end
end SquareCore
