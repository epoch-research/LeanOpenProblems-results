import Submission.FarWeightCap
import Submission.FringeChart
import Submission.FundedChart
import Submission.PhysFixed

/-! # The physical far-edge cap on a funded chart

The local-caps proof is the physical part of `HeavyKeys.localCaps_of_tiles` from `Submission.NearHeavy`,
kept in a distinct namespace so that a far-only caller needs no near-row imports.
-/

namespace Erdos66.Roll.FarWeightCap
open Finset

/-- A good tile at each slot supplies the whole-label multiplicity bound. -/
theorem localCaps_of_tiles {c : Chart} (tiles : ℕ → Tile) {err : ℕ → ℝ}
    (hg : ∀ j, (tiles j).Good (err j)) (hslot : ∀ j, c.slot j = (tiles j).toSlot) :
    HeavyKeys.LocalCaps c (fun j L => (tiles j).raw (L / (tiles j).s / (tiles j).s)) := by
  intro j L R z
  rw [hslot j]
  let t := tiles j
  exact PhysFixed.wholeLabel_int_caps t.ppos t.hs z t.tag t.raw t.refineSet t.rawSet
    (fun x l hx => by simp [Tile.refineSet, hx])
    (fun x l hx => mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, by simp [hx]⟩,
      by simp [Tile.rawAt, hx]⟩)
    (hg j).rawRoots (hg j).lightRoots L R

end Erdos66.Roll.FarWeightCap

namespace Erdos66.Roll.Funding.Chosen
open Finset

variable {D guard : ℕ → ℕ} {err : ℕ → ℝ} {extra : (ℕ → ℕ) → ℕ → ℝ} {floor : ℕ}
variable (a : Chosen D guard err extra floor)

/-- This is a fact about the selected chart, not an additional schedule hypothesis. -/
theorem farLocalCaps6 (C : ℕ) : HeavyKeys.LocalCaps (a.chart C)
    (fun j L => (a.tile j).raw (L / (a.tile j).s / (a.tile j).s)) :=
  FarWeightCap.localCaps_of_tiles a.tile (err := fun j => err (a.level j))
    (fun j => (a.supplied j).good) (fun _ => rfl)

/-- The literal `hw` field for the eligible small-first graph. -/
theorem farWeightCap6 (C : ℕ) (hd : ∀ r, (r+1)*r ≤ D r) {k n : ℕ} (hk : 1 ≤ k)
    (hn : n ∈ (a.chart C).window k) :
    ∀ e ∈ ((a.chart C).smallSites_supported k n).graph.E,
      (((a.chart C).smallSites_supported k n).graph.w e : ℝ) ≤ (2 : ℝ) ^ D (a.level k) := by
  have hf (i : ℕ) (hi : i ≤ k) := (a.card_active_le C i).trans
    ((Nat.mul_le_mul (Nat.succ_le_succ (a.level_mono hi)) (a.level_mono hi)).trans (hd (a.level k)))
  exact FarWeightCap.eligible_cap (a.farLocalCaps6 C) hk (mem_Ico.mp hn).1 (mem_Ico.mp hn).2
    (hf _ (Nat.sub_le ..)) (hf _ le_rfl)

end Erdos66.Roll.Funding.Chosen
