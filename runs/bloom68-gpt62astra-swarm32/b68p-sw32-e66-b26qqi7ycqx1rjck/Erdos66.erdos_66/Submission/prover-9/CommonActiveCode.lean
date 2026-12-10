import Submission.TileSignature
import Submission.FiberWays
import Submission.NearBudget

/-! # Tile signatures for the common-active slots of physical key pairs

On an active coordinate, `fiberAllows` tests just the key's label. Thus the
physical DP slot is the *same slot* as the tile's whole-tag slot, even for a
family containing unrealized keys or labels with empty fibres.
-/

namespace Erdos66.Roll.Chart

variable {κ : Type*} (c : Chart)

/-- Identify the two slots without transporting individual `Fin` digits. -/
theorem dpSlot_eq_sameActiveSlot (left right : κ → Key) (j : ℕ) (t : Tile)
    (htile : c.slot j = t.toSlot)
    (hactive : ∀ v, j ∈ c.active (left v).i ∧ j ∈ c.active (right v).i) :
    c.dpSlot left right j =
      t.sameActiveSlot (fun v => (left v).labels j) (fun v => (right v).labels j) := by
  have hlab : (c.slot j).lab = t.wholeTag := congrArg Slot.lab htile
  have mem (a : Key) (ha : j ∈ c.active a.i) (d : Fin (c.slot j).r) :
      d ∈ c.fiberDigits a j ↔ t.wholeTag d.val = some (a.labels j) := by
    obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp ha
    simp only [fiberDigits, Finset.mem_filter, Finset.mem_univ, true_and, fiberAllows,
      if_neg hlo.not_gt, if_pos hhi, hlab]
  exact t.eq_sameActiveSlot_of_mem _ _ (c.dpSlot left right j) (congrArg Slot.r htile)
    (fun v d => mem _ (hactive v).1 d) (fun v d => mem _ (hactive v).2 d)

/-- One target code serves the entire family of key pairs, with exactly the
cardinality of the guarded tile signature. Only the tile at `j` must be good. -/
theorem exists_activeCode (t : ℕ → Tile) (left right : κ → Key) (j : ℕ)
    (htile : c.slot j = (t j).toSlot)
    (hactive : ∀ v, j ∈ c.active (left v).i ∧ j ∈ c.active (right v).i)
    {err : ℝ} (hg : (t j).Good err) :
    ∃ D : DigitDP.Code (c.dpSlot left right j),
      D.size = (t j).s ^ 2 * (4 * (t j).H ^ 2 + 1) ^ (8 * (t j).K ^ 2) := by
  rw [c.dpSlot_eq_sameActiveSlot left right j (t j) htile hactive]
  exact ⟨(t j).sameActiveCode hg _ _, (t j).sameActiveCode_size hg _ _⟩

section Near

variable (k : ℕ) (t : ℕ → Tile) (htile : ∀ j, c.slot j = (t j).toSlot)
    (left right : κ → Key)
    (hnear : ∀ v, ((left v).i = k ∨ (left v).i = k - 1) ∧
                  ((right v).i = k ∨ (right v).i = k - 1))
    {j : ℕ} {err : ℝ} (hg : (t j).Good err) (hj : j ∈ c.shared k)

include htile hnear hg hj

/-- All four combinations of adjacent key stages use the same code at a shared slot. -/
theorem exists_near_local_code :
    ∃ D : DigitDP.Code (c.dpSlot left right j),
      D.size = (t j).s ^ 2 * (4 * (t j).H ^ 2 + 1) ^ (8 * (t j).K ^ 2) := by
  have ⟨hk, hprev⟩ := Finset.mem_inter.mp hj
  have active_of_near {i : ℕ} (hi : i = k ∨ i = k - 1) : j ∈ c.active i := by
    rcases hi with h | h
    · simpa only [h] using hk
    · simpa only [h] using hprev
  exact c.exists_activeCode t left right j (htile j)
    (fun v => ⟨active_of_near (hnear v).1, active_of_near (hnear v).2⟩) hg

/-- Convert a tile supply's descriptor budget `η * w` to a rate per log radix.
The natural number in `hcost` is the descriptor cost, written out so that this
adapter needs no scalar-budget or supply import. -/
theorem exists_near_local_code_log {η w : ℝ} (hη : 0 ≤ η) (hw : w ≤ Real.log (t j).p)
    (hcost : Real.log ((t j).s ^ 2 * (4 * (t j).H ^ 2 + 1) ^ (8 * (t j).K ^ 2) : ℕ) ≤ η * w) :
    ∃ D : DigitDP.Code (c.dpSlot left right j), Real.log D.size ≤ η * Real.log (c.slot j).r := by
  obtain ⟨D, hD⟩ := c.exists_near_local_code k t htile left right hnear hg hj
  have hp : (t j).p ≤ (c.slot j).r := by
    rw [htile j]
    exact (Nat.le_mul_of_pos_right _ (t j).spos).trans (Nat.le_self_pow (by decide : 2 ≠ 0) _)
  refine ⟨D, ?_⟩
  rw [hD]
  exact hcost.trans (mul_le_mul_of_nonneg_left
    (hw.trans (Real.log_le_log (Nat.cast_pos.mpr (t j).ppos) (Nat.cast_le.mpr hp))) hη)

end Near
end Erdos66.Roll.Chart
