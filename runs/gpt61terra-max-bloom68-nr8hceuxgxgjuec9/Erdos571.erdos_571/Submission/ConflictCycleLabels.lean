import Submission.ConflictMarkedConfigurations
import Submission.ThetaFamilyEdge

/-!
# Cutting an even cycle at a marked edge

For a cycle of length `2k`, the marked edge `0--1`, the forward `k`-walk
from `1` to `k+1`, and the backward `(k-1)`-walk from `0` to `k+1` cover
all cycle vertices.  The label maps here work even for non-injective graph
homomorphisms.
-/

open Finset SimpleGraph
open scoped Classical

namespace E571ConflictWalkAverage

/-- Labels `1,2,...,k+1` on the forward side of the marked edge. -/
def longCycleLabel (k : ℕ) (hk : 2 ≤ k) (u : Fin (k+1)) : Fin (2*k) :=
  ⟨u.val+1, by have := u.isLt; omega⟩

/-- Labels `0,2k-1,2k-2,...,k+1` on the backward side. -/
def shortCycleLabel (k : ℕ) (hk : 2 ≤ k) (u : Fin ((k-1)+1)) : Fin (2*k) :=
  -(⟨u.val, by have := u.isLt; omega⟩ : Fin (2*k))

/-- Negation reverses a cycle and preserves adjacency. -/
theorem cycleGraph_neg_adj {n : ℕ} {u v : Fin n} (h : (cycleGraph n).Adj u v) :
    (cycleGraph n).Adj (-u) (-v) := by
  letI : NeZero n := ⟨by have := u.isLt; omega⟩
  rw [cycleGraph_adj'] at h ⊢
  simpa only [neg_sub_neg] using h.symm

/-- Forward labels send consecutive path vertices to cycle neighbors. -/
theorem longCycleLabel_adj (k : ℕ) (hk : 2 ≤ k) {u v : Fin (k+1)}
    (h : (pathGraph (k+1)).Adj u v) :
    (cycleGraph (2*k)).Adj (longCycleLabel k hk u) (longCycleLabel k hk v) := by
  apply pathGraph_le_cycleGraph
  rw [pathGraph_adj] at h ⊢
  simp only [longCycleLabel, Fin.val_mk]
  omega

/-- Backward labels also send consecutive path vertices to cycle neighbors,
including the wraparound edge at `0`. -/
theorem shortCycleLabel_adj (k : ℕ) (hk : 2 ≤ k) {u v : Fin ((k-1)+1)}
    (h : (pathGraph ((k-1)+1)).Adj u v) :
    (cycleGraph (2*k)).Adj (shortCycleLabel k hk u) (shortCycleLabel k hk v) := by
  apply cycleGraph_neg_adj
  apply pathGraph_le_cycleGraph
  rw [pathGraph_adj] at h ⊢
  simp only [Fin.val_mk]
  omega

@[simp] theorem longCycleLabel_first (k : ℕ) (hk : 2 ≤ k) :
    longCycleLabel k hk ⟨0, by omega⟩ = ⟨1, by omega⟩ := rfl

@[simp] theorem longCycleLabel_last (k : ℕ) (hk : 2 ≤ k) :
    longCycleLabel k hk ⟨k, by omega⟩ = ⟨k+1, by omega⟩ := rfl

@[simp] theorem shortCycleLabel_first (k : ℕ) (hk : 2 ≤ k) :
    shortCycleLabel k hk ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
  apply Fin.ext
  simp [shortCycleLabel, Fin.neg_def]

@[simp] theorem shortCycleLabel_last (k : ℕ) (hk : 2 ≤ k) :
    shortCycleLabel k hk ⟨k-1, by omega⟩ = ⟨k+1, by omega⟩ := by
  apply Fin.ext
  simp only [shortCycleLabel, Fin.neg_def, Fin.val_mk]
  rw [Nat.mod_eq_of_lt (by omega : 2*k - (k-1) < 2*k)]
  omega

/-- Every nonzero label through `k+1` belongs to the forward walk. -/
theorem exists_longCycleLabel (k : ℕ) (hk : 2 ≤ k) (v : Fin (2*k))
    (h0 : 0 < v.val) (hv : v.val ≤ k+1) :
    ∃ u : Fin (k+1), longCycleLabel k hk u = v := by
  refine ⟨⟨v.val-1, by omega⟩, ?_⟩
  apply Fin.ext
  simp only [longCycleLabel, Fin.val_mk]
  omega

/-- Every remaining positive label belongs to the backward walk. -/
theorem exists_shortCycleLabel (k : ℕ) (hk : 2 ≤ k) (v : Fin (2*k))
    (hv : k+1 < v.val) :
    ∃ u : Fin ((k-1)+1), shortCycleLabel k hk u = v := by
  refine ⟨⟨2*k-v.val, by have := v.isLt; omega⟩, ?_⟩
  apply Fin.ext
  simp only [shortCycleLabel, Fin.neg_def, Fin.val_mk]
  have hu : 2*k - (2*k-v.val) = v.val := by have := v.isLt; omega
  rw [hu, Nat.mod_eq_of_lt v.isLt]

end E571ConflictWalkAverage
