import Submission.BulkCuts
import Submission.BulkQuant
import Submission.BulkScale

/-!
# Bulk cycle packing

On `n` vertices separate the weak cuts, sacrificing at most `h n log₂ n` edges. Within
each expanding block, construct thick layers about each possible target vertex and hit
all predecessor sets with one small hub. In each of four rounds per vertex grow a maximal
chain of long disjoint base paths using short hub connectors, then close the chain. The
vertices of excessive spent connector degree are excluded for the round. Few residual
edges can avoid the cycle: off the hub and those excluded vertices there is no further
long path. Each final edge avoids at least half the rounds, yielding the edge bound.

The integer scales leave room to absorb both logarithms and all constants, giving exactly
`n^(19/10)` for sufficiently large `n` rather than a big-O bound.
-/
namespace EG
open Finset
universe u

/-- The cost is at most four pieces per vertex. The lower bound on the order is absolute. -/
theorem bulk_four {V : Type u} [Fintype V] [DecidableEq V] (W : Finset V) (E : ES V)
    (hon : On W E) (hn : 2^(180*400) ≤ W.card) :
    ∃ P ⊆ E, Pack P (4 * W.card) ∧ (((E \ P).card : ℕ) : ℝ) ≤ (W.card : ℝ)^(19/10 : ℝ) := by
  obtain ⟨j,r,hrj,hr,hnr,hl,hpow⟩ := Bulk.bulk_scale W.card hn
  obtain ⟨P,hP,hpack,hrest⟩ := Bulk.cut_reduce (r^180) (4*r^160) 4 (81000*r^161)
    (Bulk.dyadic_block j r hrj hr) W E hon hnr
  have hcut : 4*r^160*W.card.log2 ≤ 720*r^161 :=
    (Nat.mul_le_mul_left _ hl).trans_eq (by ring)
  have bound : (E \ P).card ≤ 100000*r^341 := calc
    _ ≤ W.card*(81000*r^161 + 4*r^160*W.card.log2) := hrest
    _ ≤ r^180*(100000*r^161) := Nat.mul_le_mul hnr (by omega)
    _ = _ := by ring
  exact ⟨P,hP,hpack,(by exact_mod_cast bound : (((E \ P).card : ℕ) : ℝ) ≤ ((100000*r^341 : ℕ) : ℝ)).trans hpow⟩

/-- Bulk sparsification for Erdős 184. -/
theorem bulk : ∃ K N : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V]
    (W : Finset V) (E : ES V), On W E → N ≤ W.card →
    ∃ P ⊆ E, Pack P (K * W.card) ∧ (((E \ P).card : ℕ) : ℝ) ≤ (W.card : ℝ)^(19/10 : ℝ) :=
  ⟨4, 2^(180*400), fun W E => bulk_four W E⟩

end EG
