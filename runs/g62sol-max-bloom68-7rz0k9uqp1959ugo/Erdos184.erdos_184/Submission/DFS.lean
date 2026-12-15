import Submission.DFSCore
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Set.Card

/-!
# DFS edge partition for graphs without long cycles

Repeatedly remove a DFS bunch and assign to it all the current edges touching
it. Its assigned graph is supported on the bunch and its outside neighbors.
Every bunch that is charged for outside neighbors uses at least `t` fresh
vertices, so the total extra support is at most `L * (N / t)`.
-/

namespace Erdos184.DFS

open SimpleGraph
open scoped BigOperators

universe u

variable {V : Type u}

/-- The edges of the supremum of a finite family are exactly its union of edges. -/
theorem mem_edgeSet_finset_sup {D : Finset (SimpleGraph V)} {e : Sym2 V} :
    e ∈ (D.sup id).edgeSet ↔ ∃ H ∈ D, e ∈ H.edgeSet := by
  simp [Finset.sup_eq_iSup, SimpleGraph.edgeSet_iSup]

private theorem support_ncard_piece_le [DecidableEq V] (G : SimpleGraph V) (s b : Finset V) :
    (restrict G s \ restrict G (s \ b)).support.ncard ≤ b.card + (boundary G s b).card := by
  have hsub : (restrict G s \ restrict G (s \ b)).support ⊆
      ((b ∪ boundary G s b : Finset V) : Set V) := by
    intro v hv
    rw [SimpleGraph.mem_support] at hv
    obtain ⟨w, hw⟩ := hv
    obtain ⟨⟨hvw, hvs, hws⟩, hrest⟩ := (SimpleGraph.sdiff_adj _ _ _ _).mp hw
    change v ∈ b ∪ boundary G s b
    by_cases hvb : v ∈ b
    · exact Finset.mem_union_left _ hvb
    · have hwb : w ∈ b := by
        by_contra hn
        exact hrest ⟨hvw, Finset.mem_sdiff.mpr ⟨hvs, hvb⟩, Finset.mem_sdiff.mpr ⟨hws, hn⟩⟩
      exact Finset.mem_union_right _ (mem_boundary.mpr ⟨hvs, hvb, w, hwb, hvw.symm⟩)
  refine (Set.ncard_le_ncard hsub (Finset.finite_toSet _)).trans ?_
  rw [Set.ncard_coe_finset]
  exact Finset.card_union_le _ _

private theorem exists_partition_aux (G : SimpleGraph V) {L t : ℕ} (hL : 3 ≤ L) (ht : 0 < t)
    (hcycles : ∀ (v : V) (p : G.Walk v v), p.IsCycle → p.length < L) (s : Finset V) :
    ∃ (D : Finset (SimpleGraph V)) (k : ℕ),
      D.sup id = restrict G s ∧
      (D : Set (SimpleGraph V)).PairwiseDisjoint SimpleGraph.edgeSet ∧
      (∀ H ∈ D, H ≠ ⊥ ∧ H.support.ncard ≤ 2 * t + L) ∧
      k * t ≤ s.card ∧ (∑ H ∈ D, H.support.ncard) ≤ s.card + L * k := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hs : s.Nonempty
    · obtain ⟨b, hbs, hb, hbt, ε, hε, hεt, hεb⟩ := exists_bunch hL ht hcycles hs
      obtain ⟨D, k, hD, hd, hp, hkt, hsum⟩ := ih (s \ b) (Finset.sdiff_ssubset hbs hb)
      let R := restrict G (s \ b)
      let H := restrict G s \ R
      have hHR : Disjoint H R := disjoint_sdiff_self_left
      have hsup : H ⊔ R = restrict G s := sdiff_sup_cancel (restrict_mono Finset.sdiff_subset)
      have hHsize : H.support.ncard ≤ b.card + L * ε :=
        (support_ncard_piece_le G s b).trans (Nat.add_le_add_left hεb _)
      by_cases hzero : H = ⊥
      · have hD' : D.sup id = restrict G s := by
          calc
            D.sup id = R := hD
            _ = restrict G s := by simpa only [hzero, bot_sup_eq] using hsup
        have hcard := Finset.card_le_card (Finset.sdiff_subset (s := s) (t := b))
        exact ⟨D, k, hD', hd, hp, hkt.trans hcard, hsum.trans (Nat.add_le_add_right hcard _)⟩
      · have hdH (K : SimpleGraph V) (hK : K ∈ D) : Disjoint H K :=
          hHR.mono_right (show K ≤ restrict G (s \ b) by
            rw [← hD]
            exact Finset.le_sup (f := id) hK)
        have hnot : H ∉ D := fun h ↦ hzero (disjoint_self.mp (hdH H h))
        have hcard := Finset.card_sdiff_add_card_eq_card hbs
        have hk : (k + ε) * t ≤ s.card := by
          rw [Nat.add_mul, ← hcard]
          exact Nat.add_le_add hkt hεt
        refine ⟨insert H D, k + ε, ?_, ?_, ?_, hk, ?_⟩
        · rw [Finset.sup_insert, hD]
          exact hsup
        · rw [Finset.coe_insert]
          exact hd.insert fun K hK _ ↦ SimpleGraph.disjoint_edgeSet.mpr (hdH K hK)
        · intro K hK
          rcases Finset.mem_insert.mp hK with rfl | hK
          · refine ⟨hzero, ?_⟩
            have hεL := Nat.mul_le_mul_left L hε
            simp only [Nat.mul_one] at hεL
            omega
          · exact hp K hK
        · rw [Finset.sum_insert hnot, Nat.mul_add]
          omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
      refine ⟨∅, 0, ?_, ?_, by simp, by simp, by simp⟩
      · simp only [Finset.sup_empty]
        ext x y
        simp
      · simp only [Finset.coe_empty, Set.pairwiseDisjoint_empty]

/-- The DFS edge partition on a finite set `s` of current vertices. The parts
    are nonempty as graphs, are pairwise edge-disjoint, and cover `restrict G s`.
    The bound on the sum uses natural-number (floor) division. -/
theorem exists_edge_partition_on (G : SimpleGraph V) (s : Finset V) {L t : ℕ}
    (hL : 3 ≤ L) (ht : 0 < t)
    (hcycles : ∀ (v : V) (p : G.Walk v v), p.IsCycle → p.length < L) :
    ∃ D : Finset (SimpleGraph V),
      D.sup id = restrict G s ∧
      (D : Set (SimpleGraph V)).PairwiseDisjoint SimpleGraph.edgeSet ∧
      (∀ H ∈ D, H ≠ ⊥ ∧ H.support.ncard ≤ 2 * t + L) ∧
      (∑ H ∈ D, H.support.ncard) ≤ s.card + L * (s.card / t) := by
  obtain ⟨D, k, hD, hd, hp, hkt, hsum⟩ := exists_partition_aux G hL ht hcycles s
  have hk := (Nat.le_div_iff_mul_le ht).mpr hkt
  exact ⟨D, hD, hd, hp, hsum.trans (Nat.add_le_add_left (Nat.mul_le_mul_left L hk) _)⟩

/-- If `G` has no simple cycle of length at least `L`, then for `3 ≤ L ≤ t`
    its edges partition into nonempty graphs on the same ambient vertex type.
    Each part has at most `2 * t + L` vertices incident to edges, and the sum
    of these support sizes is at most `N + L * (N / t)`, where `N` is the
    number of vertices and the division is floored. -/
theorem exists_edge_partition [Fintype V] (G : SimpleGraph V) {L t : ℕ}
    (hL : 3 ≤ L) (hLt : L ≤ t)
    (hcycles : ∀ (v : V) (p : G.Walk v v), p.IsCycle → p.length < L) :
    ∃ D : Finset (SimpleGraph V),
      D.sup id = G ∧
      (D : Set (SimpleGraph V)).PairwiseDisjoint SimpleGraph.edgeSet ∧
      (∀ H ∈ D, H ≠ ⊥ ∧ H.support.ncard ≤ 2 * t + L) ∧
      (∑ H ∈ D, H.support.ncard) ≤ Fintype.card V + L * (Fintype.card V / t) := by
  classical
  have hfull : restrict G (Finset.univ : Finset V) = G := by
    ext x y
    simp
  simpa only [hfull, Finset.card_univ] using
    exists_edge_partition_on G Finset.univ hL (by omega : 0 < t) hcycles

end Erdos184.DFS
