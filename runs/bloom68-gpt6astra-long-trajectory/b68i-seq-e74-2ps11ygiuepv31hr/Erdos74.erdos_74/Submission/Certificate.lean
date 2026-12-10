import Submission.Basic

/-!
# Finite certificates for edge-bipartization

A depth-`k` search tree branches on the distinct edges of a short odd closed
walk. Its vertex set has size at most `certSize L k`, and no set of fewer than
`k` edges bipartizes the graph induced on those vertices. The ambient vertex
type need not be finite.
-/

namespace E74

open SimpleGraph

universe u
variable {V : Type u}

/-- Any edge-deletion bipartition must delete an edge of each odd closed walk
whose support lies in the restricted vertex set. -/
private theorem certificate_odd_loop_meets_cut {G : SimpleGraph V} {v : V}
    (w : G.Walk v v) (hodd : Odd w.length) (A : Set V)
    (hA : ∀ x ∈ w.support, x ∈ A) (F : Finset (Sym2 V))
    (hB : BipOff (on G A) F) : ∃ e ∈ w.edges, e ∈ F := by
  classical
  by_contra hnone
  have hkeep : ∀ e, e ∈ w.edges →
      e ∈ ((on G A).deleteEdges (F : Set (Sym2 V))).edgeSet := by
    intro e he
    induction e using Sym2.inductionOn with
    | hf x y =>
      exact SimpleGraph.deleteEdges_adj.mpr
        ⟨⟨w.adj_of_mem_edges he,
            hA x (w.fst_mem_support_of_mem_edges he),
            hA y (w.snd_mem_support_of_mem_edges he)⟩,
          fun hF => hnone ⟨s(x, y), he, hF⟩⟩
  let q := w.transfer ((on G A).deleteEdges (F : Set (Sym2 V))) hkeep
  obtain ⟨c, hc⟩ := hB
  let coloring : ((on G A).deleteEdges (F : Set (Sym2 V))).Coloring Bool :=
    Coloring.mk c (fun {_ _} hxy => hc hxy)
  have heven : Even q.length := (coloring.even_length_iff_congr q).mpr Iff.rfl
  have heven' : Even w.length := by
    simpa only [q, Walk.length_transfer] using heven
  exact (Nat.not_even_iff_odd.mpr hodd) heven'

/-- The strict-cardinality form makes depth zero vacuous, so all successor
steps use exactly the same branching construction. -/
private theorem certificate_aux (G : SimpleGraph V) (L k : ℕ)
    (h : ∀ D : Finset (Sym2 V), D.card < k →
      ∃ v, ∃ w : (G.deleteEdges (D : Set (Sym2 V))).Walk v v,
        Odd w.length ∧ w.length ≤ L) :
    ∃ s : Finset V, s.card ≤ certSize L k ∧
      ∀ F : Finset (Sym2 V), F.card < k → ¬ BipOff (on G (s : Set V)) F := by
  classical
  induction k generalizing G with
  | zero =>
    refine ⟨∅, by simp [certSize], ?_⟩
    intro F hF
    omega
  | succ k ih =>
    obtain ⟨v, w, hodd, hlength⟩ :
        ∃ v, ∃ w : G.Walk v v, Odd w.length ∧ w.length ≤ L := by
      have hroot := h ∅ (by simp)
      rw [Finset.coe_empty, SimpleGraph.deleteEdges_empty] at hroot
      exact hroot
    have hbranch (e : Sym2 V) :
        ∃ s : Finset V, s.card ≤ certSize L k ∧
          ∀ F : Finset (Sym2 V), F.card < k →
            ¬ BipOff (on (G.deleteEdges {e}) (s : Set V)) F := by
      apply ih (G.deleteEdges {e})
      intro D hD
      have hcard : (insert e D).card < k + 1 := by
        have := Finset.card_insert_le e D
        omega
      rw [SimpleGraph.deleteEdges_deleteEdges, Set.singleton_union, ← Finset.coe_insert]
      exact h (insert e D) hcard
    choose branch hsize hcut using hbranch
    let E : Finset (Sym2 V) := w.edges.toFinset
    let S : Finset V := w.support.toFinset ∪ E.biUnion branch
    have hsupport : w.support.toFinset.card ≤ L + 1 := by
      calc
        w.support.toFinset.card ≤ w.support.length := w.support.toFinset_card_le
        _ = w.length + 1 := w.length_support
        _ ≤ L + 1 := Nat.add_le_add_right hlength 1
    have hedges : E.card ≤ L := by
      calc
        E.card ≤ w.edges.length := w.edges.toFinset_card_le
        _ = w.length := w.length_edges
        _ ≤ L := hlength
    refine ⟨S, ?_, ?_⟩
    · calc
        S.card ≤ w.support.toFinset.card + (E.biUnion branch).card :=
          Finset.card_union_le _ _
        _ ≤ L + 1 + E.card * certSize L k :=
          Nat.add_le_add hsupport
            (Finset.card_biUnion_le_card_mul E branch _ (fun e _ => hsize e))
        _ ≤ L + 1 + L * certSize L k :=
          Nat.add_le_add_left (Nat.mul_le_mul_right _ hedges) _
        _ = certSize L (k + 1) := rfl
    · intro F hF hB
      obtain ⟨e, he, heF⟩ := certificate_odd_loop_meets_cut w hodd (S : Set V)
        (fun x hx => Finset.mem_union_left _ (List.mem_toFinset.mpr hx)) F hB
      have hsub : (branch e : Set V) ⊆ (S : Set V) := by
        intro x hx
        exact Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨e, List.mem_toFinset.mpr he, hx⟩)
      have hpos : 0 < F.card := Finset.card_pos.mpr ⟨e, heF⟩
      have herase : (F.erase e).card < k := by
        rw [Finset.card_erase_of_mem heF]
        omega
      apply hcut e (F.erase e) herase
      obtain ⟨c, hc⟩ := hB
      refine ⟨c, ?_⟩
      intro x y hxy
      apply hc
      obtain ⟨hxy, hnoterase⟩ := SimpleGraph.deleteEdges_adj.mp hxy
      obtain ⟨hG, hx, hy⟩ := hxy
      obtain ⟨hG, hne⟩ := SimpleGraph.deleteEdges_adj.mp hG
      have hne' : s(x, y) ≠ e := by simpa only [Set.mem_singleton_iff] using hne
      have hnotF : s(x, y) ∉ F := by
        intro hf
        exact hnoterase (Finset.mem_erase.mpr ⟨hne', hf⟩)
      exact SimpleGraph.deleteEdges_adj.mpr ⟨⟨hG, hsub hx, hsub hy⟩, hnotF⟩

/-- Short odd closed walks surviving every deletion of fewer than `k` edges
have a bounded finite vertex certificate for the absence of a `(k - 1)`-cut. -/
theorem certificate (G : SimpleGraph V) (L k : ℕ) (hk : 0 < k)
    (h : ∀ D : Finset (Sym2 V), D.card < k →
      ∃ v, ∃ w : (G.deleteEdges (D : Set (Sym2 V))).Walk v v,
        Odd w.length ∧ w.length ≤ L) :
    ∃ s : Finset V, s.card ≤ certSize L k ∧ ¬ HasCut (on G (s : Set V)) (k - 1) := by
  obtain ⟨s, hs, hcut⟩ := certificate_aux G L k h
  refine ⟨s, hs, ?_⟩
  rintro ⟨F, hF, hB⟩
  exact hcut F (by omega) hB

end E74
