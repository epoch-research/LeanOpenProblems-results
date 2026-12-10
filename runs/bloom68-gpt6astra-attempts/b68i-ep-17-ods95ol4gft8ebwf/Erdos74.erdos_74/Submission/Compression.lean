import Submission.CompressionTools

/-!
# Bounded-radius compression preserving the exact frustration

The bound is intentionally generous.  After deletions, short paths to the root
or a deleted-edge endpoint give a bounded nonbipartite witness.  A bounded
branching construction then preserves the original graph's entire frustration.
-/

namespace Erdos74Proof
open SimpleGraph
universe u
variable {V : Type u}

namespace Compression

/-- Vertex budget for the deletion branching construction. -/
def branchBound (b : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => b + b * b * branchBound b n

/-- The union of the branching witnesses needs at least `n` errors, even after `D`.
The ambient vertex type is unchanged throughout. -/
theorem compress_aux [Finite V] (G : SimpleGraph V) (S : Set V)
    (r : ℕ) (hr : HasRadius G S r) (n : ℕ) :
    ∀ D : Finset (Sym2 V), D.card + n ≤ tau (restrict G S) →
      ∃ T : Finset V,
        T.card ≤ branchBound (coverBound r (tau (restrict G S))) n ∧
        n ≤ tau (restrict ((restrict G S).deleteEdges (D : Set (Sym2 V)))
          (T : Set V)) := by
  classical
  induction n with
  | zero =>
      intro D hD
      exact ⟨∅, by simp [branchBound], Nat.zero_le _⟩
  | succ n ih =>
      intro D hD
      obtain ⟨U, hU, hn⟩ := radius_obstruction G S r hr D (by omega)
      let edge (i : U × U) : Sym2 V := s(i.1.val, i.2.val)
      have hnext (i : U × U) : (insert (edge i) D).card + n ≤ tau (restrict G S) := by
        have := Finset.card_insert_le (edge i) D
        omega
      choose W hWcard hWtau using (fun i : U × U => ih (insert (edge i) D) (hnext i))
      let T : Finset V := U ∪ Finset.univ.biUnion W
      have hUT : U ⊆ T := Finset.subset_union_left
      have hWT (i : U × U) : W i ⊆ T := by
        intro v hv
        exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hv⟩)
      let H := restrict G S
      let J := restrict (H.deleteEdges (D : Set (Sym2 V))) (T : Set V)
      let child (i : U × U) :=
        restrict (H.deleteEdges ((insert (edge i) D : Finset (Sym2 V)) : Set (Sym2 V)))
          (W i : Set V)
      have hchild (i : U × U) : child i ≤ J := by
        intro x y hxy
        obtain ⟨hh, hx, hy⟩ := hxy
        obtain ⟨hh, hd⟩ := deleteEdges_adj.mp hh
        refine ⟨deleteEdges_adj.mpr ⟨hh, ?_⟩, hWT i hx, hWT i hy⟩
        intro he
        exact hd (Finset.mem_insert_of_mem he)
      refine ⟨T, ?_, ?_⟩
      · calc
          T.card ≤ U.card + (Finset.univ.biUnion W).card := Finset.card_union_le _ _
          _ ≤ U.card + ∑ i : U × U, (W i).card :=
            Nat.add_le_add_left Finset.card_biUnion_le _
          _ ≤ U.card + ∑ _i : U × U, branchBound (coverBound r (tau H)) n := by
            gcongr with i hi
            exact hWcard i
          _ = U.card + U.card * U.card * branchBound (coverBound r (tau H)) n := by
            simp [mul_assoc]
          _ ≤ coverBound r (tau H) + coverBound r (tau H) * coverBound r (tau H) *
              branchBound (coverBound r (tau H)) n := by gcongr
          _ = branchBound (coverBound r (tau (restrict G S))) (n + 1) := rfl
      · obtain ⟨c, hc, hcost⟩ := exists_optimal J
        obtain ⟨x, y, hxy, heq⟩ := hn c hc
        let i : U × U := (⟨x, hxy.2.1⟩, ⟨y, hxy.2.2⟩)
        have he : edge i = s(x,y) := rfl
        have hnot : s(x,y) ∉ badEdges (child i) c := by
          intro hb
          have hh := (mem_badEdges.mp hb).1.1
          have hd := (deleteEdges_adj.mp hh).2
          exact hd (by simp [he])
        have hin : s(x,y) ∈ badEdges J c :=
          mem_badEdges.mpr ⟨⟨hxy.1, hUT hxy.2.1, hUT hxy.2.2⟩, heq⟩
        have hsub : insert s(x,y) (badEdges (child i) c) ⊆ badEdges J c :=
          Set.insert_subset hin (badEdges_mono (hchild i) c)
        have hcount := Set.ncard_le_ncard hsub (badEdges_finite J c)
        rw [Set.ncard_insert_of_notMem hnot] at hcount
        have hlow : n ≤ cutCost (child i) c :=
          (hWtau i).trans (tau_le_cutCost (child i) hc)
        change cutCost (child i) c + 1 ≤ cutCost J c at hcount
        change n + 1 ≤ tau J
        omega

end Compression

/-- A finite bound for exact-frustration compression at radius `r`. -/
def compressionBound (r t : ℕ) : ℕ :=
  Compression.branchBound (Compression.coverBound r t) t

@[simp] theorem compressionBound_zero (r : ℕ) : compressionBound r 0 = 0 := rfl

/-- A bounded-radius graph has a bounded vertex-supported subgraph with precisely
its own frustration. Vertices outside the returned support remain isolated. -/
theorem compress_radius [Finite V] (G : SimpleGraph V) (S : Set V) (r : ℕ)
    (hr : HasRadius G S r) :
    ∃ (J : SimpleGraph V) (T : Set V),
      J ≤ restrict G S ∧ T.Finite ∧
      (∀ ⦃x y⦄, J.Adj x y → x ∈ T ∧ y ∈ T) ∧
      tau J = tau (restrict G S) ∧
      T.ncard ≤ compressionBound r (tau (restrict G S)) := by
  classical
  obtain ⟨T, hcard, htau⟩ :=
    Compression.compress_aux G S r hr (tau (restrict G S)) ∅ (by simp)
  simp only [Finset.coe_empty, SimpleGraph.deleteEdges_empty] at htau
  refine ⟨restrict (restrict G S) (T : Set V), (T : Set V),
    restrict_le _ _, T.finite_toSet, ?_, ?_, ?_⟩
  · intro x y hxy
    exact hxy.2
  · exact le_antisymm (tau_mono (restrict_le _ _)) htau
  · simpa only [Set.ncard_coe_finset, compressionBound] using hcard

end Erdos74Proof
