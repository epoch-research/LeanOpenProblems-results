import Submission.Common

/-!
# Finite certificates for bounded edge deletion

Failure to make a graph locally bipartite by deleting at most `k` edges has a
finite vertex-set certificate.  At each successor step we branch over the
ordered pairs in one non-bipartite set of at most `L` vertices.
-/

namespace Erdos74Proof

open SimpleGraph

universe u
variable {V : Type u}

/-- A bound on the number of vertices needed to certify failure of an edge cover. -/
def CertBound (L : ℕ) : ℕ → ℕ
  | 0 => L
  | k + 1 => L + L ^ 2 * CertBound L k

@[simp] theorem certBound_zero (L : ℕ) : CertBound L 0 = L := rfl

@[simp] theorem certBound_succ (L k : ℕ) :
    CertBound L (k + 1) = L + L ^ 2 * CertBound L k := rfl

/-- The certificate budget is at least the local bipartiteness budget. -/
theorem le_certBound (L k : ℕ) : L ≤ CertBound L k := by
  cases k <;> simp [CertBound]

/-- If no set of at most `k` edges makes `G` locally bipartite, one vertex set
of size at most `CertBound L k` witnesses failure for every such deletion set.
The ambient vertex type need not be finite. -/
theorem exists_certificate_of_no_edgecover (G : SimpleGraph V) (L k : ℕ)
    (hG : ¬ ∃ E : Finset (Sym2 V),
      E.card ≤ k ∧ LocalBip (G.deleteEdges (E : Set (Sym2 V))) L) :
    ∃ s : Finset V, s.card ≤ CertBound L k ∧
      ∀ E : Finset (Sym2 V), E.card ≤ k →
        ¬ ColorOn (G.deleteEdges (E : Set (Sym2 V))) (s : Set V) 2 := by
  classical
  induction k generalizing G with
  | zero =>
      have hnot : ¬ LocalBip G L := by
        intro hlocal
        apply hG
        refine ⟨∅, by simp, ?_⟩
        simpa only [Finset.coe_empty, SimpleGraph.deleteEdges_empty] using hlocal
      simp only [LocalBip, not_forall] at hnot
      obtain ⟨s, hs, hbad⟩ := hnot
      refine ⟨s, hs, ?_⟩
      intro E hE hcolor
      have hEempty : E = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hE)
      subst E
      exact hbad (by simpa only [Finset.coe_empty, SimpleGraph.deleteEdges_empty] using hcolor)
  | succ k ih =>
      have hnot : ¬ LocalBip G L := by
        intro hlocal
        apply hG
        refine ⟨∅, by simp, ?_⟩
        simpa only [Finset.coe_empty, SimpleGraph.deleteEdges_empty] using hlocal
      simp only [LocalBip, not_forall] at hnot
      obtain ⟨S, hS, hbad⟩ := hnot
      -- Deleting any one pair first leaves an obstruction for the smaller budget.
      have hbranch : ∀ p : V × V, ∃ t : Finset V,
          t.card ≤ CertBound L k ∧
          ∀ E : Finset (Sym2 V), E.card ≤ k →
            ¬ ColorOn
              ((G.deleteEdges ({s(p.1, p.2)} : Set (Sym2 V))).deleteEdges
                (E : Set (Sym2 V))) (t : Set V) 2 := by
        intro p
        apply ih
        rintro ⟨E, hE, hlocal⟩
        apply hG
        refine ⟨insert s(p.1, p.2) E,
          (Finset.card_insert_le _ _).trans (Nat.add_le_add_right hE 1), ?_⟩
        simpa only [SimpleGraph.deleteEdges_deleteEdges, Finset.coe_insert,
          Set.singleton_union] using hlocal
      choose t htcard htbad using hbranch
      let s : Finset V := S ∪ (S.product S).biUnion t
      refine ⟨s, ?_, ?_⟩
      · calc
          s.card ≤ S.card + ((S.product S).biUnion t).card :=
            Finset.card_union_le _ _
          _ ≤ L + (S.product S).card * CertBound L k :=
            Nat.add_le_add hS
              (Finset.card_biUnion_le_card_mul _ _ _ (fun p _ => htcard p))
          _ ≤ L + L ^ 2 * CertBound L k := by
            rw [Finset.product_eq_sprod, Finset.card_product, pow_two]
            exact Nat.add_le_add_left
              (Nat.mul_le_mul_right _ (Nat.mul_le_mul hS hS)) L
          _ = CertBound L (k + 1) := rfl
      · intro E hE hcolor
        -- Some deleted pair must be an actual edge inside the initial bad set.
        have hhit : ∃ v ∈ S, ∃ w ∈ S, G.Adj v w ∧ s(v, w) ∈ E := by
          by_contra! hnone
          apply hbad
          obtain ⟨c, hc⟩ := hcolor
          refine ⟨c, hc.1, ?_⟩
          intro v w hv hw hadj
          exact hc.2 (Finset.mem_union_left _ hv) (Finset.mem_union_left _ hw)
            (SimpleGraph.deleteEdges_adj.mpr ⟨hadj, hnone v hv w hw hadj⟩)
        obtain ⟨v, hv, w, hw, _, he⟩ := hhit
        have herase : (E.erase s(v, w)).card ≤ k := by
          have hcard := Finset.card_erase_add_one he
          omega
        apply htbad (v, w) (E.erase s(v, w)) herase
        have hdelete :
            (G.deleteEdges ({s(v, w)} : Set (Sym2 V))).deleteEdges
                (E.erase s(v, w) : Set (Sym2 V)) =
              G.deleteEdges (E : Set (Sym2 V)) := by
          rw [SimpleGraph.deleteEdges_deleteEdges, Set.singleton_union,
            ← Finset.coe_insert, Finset.insert_erase he]
        rw [hdelete]
        exact hcolor.mono le_rfl (fun x hx =>
          Finset.mem_union_right S
            (Finset.mem_biUnion.mpr ⟨(v, w), Finset.mem_product.mpr ⟨hv, hw⟩, hx⟩))

/-- Testing all induced vertex sets up to the certificate bound suffices to
find one edge-deletion set that works simultaneously on all sets of size at
most `L`.  In particular this applies to every finite ambient vertex type. -/
theorem exists_localBip_edgecover (G : SimpleGraph V) (L k : ℕ)
    (h : ∀ s : Finset V, s.card ≤ CertBound L k →
      ∃ E : Finset (Sym2 V), E.card ≤ k ∧
        ColorOn (G.deleteEdges (E : Set (Sym2 V))) (s : Set V) 2) :
    ∃ E : Finset (Sym2 V), E.card ≤ k ∧
      LocalBip (G.deleteEdges (E : Set (Sym2 V))) L := by
  classical
  by_contra hG
  obtain ⟨s, hs, hbad⟩ := exists_certificate_of_no_edgecover G L k hG
  obtain ⟨E, hE, hcolor⟩ := h s hs
  exact hbad E hE hcolor

/-- The simultaneous deletion set can moreover be chosen to contain only
actual edges of `G`. -/
theorem exists_localBip_edgecover_subset (G : SimpleGraph V) (L k : ℕ)
    (h : ∀ s : Finset V, s.card ≤ CertBound L k →
      ∃ E : Finset (Sym2 V), E.card ≤ k ∧
        ColorOn (G.deleteEdges (E : Set (Sym2 V))) (s : Set V) 2) :
    ∃ E : Finset (Sym2 V), (E : Set (Sym2 V)) ⊆ G.edgeSet ∧ E.card ≤ k ∧
      LocalBip (G.deleteEdges (E : Set (Sym2 V))) L := by
  classical
  obtain ⟨E, hE, hlocal⟩ := exists_localBip_edgecover G L k h
  refine ⟨E.filter (fun e => e ∈ G.edgeSet), ?_,
    (Finset.card_filter_le _ _).trans hE, ?_⟩
  · intro e he
    exact (Finset.mem_filter.mp he).2
  · have hdelete :
        G.deleteEdges (E.filter (fun e => e ∈ G.edgeSet) : Set (Sym2 V)) =
          G.deleteEdges (E : Set (Sym2 V)) := by
      simpa only [Finset.coe_filter, Set.inter_def, Finset.mem_coe] using
        (G.deleteEdges_eq_inter_edgeSet (E : Set (Sym2 V))).symm
    rw [hdelete]
    exact hlocal

end Erdos74Proof
