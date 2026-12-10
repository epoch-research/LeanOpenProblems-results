import Submission.Local

/-! # A bounded vertex certificate for short odd closed walks -/

namespace Erdos74Aux

open SimpleGraph

variable {V : Type*}

/-- A node of the obstruction tree contributes at most `l + 1` vertices
and has at most `l` children, one for each possible deleted edge of its walk. -/
private def vertexBound (l : ℕ) : ℕ → ℕ
  | 0 => l + 1
  | k + 1 => l + 1 + l * vertexBound l k

private theorem even_of_properOn {G : SimpleGraph V} {v : V} (p : G.Walk v v)
    {S : Finset V} {c : V → Fin 2} (hs : ∀ x ∈ p.support, x ∈ S)
    (hc : ProperOn G (fun x => x ∈ S) c) : Even p.length := by
  have hcol : (G.induce (S : Set V)).Colorable 2 :=
    ⟨Coloring.mk (fun x => c x.1) fun {x y} hxy => hc x.2 y.2 (induce_adj.mp hxy)⟩
  have hlen : (p.induce (S : Set V) hs).length = p.length := calc
    _ = ((p.induce (S : Set V) hs).map (Embedding.induce (S : Set V)).toHom).length :=
      (Walk.length_map _ _).symm
    _ = _ := congrArg Walk.length (Walk.map_induce (s := (S : Set V)) p hs)
  rw [← hlen]
  exact two_colorable_iff_forall_loop_even.mp hcol _ _

/-- To color a set containing an odd closed walk, at least one edge of the walk
must be deleted: otherwise the same walk survives, with the same support. -/
private theorem must_hit {G : SimpleGraph V} {v : V} (p : G.Walk v v) (ho : ¬ Even p.length)
    {S : Finset V} {D : Finset (Sym2 V)} {c : V → Fin 2} (hs : ∀ x ∈ p.support, x ∈ S)
    (hc : ProperOn (G.deleteEdges (D : Set (Sym2 V))) (fun x => x ∈ S) c) :
    ∃ e ∈ p.edges, e ∈ D := by
  by_contra! h
  let q := p.toDeleteEdges (D : Set (Sym2 V)) h
  have hqs : ∀ x ∈ q.support, x ∈ S := by
    simpa only [q, Walk.toDeleteEdges, Walk.support_transfer] using hs
  have hq := even_of_properOn q hqs hc
  exact ho (by simpa only [q, Walk.toDeleteEdges, Walk.length_transfer] using hq)

/-- If every allowed deletion leaves a short odd closed walk, a bounded set of
vertices already defeats every attempt at a proper binary labeling. -/
private theorem bounded_obstruction (k l : ℕ) (G : SimpleGraph V)
    (hbad : ∀ D : Finset (Sym2 V), D.card ≤ k → ¬ ShortEven (G.deleteEdges (D : Set (Sym2 V))) l) :
    ∃ S : Finset V, S.card ≤ vertexBound l k ∧
      ∀ D : Finset (Sym2 V), D.card ≤ k → ∀ c : V → Fin 2,
        ¬ ProperOn (G.deleteEdges (D : Set (Sym2 V))) (fun x => x ∈ S) c := by
  classical
  induction k using Nat.strong_induction_on generalizing G with
  | h k ih =>
    have hnot : ¬ ShortEven G l := by
      simpa only [Finset.coe_empty, deleteEdges_empty] using hbad ∅ (by simp)
    simp only [ShortEven, not_forall] at hnot
    obtain ⟨v, p, hp, ho⟩ := hnot
    let W := p.support.toFinset
    have hW : W.card ≤ l + 1 :=
      p.support.toFinset_card_le.trans (by simpa using Nat.succ_le_succ hp)
    cases k with
    | zero =>
      refine ⟨W, hW, ?_⟩
      intro D hD c hc
      obtain ⟨e, _, heD⟩ := must_hit p ho (fun _ hx => List.mem_toFinset.mpr hx) hc
      exact (Nat.not_lt_of_ge hD) (Finset.card_pos.mpr ⟨e, heD⟩)
    | succ k =>
      -- Spending one deletion on `e` leaves a bad instance with budget `k`.
      have hbranch (e : Sym2 V) (D : Finset (Sym2 V)) (hD : D.card ≤ k) :
          ¬ ShortEven ((G.deleteEdges {e}).deleteEdges (D : Set (Sym2 V))) l := by
        have hi := hbad (insert e D) ((Finset.card_insert_le e D).trans (Nat.succ_le_succ hD))
        simpa only [Finset.coe_insert, deleteEdges_deleteEdges, Set.singleton_union] using hi
      choose S hS hnS using fun e => ih k (Nat.lt_succ_self k) (G.deleteEdges {e}) (hbranch e)
      let E := p.edges.toFinset
      have hE : E.card ≤ l := p.edges.toFinset_card_le.trans (by simpa using hp)
      refine ⟨W ∪ E.biUnion S, ?_, ?_⟩
      · exact (Finset.card_union_le _ _).trans (Nat.add_le_add hW
          ((Finset.card_biUnion_le_card_mul E S (vertexBound l k) (fun e _ => hS e)).trans
            (Nat.mul_le_mul_right _ hE)))
      · intro D hD c hc
        obtain ⟨e, he, heD⟩ := must_hit p ho
          (fun _ hx => Finset.mem_union_left _ (List.mem_toFinset.mpr hx)) hc
        have hsize : (D.erase e).card ≤ k := by
          have := Finset.card_erase_add_one heD
          omega
        apply hnS e (D.erase e) hsize c
        -- On the chosen branch, the remaining deletions give exactly the parent graph after `D`.
        have hrest : ({e} : Set (Sym2 V)) ∪ ↑(D.erase e) = (D : Set (Sym2 V)) := by
          rw [Set.singleton_union, ← Finset.coe_insert, Finset.insert_erase heD]
        rw [deleteEdges_deleteEdges, hrest]
        have hsub {x : V} (hx : x ∈ S e) : x ∈ W ∪ E.biUnion S :=
          Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨e, List.mem_toFinset.mpr he, hx⟩)
        intro x y hx hy hxy
        exact hc (hsub hx) (hsub hy) hxy

/-- A bounded local test for bipartiteness after at most `k` deletions guarantees
one global deletion set of size at most `k` that hits all short odd closed walks. -/
theorem certificate.{u} (k l : ℕ) :
    ∃ b : ℕ, ∀ (V : Type u) (G : SimpleGraph V), LocalDelete G b k →
      ∃ D : Finset (Sym2 V), D.card ≤ k ∧ ShortEven (G.deleteEdges (D : Set (Sym2 V))) l := by
  refine ⟨vertexBound l k, ?_⟩
  intro V G hlocal
  by_contra h
  obtain ⟨S, hS, hfail⟩ := bounded_obstruction k l G (fun D hD hs => h ⟨D, hD, hs⟩)
  obtain ⟨D, hD, c, hc⟩ := hlocal S hS
  exact hfail D hD c hc

end Erdos74Aux
