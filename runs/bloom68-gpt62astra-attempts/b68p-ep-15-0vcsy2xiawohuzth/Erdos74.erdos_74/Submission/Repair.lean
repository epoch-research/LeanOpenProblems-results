import Submission.Local

/-! # Bounded local repair hits all short odd closed walks -/

namespace E74

open SimpleGraph

/-- Vertex bound for a tree of obstructions: a root walk on at most `L + 1`
vertices, and one smaller-budget subtree for each of its at most `L` edges. -/
def repairBound : ℕ → ℕ → ℕ
  | 0, L => L + 1
  | k + 1, L => L + 1 + L * repairBound k L

variable {V : Type*}

private theorem even_of_bipOn {G : SimpleGraph V} {s : Set V} (hc : BipOn G s)
    {v : V} (p : G.Walk v v) (hs : ∀ x ∈ p.support, x ∈ s) : Even p.length := by
  obtain ⟨c, hc⟩ := hc
  have hcol : (G.induce s).Colorable 2 :=
    ⟨Coloring.mk (fun x => c x.val) (fun {x y} hxy => hc x.property y.property hxy)⟩
  have hlen : p.length = (p.induce s hs).length :=
    (congrArg Walk.length (p.map_induce hs)).symm.trans (Walk.length_map _ _)
  rw [hlen]
  exact two_colorable_iff_forall_loop_even.mp hcol _ _

/-- If a repair two-colors the support of a bad walk, it deletes one of its edges. -/
private theorem repair_hits_walk {G : SimpleGraph V} {v : V} (p : G.Walk v v)
    (hn : ¬ Even p.length) {s : Set V} {E : Finset (Sym2 V)}
    (hc : BipOn (G.deleteEdges (E : Set (Sym2 V))) s) (hs : ∀ x ∈ p.support, x ∈ s) :
    ∃ e ∈ p.edges, e ∈ E := by
  classical
  by_contra! hmiss
  let q := p.toDeleteEdges (E : Set (Sym2 V)) hmiss
  have hqs : ∀ x ∈ q.support, x ∈ s := by
    simpa only [q, Walk.toDeleteEdges, Walk.support_transfer] using hs
  have heven := even_of_bipOn hc q hqs
  exact hn (by simpa only [q, Walk.toDeleteEdges, Walk.length_transfer] using heven)

/-- With no global short-walk transversal of size `k`, there is a bounded
vertex set that cannot be two-colored after any `k` deletions. -/
private theorem small_obstruction (G : SimpleGraph V) (k L : ℕ)
    (hbad : ∀ E : Finset (Sym2 V), E.card ≤ k → ¬ ShortEven (G.deleteEdges (E : Set (Sym2 V))) L) :
    ∃ t : Finset V, t.card ≤ repairBound k L ∧ ∀ E : Finset (Sym2 V), E.card ≤ k →
      ¬ BipOn (G.deleteEdges (E : Set (Sym2 V))) (t : Set V) := by
  classical
  induction k using Nat.strong_induction_on generalizing G with | h k ih =>
  have hG : ¬ ShortEven G L := by simpa using hbad ∅ (by simp)
  have hroot : ∃ v, ∃ p : G.Walk v v, p.length ≤ L ∧ ¬ Even p.length := by
    simpa only [ShortEven, not_forall, exists_prop] using hG
  obtain ⟨v, p, hlen, hn⟩ := hroot
  let S := p.support.toFinset
  have hS : S.card ≤ L + 1 := p.support.toFinset_card_le.trans
    (by simpa only [Walk.length_support] using Nat.succ_le_succ hlen)
  have hmem : ∀ x ∈ p.support, x ∈ S := fun _ hx => List.mem_toFinset.mpr hx
  cases k with
  | zero =>
    refine ⟨S, hS, fun E hE hc => ?_⟩
    obtain ⟨e, _, he⟩ := repair_hits_walk p hn hc hmem
    exact (Nat.not_lt_of_ge hE) (Finset.card_pos.mpr ⟨e, he⟩)
  | succ k =>
    -- A transversal after deleting `e` would extend to one for `G` by inserting `e`.
    have hbranch (e : Sym2 V) (D : Finset (Sym2 V)) (hD : D.card ≤ k) :
        ¬ ShortEven ((G.deleteEdges {e}).deleteEdges (D : Set (Sym2 V))) L := by
      intro heven
      apply hbad (insert e D) ((Finset.card_insert_le e D).trans (Nat.succ_le_succ hD))
      simpa only [deleteEdges_deleteEdges, Set.singleton_union, Finset.coe_insert] using heven
    choose T hT hTbad using fun e => ih k (Nat.lt_succ_self k) (G.deleteEdges {e}) (hbranch e)
    let A := p.edges.toFinset
    have hA : A.card ≤ L := p.edges.toFinset_card_le.trans
      (by simpa only [Walk.length_edges] using hlen)
    refine ⟨S ∪ A.biUnion T, ?_, ?_⟩
    · exact (Finset.card_union_le S _).trans <| Nat.add_le_add hS <|
        (A.card_biUnion_le_card_mul T _ (fun e _ => hT e)).trans (Nat.mul_le_mul_right _ hA)
    · intro E hE hc
      obtain ⟨e, hep, he⟩ := repair_hits_walk p hn hc (fun x hx =>
        Finset.mem_union_left _ (hmem x hx))
      have hsub : T e ⊆ S ∪ A.biUnion T := Finset.Subset.trans
        (Finset.subset_biUnion_of_mem T (List.mem_toFinset.mpr hep)) Finset.subset_union_right
      -- Removing the forced edge from `E` would repair its subtree with only `k` edges.
      refine hTbad e (E.erase e) ?_ ?_
      · rw [Finset.card_erase_of_mem he]
        omega
      · rw [deleteEdges_deleteEdges, Set.singleton_union, ← Finset.coe_insert, Finset.insert_erase he]
        obtain ⟨c, hc⟩ := hc
        exact ⟨c, fun {x y} hx hy => hc (hsub hx) (hsub hy)⟩

/-- Bounded local repair supplies one global deletion set hitting every
non-even closed walk of length at most `L`. -/
theorem repair_to_shortEven {V : Type*} (G : SimpleGraph V) (k L : ℕ)
    (h : LocalRepair G k (repairBound k L)) :
    ∃ E : Finset (Sym2 V), E.card ≤ k ∧ ShortEven (G.deleteEdges (E : Set (Sym2 V))) L := by
  classical
  by_contra hnone
  obtain ⟨t, ht, hbad⟩ := small_obstruction G k L (fun E hE hEven => hnone ⟨E, hE, hEven⟩)
  obtain ⟨E, hE, hc⟩ := h t ht
  exact hbad E hE hc

end E74
