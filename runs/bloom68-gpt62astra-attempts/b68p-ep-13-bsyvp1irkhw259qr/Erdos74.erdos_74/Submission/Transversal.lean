import FormalConjecturesUtil

/-! # Bounded witnesses for transversals of short odd closed walks -/

namespace Erdos74

open SimpleGraph

/-- A root walk uses at most `L + 1` vertices and has at most `L` distinct edges
on which to branch. -/
def witnessBound (L k : ℕ) : ℕ :=
  match k with
  | 0 => L + 1
  | k + 1 => L + 1 + L * witnessBound L k

variable {V : Type*}

private def HasTransversal (G : SimpleGraph V) (L k : ℕ) : Prop :=
  ∃ E : Finset (Sym2 V), E.card ≤ k ∧
    ∀ (v : V) (p : (G.deleteEdges (E : Set (Sym2 V))).Walk v v),
      p.length ≤ L → Even p.length

private lemma exists_bad_walk {G : SimpleGraph V} {L k : ℕ} (h : ¬ HasTransversal G L k) :
    ∃ (v : V) (p : G.Walk v v), p.length ≤ L ∧ ¬ Even p.length := by
  classical
  by_contra! hall
  apply h
  refine ⟨∅, by simp, ?_⟩
  rw [Finset.coe_empty, deleteEdges_empty]
  exact hall

private lemma support_card_le {G : SimpleGraph V} [DecidableEq V] {u v : V}
    (p : G.Walk u v) {L : ℕ} (hp : p.length ≤ L) : p.support.toFinset.card ≤ L + 1 :=
  p.support.toFinset_card_le.trans (p.length_support.trans_le (Nat.succ_le_succ hp))

/-- An odd loop supported in `S` must lose an edge if the induced graph on `S`
becomes two-colorable. -/
private lemma deletion_meets_loop {G : SimpleGraph V} {v : V} (p : G.Walk v v)
    (hodd : ¬ Even p.length) {S : Finset V} {E : Finset (Sym2 V)}
    (hs : ∀ x ∈ p.support, x ∈ S)
    (hc : ((G.deleteEdges (E : Set (Sym2 V))).induce (S : Set V)).Colorable 2) :
    ∃ e ∈ p.edges, e ∈ E := by
  classical
  by_contra! hmiss
  let q := p.toDeleteEdges (E : Set (Sym2 V)) hmiss
  have hq : ∀ x ∈ q.support, x ∈ (S : Set V) := by
    simpa only [q, Walk.toDeleteEdges, Walk.support_transfer, Finset.mem_coe] using hs
  have hev := two_colorable_iff_forall_loop_even.mp hc _ (q.induce (S : Set V) hq)
  have hlen : (q.induce (S : Set V) hq).length = q.length := by
    simpa only [Walk.length_map] using! congrArg Walk.length (q.map_induce hq)
  exact hodd (by simpa only [hlen, q, Walk.toDeleteEdges, Walk.length_transfer] using hev)

/-- Failure of a global transversal has a bounded witness that cannot even be
made two-colorable by `k` deletions. -/
private lemma exists_obstruction (G : SimpleGraph V) (L k : ℕ) (h : ¬ HasTransversal G L k) :
    ∃ S : Finset V, S.card ≤ witnessBound L k ∧
      ∀ E : Finset (Sym2 V), E.card ≤ k →
        ¬ ((G.deleteEdges (E : Set (Sym2 V))).induce (S : Set V)).Colorable 2 := by
  classical
  induction k generalizing G with
  | zero =>
    obtain ⟨v, p, hp, hodd⟩ := exists_bad_walk h
    refine ⟨p.support.toFinset, support_card_le p hp, ?_⟩
    intro E hE hc
    obtain ⟨e, _, he⟩ := deletion_meets_loop p hodd (fun _ hx ↦ List.mem_toFinset.mpr hx) hc
    exact (Nat.not_lt_of_ge hE) (Finset.card_pos.mpr ⟨e, he⟩)
  | succ k ih =>
    obtain ⟨v, p, hp, hodd⟩ := exists_bad_walk h
    -- A transversal in a branch could be extended by the branch edge.
    have hbranch (e : Sym2 V) : ¬ HasTransversal (G.deleteEdges {e}) L k := by
      rintro ⟨D, hD, hwalk⟩
      apply h
      refine ⟨insert e D, (Finset.card_insert_le e D).trans (Nat.succ_le_succ hD), ?_⟩
      rw [deleteEdges_deleteEdges, Set.singleton_union] at hwalk
      rw [Finset.coe_insert]
      exact hwalk
    choose T hT hbad using fun e ↦ ih _ (hbranch e)
    let A := p.edges.toFinset
    let S := p.support.toFinset ∪ A.biUnion T
    refine ⟨S, ?_, ?_⟩
    · have hA : A.card ≤ L := p.edges.toFinset_card_le.trans (p.length_edges.trans_le hp)
      have hU := Finset.card_biUnion_le_card_mul A T (witnessBound L k) (fun e _ ↦ hT e)
      exact (Finset.card_union_le _ _).trans <| Nat.add_le_add (support_card_le p hp)
        (hU.trans (Nat.mul_le_mul_right _ hA))
    · intro E hE hc
      have hs : ∀ x ∈ p.support, x ∈ S :=
        fun _ hx ↦ Finset.mem_union_left _ (List.mem_toFinset.mpr hx)
      obtain ⟨e, hep, heE⟩ := deletion_meets_loop p hodd hs hc
      -- Restrict the coloring to the branch for `e`, where `e` is already absent.
      have hsub : T e ⊆ S :=
        (Finset.subset_biUnion_of_mem T (show e ∈ A from List.mem_toFinset.mpr hep)).trans
          Finset.subset_union_right
      have hcT : ((G.deleteEdges (E : Set (Sym2 V))).induce (T e : Set V)).Colorable 2 :=
        hc.of_hom ((G.deleteEdges (E : Set (Sym2 V))).induceHomOfLE
          (Finset.coe_subset.mpr hsub)).toHom
      have hrem : (E.erase e).card ≤ k := by
        have := Finset.card_erase_add_one heE
        omega
      apply hbad e (E.erase e) hrem
      simpa only [deleteEdges_deleteEdges, Set.singleton_union, ← Finset.coe_insert,
        Finset.insert_erase heE] using hcT

/-- Local two-colorability after `k` edge deletions implies a single global set
of at most `k` edges meeting all odd closed walks of length at most `L`. -/
theorem short_transversal {V : Type*} (G : SimpleGraph V) (L k : ℕ)
    (hloc : ∀ S : Finset V, S.card ≤ witnessBound L k →
      ∃ E : Finset (Sym2 V), E.card ≤ k ∧
        ((G.deleteEdges (E : Set (Sym2 V))).induce (S : Set V)).Colorable 2) :
    ∃ E : Finset (Sym2 V), E.card ≤ k ∧
      ∀ (v : V) (p : (G.deleteEdges (E : Set (Sym2 V))).Walk v v),
        p.length ≤ L → Even p.length := by
  change HasTransversal G L k
  by_contra h
  obtain ⟨S, hS, hbad⟩ := exists_obstruction G L k h
  obtain ⟨E, hE, hc⟩ := hloc S hS
  exact hbad E hE hc

end Erdos74
