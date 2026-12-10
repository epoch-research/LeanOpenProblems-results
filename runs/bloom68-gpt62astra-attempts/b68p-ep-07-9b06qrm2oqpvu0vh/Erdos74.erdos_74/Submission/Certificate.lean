import Submission.Core

/-! Finite certificates for hitting all short odd closed walks by edge deletions. -/

namespace E74Proof

open SimpleGraph

/-- The support of one walk, plus one smaller certificate for each of its edges. -/
def certSize (L k : ℕ) : ℕ :=
  match k with
  | 0 => L + 1
  | n + 1 => L + 1 + L * certSize L n

variable {V : Type*}

/-- An odd closed walk supported in a locally bicolored set must use a deleted edge. -/
private theorem oddWalk_meets_deletion {G : SimpleGraph V} {v : V} (p : G.Walk v v)
    (hp : ¬ Even p.length) {s : Finset V} (hs : ∀ x ∈ p.support, x ∈ s)
    {D : Finset (Sym2 V)} (hb : BicolOn (G.deleteEdges ↑D) (fun x => x ∈ s)) :
    ∃ e ∈ p.edges, e ∈ D := by
  classical
  by_contra! havoid
  let q := p.toDeleteEdges (↑D) havoid
  have hq : ∀ x ∈ q.support, x ∈ (s : Set V) := by
    simpa only [q, Walk.toDeleteEdges, Walk.support_transfer, Finset.mem_coe] using hs
  obtain ⟨c, hc⟩ := hb
  have h₂ : ((G.deleteEdges ↑D).induce (s : Set V)).Colorable 2 :=
    ⟨Coloring.mk (fun x => c x.val) fun {x y} hxy => hc x.property y.property (induce_adj.mp hxy)⟩
  have heven := two_colorable_iff_forall_loop_even.mp h₂ _ (q.induce _ hq)
  have hlen := congrArg Walk.length (q.map_induce hq)
  rw [Walk.length_map] at hlen
  have hq_len : q.length = p.length := p.length_transfer _
  exact hp ((hlen.trans hq_len) ▸ heven)

private theorem exists_bad_walk {G : SimpleGraph V} {L k : ℕ}
    (h : ¬ ∃ D : Finset (Sym2 V), D.card ≤ k ∧ ShortEven (G.deleteEdges ↑D) L) :
    ∃ (v : V) (p : G.Walk v v), p.length ≤ L ∧ ¬ Even p.length := by
  have hn : ¬ ShortEven G L := fun he =>
    h ⟨∅, by simp, by simpa only [Finset.coe_empty, deleteEdges_empty] using he⟩
  simpa only [ShortEven, not_forall, exists_prop] using hn

private theorem support_card_le [DecidableEq V] {G : SimpleGraph V} {v w : V}
    (p : G.Walk v w) {L : ℕ} (hp : p.length ≤ L) : p.support.toFinset.card ≤ L + 1 :=
  p.support.toFinset_card_le.trans (by simpa only [Walk.length_support] using Nat.succ_le_succ hp)

/-- Failure to hit the walks globally is already witnessed on a bounded vertex set. -/
private theorem exists_bad_local (G : SimpleGraph V) (L k : ℕ)
    (h : ¬ ∃ D : Finset (Sym2 V), D.card ≤ k ∧ ShortEven (G.deleteEdges ↑D) L) :
    ∃ s : Finset V, s.card ≤ certSize L k ∧ ¬ LocalDel G s k := by
  classical
  induction k generalizing G with
  | zero =>
    obtain ⟨v, p, hpL, hp⟩ := exists_bad_walk h
    refine ⟨p.support.toFinset, support_card_le p hpL, ?_⟩
    rintro ⟨D, hD, hc⟩
    obtain ⟨e, _, heD⟩ := oddWalk_meets_deletion p hp (fun _ hx => List.mem_toFinset.mpr hx) hc
    exact (Finset.card_pos.mpr ⟨e, heD⟩).not_ge hD
  | succ k ih =>
    obtain ⟨v, p, hpL, hp⟩ := exists_bad_walk h
    -- If a branch had a solution, adding its edge back to the deletion set would solve G.
    have branch (e : Sym2 V) : ∃ s : Finset V,
        s.card ≤ certSize L k ∧ ¬ LocalDel (G.deleteEdges {e}) s k := by
      apply ih (G.deleteEdges {e})
      rintro ⟨D, hD, heven⟩
      refine h ⟨insert e D, (Finset.card_insert_le _ _).trans (Nat.succ_le_succ hD), ?_⟩
      simpa only [deleteEdges_deleteEdges, Set.singleton_union, Finset.coe_insert] using heven
    choose S hsize hbad using branch
    let E := p.edges.toFinset
    refine ⟨p.support.toFinset ∪ E.biUnion S, ?_, ?_⟩
    · have hE : E.card ≤ L :=
        p.edges.toFinset_card_le.trans (by simpa only [Walk.length_edges] using hpL)
      exact (Finset.card_union_le _ _).trans <| Nat.add_le_add (support_card_le p hpL) <|
        (Finset.card_biUnion_le_card_mul E S _ (fun e _ => hsize e)).trans
          (Nat.mul_le_mul_right _ hE)
    · rintro ⟨D, hD, hc⟩
      obtain ⟨e, he, heD⟩ := oddWalk_meets_deletion p hp
        (fun _ hx => Finset.mem_union_left _ (List.mem_toFinset.mpr hx)) hc
      have heE : e ∈ E := List.mem_toFinset.mpr he
      have hsub : S e ⊆ p.support.toFinset ∪ E.biUnion S :=
        (Finset.subset_biUnion_of_mem S heE).trans Finset.subset_union_right
      -- Deleting e first leaves at most k deletions and the same coloring on its branch.
      refine hbad e ⟨D.erase e, ?_, ?_⟩
      · rw [Finset.card_erase_of_mem heD]
        omega
      · rw [deleteEdges_deleteEdges, Set.singleton_union, ← Finset.coe_insert,
          Finset.insert_erase heD]
        obtain ⟨c, hcolor⟩ := hc
        exact ⟨c, fun ⦃_ _⦄ hx hy hxy => hcolor (hsub hx) (hsub hy) hxy⟩

/-- Bounded local deletion certificates suffice to make all short closed walks even. -/
theorem shortEven_of_local {V : Type*} (G : SimpleGraph V) (L k : ℕ)
    (h : ∀ s : Finset V, s.card ≤ certSize L k → LocalDel G s k) :
    ∃ D : Finset (Sym2 V), D.card ≤ k ∧ ShortEven (G.deleteEdges (↑D)) L := by
  by_contra hn
  obtain ⟨s, hs, hbad⟩ := exists_bad_local G L k hn
  exact hbad (h s hs)

end E74Proof
