import Submission.Basic

/-!
Finite branching certificates for short odd cycles, and the finite-vertex
bipartiteness consequence.
-/

namespace Erdos74Proof

open SimpleGraph

universe u v w

/-- A bounded-branching certificate: if sets of at most `q` edges never meet
all the objects, the same is witnessed on at most `(L + 1) ^ (q + 1)` vertices.
The indexing type and the ambient vertex/edge types need not be finite. -/
private lemma branching_certificate {V : Type u} {E : Type v} {I : Type w}
    (edges : I → Finset E) (verts : I → Finset V) (L q : ℕ)
    (hedges : ∀ i, (edges i).card ≤ L)
    (hverts : ∀ i, (verts i).card ≤ L + 1)
    (havoid : ∀ F : Finset E, F.card ≤ q → ∃ i, Disjoint (edges i) F) :
    ∃ S : Finset V, S.card ≤ (L + 1) ^ (q + 1) ∧
      ∀ F : Finset E, F.card ≤ q →
        ∃ i, verts i ⊆ S ∧ Disjoint (edges i) F := by
  classical
  induction q generalizing I with
  | zero =>
      obtain ⟨i, hi⟩ := havoid ∅ (by simp)
      refine ⟨verts i, by simpa using hverts i, ?_⟩
      intro F hF
      have : F = ∅ := Finset.card_eq_zero.mp (by omega)
      subst F
      exact ⟨i, Finset.Subset.refl _, hi⟩
  | succ q ih =>
      obtain ⟨i₀, _⟩ := havoid ∅ (by simp)
      have hbranch (e : {e // e ∈ edges i₀}) :
          ∃ S : Finset V, S.card ≤ (L + 1) ^ (q + 1) ∧
            ∀ F : Finset E, F.card ≤ q →
              ∃ i : {i // e.val ∉ edges i},
                verts i.val ⊆ S ∧ Disjoint (edges i.val) F := by
        apply ih (fun i : {i // e.val ∉ edges i} => edges i.val)
          (fun i => verts i.val)
          (fun i => hedges i.val) (fun i => hverts i.val)
        intro F hF
        obtain ⟨i, hi⟩ := havoid (insert e.val F)
          ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right hF 1))
        refine ⟨⟨i, ?_⟩, hi.mono_right (Finset.subset_insert _ _)⟩
        intro hei
        exact Finset.disjoint_left.mp hi hei (Finset.mem_insert_self _ _)
      choose S hS havoidS using hbranch
      let T := verts i₀ ∪ (edges i₀).attach.biUnion S
      refine ⟨T, ?_, ?_⟩
      · have hpow : L + 1 ≤ (L + 1) ^ (q + 1) :=
          Nat.le_pow (by omega)
        calc
          T.card ≤ (verts i₀).card + ((edges i₀).attach.biUnion S).card :=
            Finset.card_union_le _ _
          _ ≤ (L + 1) + ∑ e ∈ (edges i₀).attach, (S e).card :=
            Nat.add_le_add (hverts i₀) (Finset.card_biUnion_le)
          _ ≤ (L + 1) + ∑ _e ∈ (edges i₀).attach, (L + 1) ^ (q + 1) := by
            gcongr with e he
            exact hS e
          _ = (L + 1) + (edges i₀).card * (L + 1) ^ (q + 1) := by simp
          _ ≤ (L + 1) ^ (q + 1) + L * (L + 1) ^ (q + 1) :=
            Nat.add_le_add hpow (Nat.mul_le_mul_right _ (hedges i₀))
          _ = (L + 1) ^ (q + 1 + 1) := by rw [pow_succ]; ring
      · intro F hF
        by_cases hi₀ : Disjoint (edges i₀) F
        · exact ⟨i₀, Finset.subset_union_left, hi₀⟩
        · obtain ⟨e, hei, heF⟩ := Finset.not_disjoint_iff.mp hi₀
          have hcard : (F.erase e).card ≤ q := by
            rw [Finset.card_erase_of_mem heF]
            omega
          obtain ⟨i, hiS, hiF⟩ := havoidS ⟨e, hei⟩ (F.erase e) hcard
          refine ⟨i.val, ?_, ?_⟩
          · intro x hx
            apply Finset.mem_union_right
            exact Finset.mem_biUnion.mpr
              ⟨⟨e, hei⟩, Finset.mem_attach _ _, hiS hx⟩
          · apply Finset.disjoint_left.mpr
            intro a ha haF
            have hae : a ≠ e := by
              intro heq
              subst a
              exact i.property ha
            exact Finset.disjoint_left.mp hiF ha (Finset.mem_erase.mpr ⟨hae, haF⟩)

variable {V : Type u} {G : SimpleGraph V}

/-- Small bipartization witnesses force a transversal for all odd cycles of
length at most `L`. No finiteness assumption on the ambient graph is needed. -/
theorem short_odd_cycle_transversal {M : ℕ → ℕ}
    (h : SmallBipartizations G M) (L q : ℕ)
    (hsize : (L + 1) ^ (q + 1) ≤ M (q + 1)) :
    ∃ F : Finset (Sym2 V), (↑F : Set (Sym2 V)) ⊆ G.edgeSet ∧
      F.card ≤ q ∧ NoShortOddCycles (G.deleteEdges ↑F) L := by
  classical
  suffices hh : ∃ F : Finset (Sym2 V), F.card ≤ q ∧
      NoShortOddCycles (G.deleteEdges ↑F) L by
    obtain ⟨F, hF, hshort⟩ := hh
    refine ⟨F.filter (· ∈ G.edgeSet), ?_, (Finset.card_filter_le _ _).trans hF, ?_⟩
    · intro e he
      exact (Finset.mem_filter.mp he).2
    · have heq : G.deleteEdges (↑(F.filter (· ∈ G.edgeSet)) : Set (Sym2 V)) =
          G.deleteEdges ↑F := by
        ext x y
        simp only [deleteEdges_adj, Finset.mem_coe, Finset.mem_filter,
          mem_edgeSet]
        tauto
      simpa only [heq] using hshort
  by_contra hn
  let I := Σ x : V, {p : G.Walk x x // p.IsCycle ∧ Odd p.length ∧ p.length ≤ L}
  let edges (i : I) : Finset (Sym2 V) := i.2.val.edges.toFinset
  let verts (i : I) : Finset V := i.2.val.support.toFinset
  have hedges (i : I) : (edges i).card ≤ L := by
    exact (i.2.val.edges.toFinset_card_le.trans (by simpa using i.2.property.2.2))
  have hverts (i : I) : (verts i).card ≤ L + 1 := by
    exact i.2.val.support.toFinset_card_le.trans
      (by simpa using Nat.add_le_add_right i.2.property.2.2 1)
  have havoid (F : Finset (Sym2 V)) (hF : F.card ≤ q) :
      ∃ i : I, Disjoint (edges i) F := by
    have hb : ¬ NoShortOddCycles (G.deleteEdges ↑F) L :=
      fun hs => hn ⟨F, hF, hs⟩
    unfold NoShortOddCycles at hb
    push Not at hb
    obtain ⟨x, p, hp, ho, hl⟩ := hb
    let i : I := ⟨x, p.mapLe (G.deleteEdges_le ↑F),
      hp.mapLe (G.deleteEdges_le ↑F), by simpa using ho, by simpa using hl⟩
    refine ⟨i, Finset.disjoint_left.mpr ?_⟩
    intro e he heF
    have hep : e ∈ p.edges := by
      simpa only [edges, i, Walk.edges_mapLe_eq_edges, List.mem_toFinset] using he
    have heG := p.edges_subset_edgeSet hep
    rw [edgeSet_deleteEdges] at heG
    exact heG.2 heF
  obtain ⟨S, hS, hwitness⟩ := branching_certificate edges verts L q hedges hverts havoid
  let A : G.Subgraph := (⊤ : G.Subgraph).induce (↑S : Set V)
  have hAfinite : A.verts.Finite := S.finite_toSet
  have hAcard : A.verts.ncard ≤ M (q + 1) := by
    simpa only [A, Subgraph.induce_verts, Set.ncard_coe_finset] using hS.trans hsize
  obtain ⟨E, _hEA, hEfinite, hEbip, hEcard⟩ := h A (q + 1) (by omega) hAfinite hAcard
  have hEcard' : hEfinite.toFinset.card ≤ q := by
    rw [← Set.ncard_eq_toFinset_card E hEfinite]
    omega
  obtain ⟨i, hiS, hiE⟩ := hwitness hEfinite.toFinset hEcard'
  have hpE (e) (he : e ∈ i.2.val.edges) : e ∉ E := by
    intro heE
    exact Finset.disjoint_left.mp hiE (List.mem_toFinset.mpr he)
      (hEfinite.mem_toFinset.mpr heE)
  let p := i.2.val.toDeleteEdges E hpE
  have hpS : ∀ x ∈ p.support, x ∈ (↑S : Set V) := by
    intro x hx
    apply hiS
    simpa only [p, Walk.support_transfer, verts, List.mem_toFinset] using hx
  have hle : (G.deleteEdges E).induce (↑S : Set V) ≤ (A.deleteEdges E).coe := by
    intro x y hxy
    obtain ⟨hxyG, hxyE⟩ := deleteEdges_adj.mp hxy
    exact ⟨⟨x.property, y.property, hxyG⟩, hxyE⟩
  have hbip : ((G.deleteEdges E).induce (↑S : Set V)).IsBipartite :=
    Colorable.mono_left hle hEbip
  let w := p.induce (↑S : Set V) hpS
  have hlen : w.length = i.2.val.length := by
    have hmap := congrArg Walk.length (Walk.map_induce p hpS)
    calc
      w.length = p.length := (Walk.length_map _ _).symm.trans hmap
      _ = i.2.val.length := by simp [p, Walk.toDeleteEdges]
  have heven := (two_colorable_iff_forall_loop_even.mp hbip) _ w
  rw [hlen] at heven
  exact (Nat.not_even_iff_odd.mpr i.2.property.2.1) heven

/-- Removing a closed subwalk from a shortest odd closed walk shows that
its tail is a path. The removed part is even, so removal preserves oddness. -/
private lemma minimal_odd_closed_walk_isCycle {x : V} (p : G.Walk x x)
    (ho : Odd p.length)
    (hmin : ∀ (y : V) (r : G.Walk y y), Odd r.length → p.length ≤ r.length) :
    p.IsCycle := by
  classical
  cases p with
  | nil => simp at ho
  | cons h p =>
      have hp : p.IsPath := by
        apply Walk.isPath_iff_isSubwalk_imp_nil.mpr
        intro y c hc
        by_contra hcnil
        obtain ⟨a, b, hab⟩ := hc
        have hlen : (Walk.cons h p).length = a.length + c.length + b.length + 1 := by
          rw [hab]
          simp
        have hclt : c.length < (Walk.cons h p).length := by omega
        have hceven : Even c.length := Nat.not_odd_iff_even.mp (by
          intro hcodd
          exact (not_le_of_gt hclt) (hmin y c hcodd))
        let d := Walk.cons h (a.append b)
        have hdlen : d.length = a.length + b.length + 1 := by simp [d]
        have hdodd : Odd d.length := by
          rw [Nat.odd_iff] at ho ⊢
          rw [Nat.even_iff] at hceven
          omega
        have hcpos : 0 < c.length := Walk.not_nil_iff_lt_length.mp hcnil
        have hdmin := hmin _ d hdodd
        omega
      apply Walk.isCycle_iff_isPath_tail_and_le_length.mpr
      refine ⟨by simpa using hp, ?_⟩
      have hn1 : (Walk.cons h p).length ≠ 1 := by
        intro hl
        exact (Walk.adj_of_length_eq_one hl).ne rfl
      obtain ⟨k, hk⟩ := ho
      omega

/-- An odd closed walk guarantees an odd cycle of no greater length.
This argument preserves parity by minimality, rather than by cycle bypass. -/
theorem exists_odd_cycle_of_odd_closed_walk {x : V} (p : G.Walk x x)
    (hp : Odd p.length) :
    ∃ (y : V) (c : G.Walk y y), c.IsCycle ∧ Odd c.length ∧ c.length ≤ p.length := by
  classical
  have hex : ∃ n : ℕ, ∃ (y : V) (c : G.Walk y y), Odd c.length ∧ c.length = n :=
    ⟨p.length, x, p, hp, rfl⟩
  obtain ⟨y, c, hcodd, hclen⟩ := Nat.find_spec hex
  have hmin (z : V) (r : G.Walk z z) (hr : Odd r.length) : c.length ≤ r.length := by
    rw [hclen]
    exact Nat.find_min' hex ⟨z, r, hr, rfl⟩
  exact ⟨y, c, minimal_odd_closed_walk_isCycle c hcodd hmin, hcodd, hmin x p hp⟩

/-- In a finite graph, exclusion of odd cycles up to the number of vertices
already implies bipartiteness. -/
theorem isBipartite_of_noShortOddCycles [Fintype V]
    (h : NoShortOddCycles G (Fintype.card V)) : G.IsBipartite := by
  apply two_colorable_iff_forall_loop_even.mpr
  intro x p
  apply Nat.not_odd_iff_even.mp
  intro hp
  obtain ⟨y, c, hc, ho, _⟩ := exists_odd_cycle_of_odd_closed_walk p hp
  have hlong := h c hc ho
  have htail := hc.isPath_tail.length_lt
  have hlen := Walk.length_tail_add_one hc.not_nil
  omega

/-- The cutoff may be any bound at least the number of vertices. -/
theorem isBipartite_of_noShortOddCycles_of_card_le [Fintype V] {L : ℕ}
    (h : NoShortOddCycles G L) (hcard : Fintype.card V ≤ L) : G.IsBipartite :=
  isBipartite_of_noShortOddCycles (h.mono_cutoff hcard)

/-- The zero-deletion instance, useful for initializing the cycle cutoffs. -/
theorem SmallBipartizations.noShortOddCycles {M : ℕ → ℕ}
    (h : SmallBipartizations G M) (L : ℕ) (hsize : L + 1 ≤ M 1) :
    NoShortOddCycles G L := by
  obtain ⟨F, _, hF, hshort⟩ := short_odd_cycle_transversal h L 0 (by simpa using hsize)
  have hFempty : F = ∅ := Finset.card_eq_zero.mp (by omega)
  simpa only [hFempty, Finset.coe_empty, deleteEdges_empty] using hshort


end Erdos74Proof
