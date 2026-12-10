import Submission.Basic

/-!
# A small cover of the short odd closed walks

A failed cover produces a finite branching certificate. At each node we select an
odd closed walk avoiding the edges already used on that branch, and branch over
its edges. Every edge set bipartizing the vertices in the certificate must hit
that walk, and hence must continue down one of the branches using a new edge.
-/

open SimpleGraph

namespace E74

universe u
variable {V : Type u} {G : SimpleGraph V} {f : ℕ → ℕ}

/-- An odd closed walk supported on `s` must meet any edge set bipartizing `s`. -/
private lemma odd_walk_hits_bipartizing_set {v : V} (w : G.Walk v v)
    (hodd : ¬ Even w.length) {s : Finset V} {E : Finset (Sym2 V)}
    (hs : ∀ x ∈ w.support, x ∈ s)
    (hb : ((G.deleteEdges (E : Set (Sym2 V))).induce (s : Set V)).IsBipartite) :
    ∃ e ∈ w.edges, e ∈ E := by
  classical
  by_contra h
  push Not at h
  let w' := w.toDeleteEdges (E : Set (Sym2 V)) h
  have hs' : ∀ x ∈ w'.support, x ∈ (s : Set V) := by
    simpa only [w', Walk.support_transfer, Finset.mem_coe] using hs
  have heven := (two_colorable_iff_forall_loop_even.mp hb) _
    (w'.induce (s : Set V) hs')
  have hlen : (w'.induce (s : Set V) hs').length = w'.length := by
    calc
      (w'.induce (s : Set V) hs').length =
          ((w'.induce (s : Set V) hs').map (Embedding.induce _).toHom).length :=
        (Walk.length_map _ _).symm
      _ = w'.length :=
        congrArg (fun p : (G.deleteEdges (E : Set (Sym2 V))).Walk v v => p.length)
          (Walk.map_induce w' hs')
  apply hodd
  simpa only [hlen, w', Walk.length_transfer] using heven

/-- A failed cover supplies an odd closed walk in the original graph avoiding it. -/
private lemma exists_odd_walk_avoiding {L : ℕ} {D : Finset (Sym2 V)}
    (h : ¬ ShortEven (G.deleteEdges (D : Set (Sym2 V))) L) :
    ∃ (v : V) (w : G.Walk v v), w.length ≤ L ∧ ¬ Even w.length ∧
      ∀ e ∈ w.edges, e ∉ D := by
  classical
  obtain ⟨v, w, hlen, hodd⟩ :
      ∃ (v : V) (w : (G.deleteEdges (D : Set (Sym2 V))).Walk v v),
        w.length ≤ L ∧ ¬ Even w.length := by
    simpa only [ShortEven, not_forall, exists_prop] using h
  refine ⟨v, w.mapLe (G.deleteEdges_le (D : Set (Sym2 V))), ?_, ?_, ?_⟩
  · simpa using hlen
  · simpa using hodd
  · intro e he
    have he' : e ∈ w.edges := by simpa using he
    have hedge := w.edges_subset_edgeSet he'
    rw [edgeSet_deleteEdges] at hedge
    exact hedge.2

/-- A depth-`r + 1` branching certificate. Every edge set bipartizing the
certificate uses more than `r` edges outside the forbidden set `D`. -/
private lemma short_odd_branching_certificate [DecidableEq V] {L q : ℕ}
    (hno : ∀ D : Finset (Sym2 V), D.card ≤ q →
      ¬ ShortEven (G.deleteEdges (D : Set (Sym2 V))) L) (r : ℕ) :
    ∀ D : Finset (Sym2 V), D.card + r ≤ q →
      ∃ s : Finset V, s.card ≤ (L + 2) ^ (r + 2) ∧
        ∀ E : Finset (Sym2 V),
          ((G.deleteEdges (E : Set (Sym2 V))).induce (s : Set V)).IsBipartite →
          r < (E \ D).card := by
  classical
  induction r with
  | zero =>
      intro D hD
      obtain ⟨v, w, hlen, hodd, havoid⟩ :=
        exists_odd_walk_avoiding (hno D (by omega))
      refine ⟨w.support.toFinset, ?_, ?_⟩
      · calc
          w.support.toFinset.card ≤ w.support.length := w.support.toFinset_card_le
          _ = w.length + 1 := w.length_support
          _ ≤ L + 1 := Nat.add_le_add_right hlen 1
          _ ≤ L + 2 := by omega
          _ ≤ (L + 2) ^ (0 + 2) := le_self_pow (by omega) (by omega)
      · intro E hb
        obtain ⟨e, he, heE⟩ := odd_walk_hits_bipartizing_set w hodd
          (fun x hx => List.mem_toFinset.mpr hx) hb
        exact Finset.card_pos.mpr ⟨e, Finset.mem_sdiff.mpr ⟨heE, havoid e he⟩⟩
  | succ r ih =>
      intro D hD
      obtain ⟨v, w, hlen, hodd, havoid⟩ :=
        exists_odd_walk_avoiding (hno D (by omega))
      have hsupport : w.support.toFinset.card ≤ L + 1 :=
        w.support.toFinset_card_le.trans (by
          simpa only [Walk.length_support] using Nat.add_le_add_right hlen 1)
      have hedges : w.edges.toFinset.card ≤ L :=
        w.edges.toFinset_card_le.trans (by simpa only [Walk.length_edges] using hlen)
      have hchildren : ∀ e : w.edges.toFinset,
          ∃ s : Finset V, s.card ≤ (L + 2) ^ (r + 2) ∧
            ∀ E : Finset (Sym2 V),
              ((G.deleteEdges (E : Set (Sym2 V))).induce (s : Set V)).IsBipartite →
              r < (E \ insert e.val D).card := by
        intro e
        apply ih (insert e.val D)
        have heD := havoid e.val (List.mem_toFinset.mp e.property)
        rw [Finset.card_insert_of_notMem heD]
        omega
      choose S hScard hS using hchildren
      let s : Finset V := w.support.toFinset ∪ Finset.univ.biUnion S
      refine ⟨s, ?_, ?_⟩
      · calc
          s.card ≤ w.support.toFinset.card + (Finset.univ.biUnion S).card :=
            Finset.card_union_le _ _
          _ ≤ (L + 1) + ∑ e : w.edges.toFinset, (S e).card :=
            Nat.add_le_add hsupport Finset.card_biUnion_le
          _ ≤ (L + 1) + ∑ _e : w.edges.toFinset, (L + 2) ^ (r + 2) := by
            exact Nat.add_le_add_left (Finset.sum_le_sum fun e _ => hScard e) _
          _ = (L + 1) + w.edges.toFinset.card * (L + 2) ^ (r + 2) := by simp
          _ ≤ (L + 1) + L * (L + 2) ^ (r + 2) := by
            exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hedges) _
          _ ≤ (L + 2) ^ (r + 1 + 2) := by
            have hpow : L + 2 ≤ (L + 2) ^ (r + 2) :=
              le_self_pow (by omega) (by omega)
            rw [show r + 1 + 2 = (r + 2) + 1 by omega, pow_succ (L + 2) (r + 2)]
            nlinarith
      · intro E hb
        have hs : ∀ x ∈ w.support, x ∈ s := by
          intro x hx
          exact Finset.mem_union_left _ (List.mem_toFinset.mpr hx)
        obtain ⟨e, he, heE⟩ := odd_walk_hits_bipartizing_set w hodd hs hb
        let e' : w.edges.toFinset := ⟨e, List.mem_toFinset.mpr he⟩
        have hsub : (S e' : Set V) ⊆ (s : Set V) := by
          intro x hx
          exact Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨e', Finset.mem_univ _, hx⟩)
        have hbchild :
            ((G.deleteEdges (E : Set (Sym2 V))).induce (S e' : Set V)).IsBipartite :=
          Colorable.of_hom ((G.deleteEdges (E : Set (Sym2 V))).induceHomOfLE hsub).toHom hb
        have hr := hS e' E hbchild
        have heD := havoid e he
        have hcard := Finset.card_erase_add_one (Finset.mem_sdiff.mpr ⟨heE, heD⟩)
        rw [Finset.sdiff_insert] at hr
        change r < ((E \ D).erase e).card at hr
        omega

/-- A hereditary edge-deletion budget yields a cover of all short odd closed walks.
Only values of the budget up to `(L + 2) ^ (q + 2)` are needed. -/
lemma small_cover_of_budget (hb : CutBudget G f) (L q : ℕ)
    (hf : ∀ n ≤ (L + 2) ^ (q + 2), f n ≤ q) :
    ∃ F : Finset (Sym2 V), F.card ≤ q ∧
      ShortEven (G.deleteEdges (F : Set (Sym2 V))) L := by
  classical
  by_contra h
  have hno : ∀ D : Finset (Sym2 V), D.card ≤ q →
      ¬ ShortEven (G.deleteEdges (D : Set (Sym2 V))) L := by
    simpa only [not_exists, not_and] using h
  obtain ⟨s, hs, hcert⟩ := short_odd_branching_certificate hno q ∅ (by simp)
  obtain ⟨E, hE, hbip⟩ := hb s
  have hlt : q < E.card := by simpa using hcert E hbip
  exact (not_lt_of_ge (hE.trans (hf s.card hs))) hlt

end E74
