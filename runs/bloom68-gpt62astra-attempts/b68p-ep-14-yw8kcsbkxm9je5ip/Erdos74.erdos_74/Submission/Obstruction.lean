import Submission.LayerColoring

/-!
# A slow budget for bipartizing finite subgraphs

If every short odd walk has at most `r` edges, failure of a `k`-edge transversal
is witnessed by at most `treeSize r k` such walks. Their edges span at most
`2 * r * treeSize r k` vertices. We choose the budget so that subgraphs up to
that size (for `r = walkBound k`) can always be made bipartite by `k` deletions.
Thus the transversals exist at every scale, giving a four-coloring.
-/

open Filter SimpleGraph Finset

namespace Erdos74.Obstruction

universe u
variable {α : Type*} {V : Type u}

/-- A family of finite sets has a transversal of size at most k. -/
def Coverable (F : Set (Finset α)) (k : ℕ) :=
  ∃ t : Finset α, t.card ≤ k ∧ ∀ a ∈ F, ∃ z ∈ a, z ∈ t

/-- Upper bound on the number of sets in a certificate. -/
def treeSize (r : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => 1 + r * treeSize r k

/-- Bounded-rank transversal obstruction has a small subfamily which is still an obstruction. -/
theorem obstructingSubfamily (F : Set (Finset α)) (r k : ℕ)
    (hRank : ∀ a ∈ F, a.card ≤ r) (hBad : ¬ Coverable F k) :
    ∃ T : Finset (Finset α), (T : Set (Finset α)) ⊆ F ∧ T.card ≤ treeSize r k ∧
      ¬ Coverable (T : Set (Finset α)) k := by
  classical
  have hnF : F.Nonempty := by
    by_contra he
    exact hBad ⟨∅, by simp, by simp [Set.not_nonempty_iff_eq_empty.mp he]⟩
  obtain ⟨a, ha⟩ := hnF
  induction k generalizing F a with
  | zero =>
    refine ⟨{a}, by simpa, by simp [treeSize], ?_⟩
    rintro ⟨t, ht, hh⟩
    obtain ⟨z, _, hz⟩ := hh a (by simp)
    simp [Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero ht)] at hz
  | succ k ih =>
    -- A transversal must choose some element of `a`. In that branch, the remaining
    -- budget must hit all sets avoiding the chosen element.
    let F' (z : α) := {b ∈ F | z ∉ b}
    have hh (z : α) : ¬ Coverable (F' z) k := by
      rintro ⟨t, ht, hc⟩
      apply hBad
      refine ⟨insert z t, (card_insert_le ..).trans (Nat.succ_le_succ ht), ?_⟩
      intro b hb
      by_cases hz : z ∈ b
      · exact ⟨z, hz, mem_insert_self ..⟩
      · obtain ⟨x, hxb, hxt⟩ := hc b ⟨hb, hz⟩
        exact ⟨x, hxb, mem_insert_of_mem hxt⟩
    have subs (z : α) : ∃ B : Finset (Finset α), (B : Set (Finset α)) ⊆ F' z ∧
      B.card ≤ treeSize r k ∧ ¬ Coverable (B : Set (Finset α)) k := by
      have hne : (F' z).Nonempty := by
        by_contra he
        exact hh z ⟨∅, by simp, by simp [Set.not_nonempty_iff_eq_empty.mp he]⟩
      obtain ⟨b, hb⟩ := hne
      exact ih (F' z) (fun x hx ↦ hRank x hx.1) (hh z) b hb
    choose C hC1 hC2 hC3 using subs
    let U := insert a (a.biUnion C)
    refine ⟨U, ?_, ?_, ?_⟩
    · intro b hb
      rcases Finset.mem_insert.mp hb with h | h
      · exact h ▸ ha
      · obtain ⟨z, _, hz⟩ := mem_biUnion.mp h
        exact (hC1 _ hz).1
    · calc
        U.card ≤ (a.biUnion C).card + 1 := card_insert_le ..
        _ ≤ (∑ z ∈ a, (C z).card) + 1 := Nat.add_le_add_right card_biUnion_le _
        _ ≤ (∑ _z ∈ a, treeSize r k) + 1 := by gcongr with z; exact hC2 _
        _ ≤ treeSize r (k + 1) := by simp [treeSize, Nat.add_comm 1, Nat.mul_le_mul_right _ (hRank _ ha)]
    · rintro ⟨t, ht, hcov⟩
      obtain ⟨z, hza, hzt⟩ := hcov a (by simp [U])
      apply hC3 z
      refine ⟨t.erase z, ?_, ?_⟩
      · rw [card_erase_of_mem hzt]; omega
      · intro b hb
        obtain ⟨x, hxb, hxt⟩ := hcov b (mem_insert_of_mem <| mem_biUnion.mpr ⟨z, hza, hb⟩)
        exact ⟨x, hxb, mem_erase.mpr ⟨fun hx ↦ (hC1 z hb).2 (hx ▸ hxb), hxt⟩⟩

private lemma choose_bound (M : ℕ → ℕ) (n : ℕ) : ∃ i : ℕ, n ≤ max (M i) i :=
  ⟨n, le_max_right ..⟩

/-- An unbounded budget which is at most `i` on sizes up to `M i`. -/
noncomputable def slow (M : ℕ → ℕ) (n : ℕ) : ℕ := Nat.find (choose_bound M n)

theorem slow_le_of_le {M : ℕ → ℕ} {n i : ℕ} (h : n ≤ M i) : slow M n ≤ i :=
  Nat.find_min' (choose_bound M n) (h.trans (le_max_left ..))

theorem tendsto_slow (M : ℕ → ℕ) : Tendsto (slow M) atTop atTop := by
  refine tendsto_atTop.2 fun k ↦ ?_
  let bound := (Finset.range k).sup (fun j ↦ max (M j) j)
  filter_upwards [eventually_ge_atTop (bound + 1)] with n hn
  by_contra! h
  have h1 : n ≤ max (M (slow M n)) (slow M n) := Nat.find_spec (choose_bound M n)
  have h2 : max (M (slow M n)) (slow M n) ≤ bound := Finset.le_sup (f := fun j ↦ max (M j) j) (Finset.mem_range.mpr h)
  omega

/-- Local deletion budget, expressed directly in terms of finite-subgraph witnesses. -/
def HasDeletionBound (G : SimpleGraph V) (f : ℕ → ℕ) : Prop :=
  ∀ A : G.Subgraph, A.verts.Finite → ∃ E : Set (Sym2 V),
    E ⊆ A.edgeSet ∧ E.ncard ≤ f A.verts.ncard ∧ (A.deleteEdges E).coe.IsBipartite

/-- Maximum size of the finite certificate tested at stage `k`. -/
def certificateBound (k : ℕ) : ℕ := treeSize (walkBound k) k * walkBound k * 2

noncomputable def shortOddEdgeSets (G : SimpleGraph V) (r : ℕ) : Set (Finset (Sym2 V)) := by
  classical exact {P | ∃ z, ∃ w : G.Walk z z, ¬ Even w.length ∧ w.length ≤ r ∧ w.edges.toFinset = P}

private lemma spanning_bip {G : SimpleGraph V} (A : G.Subgraph) (h : A.coe.IsBipartite) :
    A.spanningCoe.Colorable 2 := by
  classical
  obtain ⟨c⟩ := h
  refine ⟨Coloring.mk (fun x ↦ if hx : x ∈ A.verts then c ⟨x, hx⟩ else 0) ?_⟩
  intro x y hxy
  have ha : A.Adj x y := hxy
  simp only [dif_pos (A.edge_vert ha), dif_pos (A.edge_vert ha.symm)]
  exact c.valid ha

private lemma finite_edges {G : SimpleGraph V} (A : G.Subgraph) (hf : A.verts.Finite) : A.edgeSet.Finite := by
  let _ := hf.fintype
  rw [← A.image_coe_edgeSet_coe]
  exact (Set.toFinite _).image _

private lemma transversal {G : SimpleGraph V} (h : HasDeletionBound G (slow certificateBound)) (k : ℕ) :
    Coverable (shortOddEdgeSets G (walkBound k)) k := by
  classical
  by_contra hbad
  have hr (e) (h : e ∈ shortOddEdgeSets G (walkBound k)) : e.card ≤ walkBound k := by
    obtain ⟨z, w, _, hh, rfl⟩ := h
    exact (List.toFinset_card_le w.edges).trans ((w.length_edges).le.trans hh)
  obtain ⟨T, hT, ht, hbadT⟩ := obstructingSubfamily _ _ _ hr hbad
  let U := T.biUnion id
  let S := ends U
  have hU : U.card ≤ T.card * walkBound k := by
    calc
      U.card ≤ ∑ p ∈ T, p.card := card_biUnion_le
      _ ≤ ∑ p ∈ T, walkBound k := sum_le_sum fun p hp ↦ hr _ (hT hp)
      _ = _ := by simp
  have hsize : S.card ≤ certificateBound k := (ends_card U).trans <| Nat.mul_le_mul_right _ <| hU.trans <| Nat.mul_le_mul_right _ ht
  -- On the vertices of the certificate, a bipartizing deletion set must hit each walk.
  let A := (⊤ : G.Subgraph).induce (↑S : Set V)
  have hAc : A.verts.ncard = S.card := Set.ncard_coe_finset _
  obtain ⟨E, hE, hnum, hbip⟩ := h A S.finite_toSet
  rw [hAc] at hnum
  have hEF : E.Finite := (finite_edges A S.finite_toSet).subset hE
  apply hbadT
  refine ⟨hEF.toFinset, ?_, ?_⟩
  · rw [← Set.ncard_eq_toFinset_card E hEF]; exact hnum.trans (slow_le_of_le hsize)
  · intro P hP
    have hP' : P ∈ T := hP
    obtain ⟨z, w, ho, _, rfl⟩ := hT hP'
    by_contra! hmiss
    have hinc (e) (he : e ∈ w.edges) : e ∈ U := mem_biUnion.2 ⟨_, hP', List.mem_toFinset.mpr he⟩
    have hnot (e) (he : e ∈ w.edges) : e ∉ E := fun hh ↦ hmiss e (List.mem_toFinset.mpr he) (hEF.mem_toFinset.2 hh)
    have hmem (e) (he : e ∈ w.edges) : e ∈ (A.deleteEdges E).spanningCoe.edgeSet := by
      induction e using Sym2.inductionOn with
      | _ x y =>
        exact (show (A.deleteEdges E).Adj x y from
          ⟨⟨end_mem (hinc _ he) (Sym2.mem_mk_left ..), end_mem (hinc _ he) (Sym2.mem_mk_right ..), w.adj_of_mem_edges he⟩, hnot _ he⟩)
    have hh := two_colorable_iff_forall_loop_even.1 (spanning_bip _ hbip) z (w.transfer _ hmem)
    exact ho (by simpa only [Walk.length_transfer] using hh)

/-- At each scale a small deletion set eliminates all short odd closed walks, globally. -/
theorem cuts_of_profile {G : SimpleGraph V} (h : HasDeletionBound G (slow certificateBound)) :
    ∀ k, ∃ F : Finset (Sym2 V), F.card ≤ k ∧ ShortEven (G.deleteEdges F) (walkBound k) := by
  classical
  intro k
  obtain ⟨F, hF, hcut⟩ := transversal h k
  refine ⟨F, hF, ?_⟩
  intro z w hl
  by_contra ho
  let w' := w.mapLe (G.deleteEdges_le F)
  have heq : w'.edges = w.edges := w.edges_mapLe_eq_edges _
  have hlen : w'.length = w.length := w.length_mapLe _
  have hloop : w'.edges.toFinset ∈ shortOddEdgeSets G (walkBound k) := ⟨z, w', hlen ▸ ho, hlen ▸ hl, rfl⟩
  obtain ⟨e, he, hfe⟩ := hcut _ hloop
  have hh := w.edges_subset_edgeSet (heq ▸ List.mem_toFinset.mp he)
  rw [edgeSet_deleteEdges] at hh
  exact hh.2 hfe

theorem fourColorable_of_localBound (G : SimpleGraph V) (h : HasDeletionBound G (slow certificateBound)) :
    G.Colorable 4 := by
  choose F hF hn using cuts_of_profile h
  exact fourColorable_of_cuts G F hF hn

end Erdos74.Obstruction
