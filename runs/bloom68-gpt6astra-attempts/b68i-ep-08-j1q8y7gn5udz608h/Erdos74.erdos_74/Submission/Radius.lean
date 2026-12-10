import Submission.Basic
import Submission.Cuts

/-!
# Bounded-radius cut witnesses

A graph rooted at at most `p` vertices by walks of length at most `h` has a
small obstruction to every prescribed cut budget. For each Boolean assignment
to the roots, two root walks and one edge witness a failure of its propagated
coloring. Their union is a sparse nonbipartite certificate. After edge deletion,
truncating the walks adds at most two roots per deleted edge. A finite branching
certificate then forces `k` errors, and its endpoints give the induced witness
in `radius_witness`.

No spanning forest, odd-cycle extraction, or exact cut-number minimization is
needed. The resulting explicit bound is `radiusBound p h k`.
-/

namespace Erdos74Finite

open SimpleGraph Finset

universe u
variable {V : Type u}

/-- The vertices incident to a finite set of unordered pairs. -/
def endpoints [DecidableEq V] (D : Finset (Sym2 V)) : Finset V :=
  D.biUnion Sym2.toFinset

lemma card_endpoints [DecidableEq V] (D : Finset (Sym2 V)) :
    (endpoints D).card ≤ 2 * D.card :=
  card_edge_endpoints_le D

/-- Stop at the first deleted edge; its first endpoint becomes a new root. -/
lemma truncate [DecidableEq V] {G : SimpleGraph V} {u r : V}
    (w : G.Walk u r) (D : Finset (Sym2 V)) :
    ∃ r', (r' = r ∨ r' ∈ endpoints D) ∧
      ∃ w' : (G.deleteEdges (D : Set (Sym2 V))).Walk u r', w'.length ≤ w.length := by
  induction w with
  | nil => exact ⟨_, Or.inl rfl, .nil, le_rfl⟩
  | @cons u v r huv w ih =>
    by_cases he : s(u, v) ∈ D
    · refine ⟨u, Or.inr ?_, .nil, by simp⟩
      exact Finset.mem_biUnion.mpr ⟨s(u, v), he, by simp⟩
    · obtain ⟨r', hr', w', hw'⟩ := ih
      refine ⟨r', hr', .cons (SimpleGraph.deleteEdges_adj.mpr ⟨huv, he⟩) w', ?_⟩
      simpa only [Walk.length_cons] using Nat.succ_le_succ hw'

/-- Edge deletion preserves the walk-height bound after adjoining its endpoints. -/
lemma rooted_delete [DecidableEq V] {G : SimpleGraph V} {S : Finset V} {h : ℕ}
    (hroot : Rooted G S h) (D : Finset (Sym2 V)) :
    Rooted (G.deleteEdges D) (S ∪ endpoints D) h := by
  intro v
  obtain ⟨r, hr, w, hw⟩ := hroot v
  obtain ⟨r', hr', w', hw'⟩ := truncate w D
  refine ⟨r', ?_, w', hw'.trans hw⟩
  rcases hr' with rfl | hr'
  · exact Finset.mem_union_left _ hr
  · exact Finset.mem_union_right _ hr'

lemma rootedBy_delete [DecidableEq V] {G : SimpleGraph V} {p h : ℕ}
    (hroot : RootedBy G p h) (D : Finset (Sym2 V)) :
    RootedBy (G.deleteEdges D) (p + 2 * D.card) h := by
  obtain ⟨S, hS, hroot⟩ := hroot
  refine ⟨S ∪ endpoints D, ?_, rooted_delete hroot D⟩
  exact (Finset.card_union_le _ _).trans (Nat.add_le_add hS (card_endpoints D))

/-- Propagation of a Boolean color through `n` proper edges. -/
def flip : ℕ → Bool → Bool
  | 0, b => b
  | n + 1, b => !(flip n b)

lemma propagate {G : SimpleGraph V} {u r : V} (w : G.Walk u r) (c : V → Bool)
    (hc : ∀ x y, s(x, y) ∈ w.edges → c x ≠ c y) :
    c u = flip w.length (c r) := by
  induction w with
  | nil => rfl
  | @cons u v r huv w ih =>
    have huv' : c u ≠ c v := hc u v (by simp)
    have ht : c v = flip w.length (c r) := ih fun x y hxy => hc x y (by simp [hxy])
    have hn : c u = !(c v) := by cases hu : c u <;> cases hv : c v <;> simp_all
    simpa only [Walk.length_cons, flip] using hn.trans (congrArg Bool.not ht)

lemma walk_edges_card [DecidableEq V] {G : SimpleGraph V} {u v : V} (w : G.Walk u v) :
    w.edges.toFinset.card ≤ w.length :=
  (List.toFinset_card_le w.edges).trans_eq w.length_edges

/-- Enumerate all root assignments, retaining two root walks and a bad edge for each.
The ambient vertex type need not be finite for this sparse obstruction. -/
lemma rooted_sparse_obstruction {G : SimpleGraph V} {S : Finset V} {h : ℕ}
    (hroot : Rooted G S h) (hnot : ¬G.IsBipartite) :
    ∃ O : Finset (Sym2 V), (↑O : Set (Sym2 V)) ⊆ G.edgeSet ∧
      O.card ≤ (2 * h + 1) * 2 ^ S.card ∧
      ∀ c : V → Bool, ∃ e ∈ O, (e.map c).IsDiag := by
  classical
  choose r hr w hw using hroot
  let d : (S → Bool) → V → Bool := fun a v => flip (w v).length (a ⟨r v, hr v⟩)
  have bad : ∀ a : S → Bool, ∃ u v, G.Adj u v ∧ d a u = d a v := by
    intro a
    by_contra! hn
    apply hnot
    let color : G.Coloring Bool := Coloring.mk (d a) (fun huv => hn _ _ huv)
    simpa using color.colorable
  choose u v hadj heq using bad
  let F : (S → Bool) → Finset (Sym2 V) := fun a =>
    insert s(u a, v a) ((w (u a)).edges.toFinset ∪ (w (v a)).edges.toFinset)
  have hF : ∀ a, (↑(F a) : Set (Sym2 V)) ⊆ G.edgeSet := by
    intro a e he
    rcases Finset.mem_insert.mp he with rfl | he
    · exact hadj a
    · rcases Finset.mem_union.mp he with he | he
      · exact (w (u a)).edges_subset_edgeSet (List.mem_toFinset.mp he)
      · exact (w (v a)).edges_subset_edgeSet (List.mem_toFinset.mp he)
  have hcard : ∀ a, (F a).card ≤ 2 * h + 1 := by
    intro a
    calc
      (F a).card ≤ ((w (u a)).edges.toFinset ∪ (w (v a)).edges.toFinset).card + 1 :=
        Finset.card_insert_le _ _
      _ ≤ (w (u a)).edges.toFinset.card + (w (v a)).edges.toFinset.card + 1 :=
        Nat.add_le_add_right (Finset.card_union_le _ _) 1
      _ ≤ h + h + 1 := Nat.add_le_add_right
        (Nat.add_le_add ((walk_edges_card _).trans (hw _))
          ((walk_edges_card _).trans (hw _))) 1
      _ = 2 * h + 1 := by omega
  let O := Finset.univ.biUnion F
  have hmem (a : S → Bool) {e : Sym2 V} (he : e ∈ F a) : e ∈ O :=
    Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, he⟩
  refine ⟨O, ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨a, _, he⟩ := Finset.mem_biUnion.mp he
    exact hF a he
  · calc
      O.card ≤ ∑ a : S → Bool, (F a).card := Finset.card_biUnion_le
      _ ≤ ∑ _a : S → Bool, (2 * h + 1) := Finset.sum_le_sum fun a _ => hcard a
      _ = (2 * h + 1) * 2 ^ S.card := by simp [Nat.mul_comm]
  · intro c
    by_contra! hn
    let a : S → Bool := fun r => c r
    have proper (x y : V) (hxy : s(x, y) ∈ O) : c x ≠ c y := by
      simpa using hn s(x, y) hxy
    have hleft : c (u a) = d a (u a) := by
      apply propagate (w (u a)) c
      intro x y hxy
      exact proper x y (hmem a (Finset.mem_insert_of_mem
        (Finset.mem_union_left _ (List.mem_toFinset.mpr hxy))))
    have hright : c (v a) = d a (v a) := by
      apply propagate (w (v a)) c
      intro x y hxy
      exact proper x y (hmem a (Finset.mem_insert_of_mem
        (Finset.mem_union_right _ (List.mem_toFinset.mpr hxy))))
    exact proper (u a) (v a) (hmem a (Finset.mem_insert_self _ _))
      (hleft.trans ((heq a).trans hright.symm))

lemma rootedBy_sparse_obstruction {G : SimpleGraph V} {p h : ℕ}
    (hroot : RootedBy G p h) (hnot : ¬G.IsBipartite) :
    ∃ O : Finset (Sym2 V), (↑O : Set (Sym2 V)) ⊆ G.edgeSet ∧
      O.card ≤ (2 * h + 1) * 2 ^ p ∧
      ∀ c : V → Bool, ∃ e ∈ O, (e.map c).IsDiag := by
  obtain ⟨S, hS, hroot⟩ := hroot
  obtain ⟨O, hO, hcard, hbad⟩ := rooted_sparse_obstruction hroot hnot
  exact ⟨O, hO, hcard.trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hS)), hbad⟩

/-- The edge bound for a branching certificate with branching factor `m` and depth `n`. -/
def treeEdges (m : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => m * (1 + treeEdges m n)

lemma treeEdges_eq (m n : ℕ) :
    treeEdges m n = m * ∑ i ∈ Finset.range n, m ^ i := by
  induction n with
  | zero => simp [treeEdges]
  | succ n ih =>
    rw [treeEdges, ih, Finset.sum_range_succ']
    simp only [pow_succ, pow_zero, ← Finset.sum_mul]
    ring

/-- A bad root constraint, together with a child certificate avoiding that constraint,
forces one more error. -/
lemma csp_amplify {A C : Type*} [DecidableEq A] (bad : C → A → Prop)
    [∀ c, DecidablePred (bad c)]
    (O : Finset A) (child : O → Finset A) (n : ℕ)
    (root : ∀ c, ∃ e ∈ O, bad c e)
    (fresh : ∀ e : O, e.val ∉ child e)
    (ih : ∀ (e : O) c, n ≤ ((child e).filter (bad c)).card) :
    ∀ c, n + 1 ≤ ((O ∪ O.attach.biUnion child).filter (bad c)).card := by
  classical
  intro c
  obtain ⟨e, he, hbad⟩ := root c
  let e' : O := ⟨e, he⟩
  have hnmem : e ∉ (child e').filter (bad c) := fun h => fresh e' (Finset.mem_filter.mp h).1
  have hsub : insert e ((child e').filter (bad c)) ⊆
      (O ∪ O.attach.biUnion child).filter (bad c) := by
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _ he, hbad⟩
    · obtain ⟨ha, hba⟩ := Finset.mem_filter.mp ha
      exact Finset.mem_filter.mpr ⟨Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨e', by simp, ha⟩), hba⟩
  calc
    n + 1 ≤ ((child e').filter (bad c)).card + 1 := Nat.add_le_add_right (ih e' c) 1
    _ = (insert e ((child e').filter (bad c))).card := (Finset.card_insert_of_notMem hnmem).symm
    _ ≤ _ := Finset.card_le_card hsub

/-- Generic finite constraint recursion, starting after the constraints `D` were deleted. -/
lemma finite_CSP_depth {A C : Type*} [DecidableEq A] (bad : C → A → Prop)
    [∀ c, DecidablePred (bad c)] (E : Finset A) (m k : ℕ)
    (oracle : ∀ D : Finset A, D.card < k →
      ∃ O : Finset A, O ⊆ E \ D ∧ O.card ≤ m ∧ ∀ c, ∃ e ∈ O, bad c e)
    (r : ℕ) : ∀ D : Finset A, D.card + r ≤ k →
      ∃ F : Finset A, F ⊆ E \ D ∧ F.card ≤ treeEdges m r ∧
        ∀ c, r ≤ (F.filter (bad c)).card := by
  classical
  induction r with
  | zero =>
    intro D hD
    exact ⟨∅, by simp, by simp [treeEdges], by simp⟩
  | succ r ih =>
    intro D hD
    obtain ⟨O, hO, hOm, root⟩ := oracle D (by omega)
    have hch : ∀ e : O, ∃ F : Finset A,
        F ⊆ E \ insert e.val D ∧ F.card ≤ treeEdges m r ∧
        ∀ c, r ≤ (F.filter (bad c)).card := by
      intro e
      apply ih
      have hh := Finset.card_insert_le e.val D
      omega
    choose child hsub hcard hbad using hch
    refine ⟨O ∪ O.attach.biUnion child, ?_, ?_, ?_⟩
    · intro a ha
      rcases Finset.mem_union.mp ha with ha | ha
      · exact hO ha
      · obtain ⟨e, he, ha⟩ := Finset.mem_biUnion.mp ha
        obtain ⟨haE, haD⟩ := Finset.mem_sdiff.mp (hsub e ha)
        exact Finset.mem_sdiff.mpr ⟨haE, fun hd => haD (Finset.mem_insert_of_mem hd)⟩
    · calc
        (O ∪ O.attach.biUnion child).card ≤ O.card + (O.attach.biUnion child).card :=
          Finset.card_union_le _ _
        _ ≤ O.card + ∑ e ∈ O.attach, (child e).card :=
          Nat.add_le_add_left Finset.card_biUnion_le _
        _ ≤ O.card + ∑ _e ∈ O.attach, treeEdges m r := by
          apply Nat.add_le_add_left
          exact Finset.sum_le_sum fun e _ => hcard e
        _ = O.card * (1 + treeEdges m r) := by simp [Nat.mul_add]
        _ ≤ m * (1 + treeEdges m r) := Nat.mul_le_mul_right _ hOm
        _ = treeEdges m (r + 1) := rfl
    · apply csp_amplify bad O child r root ?_ hbad
      intro e he
      have hh := (Finset.mem_sdiff.mp (hsub e he)).2
      exact hh (by simp)

/-- Small certificates for at least `k` errors from small one-error oracles after
any fewer than `k` constraint deletions. -/
lemma finite_CSP {A C : Type*} [DecidableEq A] (bad : C → A → Prop)
    [∀ c, DecidablePred (bad c)] (E : Finset A) (m k : ℕ)
    (oracle : ∀ D : Finset A, D.card < k →
      ∃ O : Finset A, O ⊆ E \ D ∧ O.card ≤ m ∧ ∀ c, ∃ e ∈ O, bad c e) :
    ∃ F : Finset A, F ⊆ E ∧ F.card ≤ treeEdges m k ∧
      ∀ c, k ≤ (F.filter (bad c)).card := by
  simpa using finite_CSP_depth bad E m k oracle k ∅ (by simp)

/-- A bounded edge certificate forcing at least `k` monochromatic edges. -/
lemma radius_edge_certificate [Finite V] (G : SimpleGraph V) {p h k : ℕ}
    (hroot : RootedBy G p h) (hnot : ¬Cuts G (k - 1)) :
    ∃ F : Finset (Sym2 V), (↑F : Set (Sym2 V)) ⊆ G.edgeSet ∧
      F.card ≤ treeEdges ((2 * h + 1) * 2 ^ (p + 2 * (k - 1))) k ∧
      ∀ c : V → Bool, k ≤ (F.filter fun e => (e.map c).IsDiag).card := by
  classical
  let : Fintype V := Fintype.ofFinite V
  let m := (2 * h + 1) * 2 ^ (p + 2 * (k - 1))
  have oracle : ∀ D : Finset (Sym2 V), D.card < k →
      ∃ O : Finset (Sym2 V), O ⊆ G.edgeFinset \ D ∧ O.card ≤ m ∧
        ∀ c : V → Bool, ∃ e ∈ O, (e.map c).IsDiag := by
    intro D hD
    have hnonbip : ¬(G.deleteEdges D).IsBipartite := by
      intro hbip
      have hc := cuts_delete_lift G D 0 ((cuts_zero_iff _).mpr hbip)
      apply hnot
      apply cuts_mono hc
      omega
    obtain ⟨O, hO, hcard, hbad⟩ :=
      rootedBy_sparse_obstruction (rootedBy_delete hroot D) hnonbip
    refine ⟨O, ?_, ?_, hbad⟩
    · intro e he
      have hh := hO he
      rw [SimpleGraph.edgeSet_deleteEdges] at hh
      exact Finset.mem_sdiff.mpr ⟨SimpleGraph.mem_edgeFinset.mpr hh.1, hh.2⟩
    · apply hcard.trans
      apply Nat.mul_le_mul_left
      apply Nat.pow_le_pow_right (by decide)
      omega
  obtain ⟨F, hF, hcard, hbad⟩ :=
    finite_CSP (fun (c : V → Bool) (e : Sym2 V) => (e.map c).IsDiag)
      G.edgeFinset m k oracle
  exact ⟨F, fun e he => SimpleGraph.mem_edgeFinset.mp (hF he), hcard, hbad⟩

/-- Explicit vertex bound for a bounded-radius cut obstruction. -/
def radiusBound (p h k : ℕ) : ℕ :=
  2 * treeEdges ((2 * h + 1) * 2 ^ (p + 2 * (k - 1))) k

/-- A finite rooted graph with no cut of budget `k - 1` has an induced witness
on at most `radiusBound p h k` vertices with the same obstruction. -/
theorem radius_witness [Finite V] (G : SimpleGraph V) {p h k : ℕ}
    (hk : 1 ≤ k) (hroot : RootedBy G p h) (hnot : ¬Cuts G (k - 1)) :
    ∃ T : Finset V, T.card ≤ radiusBound p h k ∧
      ¬Cuts (G.induce (↑T : Set V)) (k - 1) := by
  classical
  obtain ⟨F, hF, hcard, hbad⟩ := radius_edge_certificate G hroot hnot
  refine ⟨endpoints F, ?_, ?_⟩
  · exact (card_endpoints F).trans (Nat.mul_le_mul_left 2 hcard)
  · exact not_cuts_induce_endpoints G F hF hbad hk

end Erdos74Finite
