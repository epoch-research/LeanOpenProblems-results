import FormalConjecturesUtil

/-! # A finite witness tree for missing all short odd-walk transversals -/

namespace Erdos74.Disproof
open SimpleGraph Filter

/-- Vertex budget in a transversal-search tree for short odd closed walks. Each
node adds one support of size at most `L+1`, and branches once for each edge
of the chosen walk. -/
def treeBudget (L : ℕ) : ℕ → ℕ
  | 0 => L + 1
  | k+1 => L + 1 + L * treeBudget L k

private theorem witness_of_no_hit {P α V : Type*} (σ : P → Finset α) (τ : P → Finset V)
    (W : Set P) (L k : ℕ) (hσ : ∀ p ∈ W, (σ p).card ≤ L)
    (hτ : ∀ p ∈ W, (τ p).card ≤ L+1)
    (h : ∀ E : Finset α, E.card ≤ k → ∃ p ∈ W, Disjoint (σ p) E) :
    ∃ S : Finset V, S.card ≤ treeBudget L k ∧
      ∀ E : Finset α, E.card ≤ k → ∃ p ∈ W, τ p ⊆ S ∧ Disjoint (σ p) E := by
  classical
  induction k generalizing W with
  | zero =>
    obtain ⟨p, hp, _⟩ := h ∅ (by simp)
    use τ p, hτ p hp
    intro E hE
    have : E = ∅ := by simpa using hE
    subst E
    exact ⟨p, hp, Finset.Subset.rfl, by simp⟩
  | succ k ih =>
    obtain ⟨p, hp, _⟩ := h ∅ (by simp)
    have children (a : α) := ih ({q | q ∈ W ∧ a ∉ σ q} : Set P)
        (fun q hq => hσ q hq.1) (fun q hq => hτ q hq.1) (by
      intro E hE
      have hcard := Finset.card_insert_le a E
      obtain ⟨q, hq, hdis⟩ := h (insert a E) (by omega)
      refine ⟨q, ⟨hq, fun ha => ?_⟩, hdis.mono_right (Finset.subset_insert _ _)⟩
      exact Finset.disjoint_left.mp hdis ha (Finset.mem_insert_self _ _))
    choose S hS HW using children
    refine ⟨τ p ∪ (σ p).biUnion S, ?_, ?_⟩
    · exact (Finset.card_union_le ..).trans <| Nat.add_le_add (hτ p hp) <|
        ((σ p).card_biUnion_le_card_mul S _ (fun a _ => hS a)).trans <|
          Nat.mul_le_mul_right _ (hσ p hp)
    · intro E hE
      by_cases hdis : Disjoint (σ p) E
      · exact ⟨p, hp, Finset.subset_union_left, hdis⟩
      · obtain ⟨a, ha, hae⟩ := Finset.not_disjoint_iff.mp hdis
        have hcard : (E.erase a).card ≤ k := by rw [Finset.card_erase_of_mem hae]; omega
        obtain ⟨q, ⟨hq, haq⟩, hsub, hqe⟩ := HW a (E.erase a) hcard
        refine ⟨q, hq, ?_, ?_⟩
        · intro x hx
          exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨a, ha, hsub hx⟩)
        · rw [Finset.disjoint_left]
          intro e he heE
          exact Finset.disjoint_left.mp hqe he <| Finset.mem_erase.mpr
            ⟨fun h => haq (h ▸ he), heE⟩

private theorem induce_walk_length {V : Type*} {G : SimpleGraph V} (S : Set V)
    {u v : V} (w : G.Walk u v) (h : ∀ x ∈ w.support, x ∈ S) :
    (w.induce S h).length = w.length := by
  induction w with
  | nil => rfl
  | cons edge p ih => simp only [Walk.induce_cons, Walk.length_cons, ih]

/-- A deletion bound for subgraphs up to the tree budget gives a *single*
set of edges meeting every short odd closed walk in the whole graph. -/
theorem small_cut_of_local {V : Type*} (G : SimpleGraph V) (L k : ℕ)
    (hloc : ∀ S : Finset V, S.card ≤ treeBudget L k →
      ∃ E : Finset (Sym2 V), E.card ≤ k ∧
        ((G.deleteEdges (E : Set (Sym2 V))).induce (S : Set V)).IsBipartite) :
    ∃ E : Finset (Sym2 V), E.card ≤ k ∧ ∀ x (w : (G.deleteEdges (E : Set (Sym2 V))).Walk x x),
      w.length ≤ L → Even w.length := by
  classical
  by_contra! bad
  let P := (x : V) × G.Walk x x
  let W : Set P := {p | p.2.length ≤ L ∧ ¬Even p.2.length}
  let σ := fun p : P => p.2.edges.toFinset
  let τ := fun p : P => p.2.support.toFinset
  have hσ (p : P) (hp : p ∈ W) : (σ p).card ≤ L :=
    p.2.edges.toFinset_card_le.trans ((p.2.length_edges.le).trans hp.1)
  have hτ (p : P) (hp : p ∈ W) : (τ p).card ≤ L+1 :=
    p.2.support.toFinset_card_le.trans ((p.2.length_support.le).trans (Nat.succ_le_succ hp.1))
  have hbad (E : Finset (Sym2 V)) (hE : E.card ≤ k) : ∃ p ∈ W, Disjoint (σ p) E := by
    obtain ⟨x, w, hwL, hodd⟩ := bad E hE
    let q := w.mapLe (G.deleteEdges_le (↑E : Set (Sym2 V)))
    have hq : q.length = w.length := w.length_mapLe _
    refine ⟨⟨x,q⟩, ⟨hq ▸ hwL, hq ▸ hodd⟩, Finset.disjoint_left.mpr ?_⟩
    intro e he
    have hm : e ∈ w.edges := by simpa [σ, q, Walk.edges_mapLe_eq_edges] using he
    have hd := w.edges_subset_edgeSet hm
    rw [edgeSet_deleteEdges] at hd
    exact hd.2
  obtain ⟨S, hS, hbadS⟩ := witness_of_no_hit σ τ W L k hσ hτ hbad
  obtain ⟨E, hE, hbip⟩ := hloc S hS
  obtain ⟨p, hp, hsub, hdis⟩ := hbadS E hE
  have hn (e) (he : e ∈ p.2.edges) : e ∉ (E : Set (Sym2 V)) :=
    Finset.disjoint_left.mp hdis (List.mem_toFinset.mpr he)
  let w := p.2.toDeleteEdges (E : Set (Sym2 V)) hn
  have hws (v) (hv : v ∈ w.support) : v ∈ (S : Set V) := by
    apply hsub
    simpa [τ, w] using hv
  let u := w.induce (S : Set V) hws
  have hue : Even u.length := two_colorable_iff_forall_loop_even.mp hbip _ _
  have hul : u.length = w.length := induce_walk_length _ _ _
  apply hp.2
  simpa [hul, w] using hue

/-- A divergent schedule can be taken below `i` throughout `[0, B i]` (with
weak inequality at the upper endpoint and for the bound on the value). -/
theorem exists_slow_schedule (B : ℕ → ℕ) :
    ∃ f : ℕ → ℕ, Tendsto f atTop atTop ∧ ∀ i n, n ≤ B i → f n ≤ i := by
  classical
  have h : ∀ n : ℕ, ∃ i, n ≤ max i (B i) := fun n => ⟨n, le_max_left _ _⟩
  let f : ℕ → ℕ := fun n => Nat.find (h n)
  refine ⟨f, tendsto_atTop_atTop.mpr ?_, ?_⟩
  · intro k
    let M := (Finset.range k).sup (fun i => max i (B i))
    refine ⟨M + 1, fun n hn => ?_⟩
    by_contra! hlt
    have hle : max (f n) (B (f n)) ≤ M :=
      Finset.le_sup (f := fun i => max i (B i)) (Finset.mem_range.mpr hlt)
    have hspec : n ≤ max (f n) (B (f n)) := Nat.find_spec (h n)
    omega
  · intro i n hn
    exact Nat.find_min' (h n) (hn.trans (le_max_right i (B i)))

end Erdos74.Disproof
