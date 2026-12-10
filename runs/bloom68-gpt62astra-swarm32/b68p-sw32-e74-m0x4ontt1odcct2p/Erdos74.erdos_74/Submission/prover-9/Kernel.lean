import Mathlib

/-! A bounded certificate for failure of the transversal number bound. -/

open SimpleGraph
namespace Erdos74.Disproof

/-- The total number of vertices in a witness tree when any certificate uses at most `m` edges
and `n` vertices, and the deletion budget is `k`. -/
def witnessBound (m n : ℕ) : ℕ → ℕ
  | 0 => n
  | k+1 => n + m * witnessBound m n k

/-- In a family of bounded-size obstructions, nonexistence of a `k`-transversal is already
witnessed by a bounded number of support vertices. -/
private theorem witness_tree {T A B : Type*} (edges : T → Finset A) (verts : T → Finset B)
    {m n : ℕ} (hm : ∀ t, (edges t).card ≤ m) (hn : ∀ t, (verts t).card ≤ n) (k : ℕ)
    (P : T → Prop)
    (bad : ¬ ∃ E : Finset A, E.card ≤ k ∧ ∀ t, P t → ∃ a ∈ edges t, a ∈ E) :
    ∃ S : Finset B, S.card ≤ witnessBound m n k ∧
      ¬ ∃ E : Finset A, E.card ≤ k ∧ ∀ t, P t → verts t ⊆ S → ∃ a ∈ edges t, a ∈ E := by
  classical
  have hex (Q : T → Prop) {j : ℕ}
      (h : ¬ ∃ E : Finset A, E.card ≤ j ∧ ∀ t, Q t → ∃ a ∈ edges t, a ∈ E) :
      ∃ t, Q t := by
    by_contra! he
    exact h ⟨∅, by simp, fun t ht ↦ (he t ht).elim⟩
  induction k generalizing P with
  | zero =>
    obtain ⟨t, ht⟩ := hex P bad
    refine ⟨verts t, hn t, ?_⟩
    rintro ⟨E, hE, hh⟩
    have he : E = ∅ := Finset.card_eq_zero.mp <| Nat.eq_zero_of_le_zero hE
    obtain ⟨a, _, ha⟩ := hh t ht (by rfl)
    simp [he] at ha
  | succ k ih =>
    obtain ⟨w, hw⟩ := hex P bad
    have hchild (a : A) :
        ∃ S : Finset B, S.card ≤ witnessBound m n k ∧
          ¬ ∃ E : Finset A, E.card ≤ k ∧ ∀ t, (P t ∧ a ∉ edges t) →
                                           verts t ⊆ S → ∃ x ∈ edges t, x ∈ E := by
      apply ih (fun t ↦ P t ∧ a ∉ edges t)
      rintro ⟨E, hE, hit⟩
      apply bad
      refine ⟨insert a E, (Finset.card_insert_le _ _).trans (Nat.add_le_add_right hE 1), ?_⟩
      intro t ht
      by_cases h : a ∈ edges t
      · exact ⟨a, h, Finset.mem_insert_self ..⟩
      · obtain ⟨x, hx, hxe⟩ := hit t ⟨ht, h⟩
        exact ⟨x, hx, Finset.mem_insert_of_mem hxe⟩
    choose S hsize hno using hchild
    let U := verts w ∪ (edges w).biUnion S
    refine ⟨U, ?_, ?_⟩
    · calc
        U.card ≤ (verts w).card + ((edges w).biUnion S).card := Finset.card_union_le ..
        _ ≤ n + ∑ a ∈ edges w, (S a).card := Nat.add_le_add (hn w) Finset.card_biUnion_le
        _ ≤ n + ∑ _a ∈ edges w, witnessBound m n k :=
              Nat.add_le_add_left (Finset.sum_le_sum (fun a _ ↦ hsize a)) _
        _ ≤ witnessBound m n (k+1) := by
          simp only [Finset.sum_const, nsmul_eq_mul, witnessBound]
          gcongr
          exact hm w
    · rintro ⟨E, hE, hit⟩
      obtain ⟨a, ha, he⟩ := hit w hw Finset.subset_union_left
      apply hno a
      refine ⟨E.erase a, ?_, ?_⟩
      · rw [Finset.card_erase_of_mem he]; omega
      · rintro t ⟨ht, ha'⟩ hts
        have hs : S a ⊆ U := (Finset.subset_biUnion_of_mem S ha).trans Finset.subset_union_right
        obtain ⟨x, hx, hxe⟩ := hit t ht (hts.trans hs)
        exact ⟨x, hx, Finset.mem_erase.mpr ⟨fun h ↦ ha' (h ▸ hx), hxe⟩⟩

/-- If every small induced subgraph can be bipartized by `k` edge deletions, there is a
single set of `k` edges meeting every short odd closed walk, even on an infinite graph. -/
theorem global_short_deletions {V : Type*} (G : SimpleGraph V) (k L : ℕ)
    (loc : ∀ S : Finset V, S.card ≤ witnessBound L (L+1) k →
       ∃ E : Finset (Sym2 V), E.card ≤ k ∧
         ((G.deleteEdges (↑E : Set (Sym2 V))).induce (↑S : Set V)).IsBipartite) :
    ∃ E : Finset (Sym2 V), E.card ≤ k ∧
       ∀ v (p : (G.deleteEdges (↑E : Set (Sym2 V))).Walk v v), p.length ≤ L → Even p.length := by
  classical
  let T := Σ v : V, G.Walk v v
  let edges (t : T) := t.2.edges.toFinset
  let verts (t : T) := t.2.support.toFinset
  let P (t : T) := t.2.length ≤ L ∧ ¬Even t.2.length
  let W := {t : T // P t}
  have hedge (w : W) : (edges w.val).card ≤ L :=
    w.val.2.edges.toFinset_card_le.trans (by simpa using w.prop.1)
  have hvert (w : W) : (verts w.val).card ≤ L+1 :=
    w.val.2.support.toFinset_card_le.trans (by simpa using w.prop.1)
  have ex : ∃ E : Finset (Sym2 V), E.card ≤ k ∧
      ∀ w : W, True → ∃ e ∈ edges w.val, e ∈ E := by
    by_contra hno
    obtain ⟨S, hS, hbad⟩ := witness_tree (fun w : W ↦ edges w.val)
            (fun w : W ↦ verts w.val) hedge hvert k (fun _ ↦ True) hno
    obtain ⟨E, hE, hB⟩ := loc S hS
    apply hbad
    refine ⟨E, hE, ?_⟩
    rintro ⟨⟨v, p⟩, hp⟩ _ hps
    change verts ⟨v,p⟩ ⊆ S at hps
    change ∃ e ∈ p.edges.toFinset, e ∈ E
    by_contra! havoid
    have hide : ∀ e ∈ p.edges, e ∉ (↑E : Set (Sym2 V)) := fun e he ↦
      havoid e (List.mem_toFinset.mpr he)
    let q := p.toDeleteEdges (↑E : Set (Sym2 V)) hide
    have hsup : ∀ x ∈ q.support, x ∈ (↑S : Set V) := by
      intro x hx
      apply hps
      simpa [verts, q] using hx
    have hlen : (q.induce (↑S : Set V) hsup).length = q.length := by
      have h := congrArg Walk.length (q.map_induce (s := (↑S : Set V)) hsup)
      exact (Walk.length_map _ _).symm.trans h
    have hEven := two_colorable_iff_forall_loop_even.mp hB _ (q.induce (↑S : Set V) hsup)
    apply hp.2
    simpa [hlen, q] using hEven
  obtain ⟨E, hE, hit⟩ := ex
  refine ⟨E, hE, ?_⟩
  intro v p hlen
  by_contra hodd
  let q : G.Walk v v := p.mapLe (G.deleteEdges_le (↑E : Set (Sym2 V)))
  have hP : P ⟨v,q⟩ := by
    simpa only [P, q, Walk.length_mapLe] using And.intro hlen hodd
  obtain ⟨e, he, heE⟩ := hit ⟨⟨v,q⟩,hP⟩ trivial
  change e ∈ q.edges.toFinset at he
  have he' : e ∈ p.edges := by simpa [q, Walk.edges_mapLe_eq_edges] using he
  have hmem := p.edges_subset_edgeSet he'
  simpa [SimpleGraph.edgeSet_deleteEdges, heE] using hmem

open Filter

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
