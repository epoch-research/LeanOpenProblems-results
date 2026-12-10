import Submission.Local

/-!
# Expanding endpoint neighborhoods and four colors

The neighborhoods in this file are taken in the original graph.  The bounded
root-walk lemma from `Submission.Local` supplies bipartiteness of the deleted
neighborhoods; first-entry layers then reuse two binary palettes.  Vertices
outside every neighborhood are handled by finite-coloring compactness.

No finiteness assumption on the vertex type, and no assumption that the deleted
pairs are actual edges, is needed.
-/

namespace SimpleGraph

universe u
variable {V : Type u}

/-- The finite induced-subgraph scale used by the expanding-layer theorem. -/
def layerScale (i : ℕ) : ℕ := 2 * (i + 2) * 2 ^ (2 * (i + 2) ^ 2)

namespace BipartiteLayers

noncomputable def cumulative (C : ℕ → Finset (Sym2 V)) (i : ℕ) : Finset (Sym2 V) := by
  classical
  exact (Finset.range (i + 1)).biUnion C

noncomputable def roots (C : ℕ → Finset (Sym2 V)) (i : ℕ) : Finset V := by
  classical
  exact (cumulative C i).biUnion Sym2.toFinset

/-- Walks are oriented towards the roots; reversing them gives the convention
used by the localization lemma. -/
def ball (G : SimpleGraph V) (S : Finset V) (r : ℕ) : Set V :=
  {v | ∃ s ∈ S, ∃ p : G.Walk v s, p.length ≤ r}

def neighborhood (G : SimpleGraph V) (C : ℕ → Finset (Sym2 V)) (i : ℕ) : Set V :=
  ball G (roots C i) i

def layer (X : ℕ → Set V) (i : ℕ) : Set V :=
  {v | v ∈ X i ∧ ∀ j < i, v ∉ X j}

lemma mem_cumulative (C : ℕ → Finset (Sym2 V)) (i : ℕ) {e : Sym2 V}
    (he : e ∈ C i) : e ∈ cumulative C i := by
  classical
  exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr (by omega), he⟩

lemma cumulative_mono (C : ℕ → Finset (Sym2 V)) {i j : ℕ} (hij : i ≤ j) :
    cumulative C i ⊆ cumulative C j := by
  classical
  intro e he
  obtain ⟨k, hk, he⟩ := Finset.mem_biUnion.mp he
  exact Finset.mem_biUnion.mpr ⟨k,
    Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hk) (by omega)), he⟩

lemma roots_mono (C : ℕ → Finset (Sym2 V)) {i j : ℕ} (hij : i ≤ j) :
    roots C i ⊆ roots C j := by
  classical
  intro v hv
  obtain ⟨e, he, hv⟩ := Finset.mem_biUnion.mp hv
  exact Finset.mem_biUnion.mpr ⟨e, cumulative_mono C hij he, hv⟩

lemma endpoint_mem_roots (C : ℕ → Finset (Sym2 V)) (i : ℕ) {v w : V}
    (he : s(v, w) ∈ cumulative C i) : v ∈ roots C i := by
  classical
  exact Finset.mem_biUnion.mpr ⟨s(v, w), he, by simp⟩

lemma card_cumulative (C : ℕ → Finset (Sym2 V))
    (hcard : ∀ i, (C i).card ≤ i + 1) (i : ℕ) :
    (cumulative C i).card ≤ (i + 1) ^ 2 := by
  classical
  calc
    (cumulative C i).card ≤ ∑ j ∈ Finset.range (i + 1), (C j).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ _j ∈ Finset.range (i + 1), (i + 1) := by
      apply Finset.sum_le_sum
      intro j hj
      exact (hcard j).trans (by have := Finset.mem_range.mp hj; omega)
    _ = (i + 1) ^ 2 := by simp [pow_two]

lemma card_roots (C : ℕ → Finset (Sym2 V))
    (hcard : ∀ i, (C i).card ≤ i + 1) (i : ℕ) :
    (roots C i).card ≤ 2 * (i + 1) ^ 2 := by
  classical
  calc
    (roots C i).card ≤ ∑ e ∈ cumulative C i, e.toFinset.card :=
      Finset.card_biUnion_le
    _ ≤ ∑ _e ∈ cumulative C i, 2 := by
      apply Finset.sum_le_sum
      intro e _
      rw [Sym2.card_toFinset]
      split <;> omega
    _ = 2 * (cumulative C i).card := by simp [Nat.mul_comm]
    _ ≤ 2 * (i + 1) ^ 2 := Nat.mul_le_mul_left _ (card_cumulative C hcard i)

lemma root_mem_ball (G : SimpleGraph V) (S : Finset V) (r : ℕ) {v : V}
    (hv : v ∈ S) : v ∈ ball G S r :=
  ⟨v, hv, .nil, Nat.zero_le _⟩

lemma ball_mono (G : SimpleGraph V) {S T : Finset V} {r t : ℕ}
    (hST : S ⊆ T) (hrt : r ≤ t) : ball G S r ⊆ ball G T t := by
  rintro v ⟨s, hs, p, hp⟩
  exact ⟨s, hST hs, p, hp.trans hrt⟩

lemma ball_adj (G : SimpleGraph V) {S T : Finset V} {r : ℕ}
    (hST : S ⊆ T) {v w : V} (hv : v ∈ ball G S r) (hvw : G.Adj v w) :
    w ∈ ball G T (r + 1) := by
  obtain ⟨s, hs, p, hp⟩ := hv
  exact ⟨s, hST hs, p.cons hvw.symm, by simpa using Nat.add_le_add_right hp 1⟩

lemma neighborhood_adj (G : SimpleGraph V) (C : ℕ → Finset (Sym2 V))
    {i : ℕ} {v w : V} (hv : v ∈ neighborhood G C i) (hvw : G.Adj v w) :
    w ∈ neighborhood G C (i + 1) :=
  ball_adj G (roots_mono C (by omega)) hv hvw

/-- Reset at a root whenever a deleted edge could be encountered.  This gives
surviving bounded walks without using paths, forests, or odd cycles. -/
lemma surviving_root_walk (G : SimpleGraph V) (S : Finset V) (F : Set (Sym2 V))
    (hF : ∀ {v w : V}, s(v, w) ∈ F → v ∈ S)
    {v s : V} (p : G.Walk v s) (hs : s ∈ S) :
    ∃ t ∈ S, ∃ q : (G.deleteEdges F).Walk t v,
      q.length ≤ p.length ∧ ∀ w ∈ q.support, w ∈ ball G S p.length := by
  classical
  induction p with
  | @nil v =>
    refine ⟨v, hs, .nil, le_rfl, ?_⟩
    intro w hw
    have hwv : w = v := by simpa using hw
    subst w
    exact root_mem_ball G S 0 hs
  | @cons v w s hvw p ih =>
    by_cases hv : v ∈ S
    · refine ⟨v, hv, .nil, Nat.zero_le _, ?_⟩
      intro z hz
      have hzv : z = v := by simpa using hz
      subst z
      exact root_mem_ball G S _ hv
    · obtain ⟨t, ht, q, hq, hsupport⟩ := ih hs
      have he : (G.deleteEdges F).Adj v w :=
        deleteEdges_adj.mpr ⟨hvw, fun h => hv (hF h)⟩
      refine ⟨t, ht, q.concat he.symm, ?_, ?_⟩
      · simpa using Nat.add_le_add_right hq 1
      · intro z hz
        simp only [Walk.support_concat, List.mem_append, List.mem_singleton] at hz
        rcases hz with hz | rfl
        · exact ball_mono G (Finset.Subset.refl _) (by simp) (hsupport z hz)
        · exact ⟨s, hs, p.cons hvw, le_rfl⟩

lemma deleted_neighborhood_bipartite (G : SimpleGraph V)
    (C : ℕ → Finset (Sym2 V)) (hcard : ∀ i, (C i).card ≤ i + 1)
    (hsmall : ∀ i, ∀ U : Finset V, U.card ≤ layerScale i →
      ((G.deleteEdges (C i : Set (Sym2 V))).induce (U : Set V)).IsBipartite)
    (i : ℕ) :
    ((G.deleteEdges (cumulative C i : Set (Sym2 V))).induce
      (neighborhood G C (i + 1))).IsBipartite := by
  classical
  apply isBipartite_induce_of_root_walks_of_small_induced
    (G.deleteEdges (cumulative C i : Set (Sym2 V)))
    (neighborhood G C (i + 1)) (roots C (i + 1)) (i + 1)
  · intro v hv
    obtain ⟨s, hs, p, hp⟩ := hv
    have hF : ∀ {v w : V}, s(v, w) ∈ (cumulative C i : Set (Sym2 V)) →
        v ∈ roots C (i + 1) := by
      intro v w he
      exact roots_mono C (by omega) (endpoint_mem_roots C i he)
    obtain ⟨t, ht, q, hq, hsupport⟩ :=
      surviving_root_walk G (roots C (i + 1)) _ hF p hs
    exact ⟨t, ht, q, hq.trans hp,
      fun w hw => ball_mono G (Finset.Subset.refl _) hp (hsupport w hw)⟩
  · intro U _ hU
    have hbound : 2 * (i + 1 + 1) * 2 ^ (roots C (i + 1)).card ≤ layerScale i := by
      dsimp [layerScale]
      have hc := card_roots C hcard (i + 1)
      have he : (roots C (i + 1)).card ≤ 2 * (i + 2) ^ 2 := by simpa [Nat.add_assoc] using hc
      simpa [Nat.add_assoc] using
        Nat.mul_le_mul_left (2 * (i + 2)) (Nat.pow_le_pow_right (by omega : 1 ≤ 2) he)
    apply Colorable.mono_left (G := (G.deleteEdges (cumulative C i : Set (Sym2 V))).induce
      (U : Set V)) (G' := (G.deleteEdges (C i : Set (Sym2 V))).induce (U : Set V))
      ?_ (hsmall i U (hU.trans hbound))
    intro v w hvw
    obtain ⟨hvw, hn⟩ := deleteEdges_adj.mp hvw
    exact deleteEdges_adj.mpr ⟨hvw, fun he => hn (mem_cumulative C i he)⟩

lemma layers_bipartite (G : SimpleGraph V) (C : ℕ → Finset (Sym2 V))
    (hcard : ∀ i, (C i).card ≤ i + 1)
    (hsmall : ∀ i, ∀ U : Finset V, U.card ≤ layerScale i →
      ((G.deleteEdges (C i : Set (Sym2 V))).induce (U : Set V)).IsBipartite)
    (i : ℕ) : (G.induce (layer (neighborhood G C) i)).IsBipartite := by
  classical
  cases i with
  | zero =>
    have hsub : layer (neighborhood G C) 0 ⊆ (roots C 0 : Set V) := by
      rintro v ⟨⟨s, hs, p, hp⟩, _⟩
      cases p with
      | nil => exact hs
      | cons h p => simp at hp
    have hc : Fintype.card (roots C 0 : Set V) ≤ 2 := by
      simpa using card_roots C hcard 0
    exact Colorable.of_hom (G.induceHomOfLE hsub).toHom
      (Colorable.mono hc (G.induce (roots C 0 : Set V)).colorable_of_fintype)
  | succ i =>
    obtain ⟨c⟩ := deleted_neighborhood_bipartite G C hcard hsmall i
    refine ⟨Coloring.mk (fun v => c ⟨v, v.property.1⟩) ?_⟩
    intro v w hvw
    apply c.valid
    apply deleteEdges_adj.mpr
    refine ⟨hvw, ?_⟩
    intro he
    exact v.property.2 i (by omega)
      (root_mem_ball G _ i (endpoint_mem_roots C i he))

lemma le_layerScale (i : ℕ) : i ≤ layerScale i := by
  have hp : 1 ≤ 2 ^ (2 * (i + 2) ^ 2) := Nat.one_le_pow _ _ (by omega)
  unfold layerScale
  nlinarith

/-- Compactness in a form that does not require a finite ambient vertex type. -/
lemma bipartite_of_finite_subsets (G : SimpleGraph V) (R : Set V)
    (hfinite : ∀ U : Finset V, (U : Set V) ⊆ R → (G.induce (U : Set V)).IsBipartite) :
    (G.induce R).IsBipartite := by
  classical
  let W (U : Finset V) := U.filter (· ∈ R)
  have hW (U : Finset V) : (W U : Set V) ⊆ R := by
    intro v hv
    exact (Finset.mem_filter.mp hv).2
  let c (U : Finset V) := (hfinite (W U) (hW U)).some
  let f (U : Finset V) (v : V) : Fin 2 :=
    if hv : v ∈ W U then c U ⟨v, hv⟩ else 0
  obtain ⟨χ, hχ⟩ := Finset.rado_selection f
  refine ⟨Coloring.mk (fun v => χ v) ?_⟩
  intro v w hvw
  obtain ⟨T, hT, heq⟩ := hχ {v.val, w.val}
  have hvT : v.val ∈ W T := Finset.mem_filter.mpr ⟨hT (by simp), v.property⟩
  have hwT : w.val ∈ W T := Finset.mem_filter.mpr ⟨hT (by simp), w.property⟩
  rw [heq v (by simp), heq w (by simp)]
  simpa only [f, dif_pos hvT, dif_pos hwT] using
    (c T).valid (v := ⟨v.val, hvT⟩) (w := ⟨w.val, hwT⟩) hvw

lemma remainder_bipartite (G : SimpleGraph V) (C : ℕ → Finset (Sym2 V))
    (hsmall : ∀ i, ∀ U : Finset V, U.card ≤ layerScale i →
      ((G.deleteEdges (C i : Set (Sym2 V))).induce (U : Set V)).IsBipartite) :
    (G.induce {v | ¬ ∃ i, v ∈ neighborhood G C i}).IsBipartite := by
  classical
  apply bipartite_of_finite_subsets
  intro U hU
  obtain ⟨c⟩ := hsmall U.card U (le_layerScale U.card)
  refine ⟨Coloring.mk (fun v => c v) ?_⟩
  intro v w hvw
  apply c.valid
  apply deleteEdges_adj.mpr
  refine ⟨hvw, ?_⟩
  intro he
  exact hU v.property ⟨U.card, root_mem_ball G _ _
    (endpoint_mem_roots C U.card (mem_cumulative C U.card he))⟩

/-- The abstract first-entry argument.  Adjacent vertices enter at the same
index or at consecutive indices, so the parity palettes can be reused. -/
lemma colorable_four_of_layers (G : SimpleGraph V) (X : ℕ → Set V)
    (hnext : ∀ i, ∀ v ∈ X i, ∀ w, G.Adj v w → w ∈ X (i + 1))
    (hlayer : ∀ i, (G.induce (layer X i)).IsBipartite)
    (hrest : (G.induce {v | ¬ ∃ i, v ∈ X i}).IsBipartite) : G.Colorable 4 := by
  classical
  let inside (v : V) : Prop := ∃ i, v ∈ X i
  let rank (v : V) : ℕ := if hv : inside v then Nat.find hv else 0
  have hrank (v : V) (hv : inside v) : rank v = Nat.find hv := dif_pos hv
  have hmem (v : V) (hv : inside v) : v ∈ X (rank v) := by
    rw [hrank v hv]
    exact Nat.find_spec hv
  have hmin (v : V) (hv : inside v) {i : ℕ} (hi : v ∈ X i) : rank v ≤ i := by
    rw [hrank v hv]
    exact Nat.find_min' hv hi
  have hentry (v : V) (hv : inside v) : v ∈ layer X (rank v) := by
    refine ⟨hmem v hv, ?_⟩
    intro i hi hvi
    have := hmin v hv hvi
    omega
  let f (i : ℕ) (v : V) : Fin 2 :=
    if hv : v ∈ layer X i then (hlayer i).some ⟨v, hv⟩ else 0
  have hf (i : ℕ) {v w : V} (hv : v ∈ layer X i) (hw : w ∈ layer X i)
      (hvw : G.Adj v w) : f i v ≠ f i w := by
    simpa only [f, dif_pos hv, dif_pos hw] using
      (hlayer i).some.valid (v := ⟨v, hv⟩) (w := ⟨w, hw⟩) hvw
  let color (v : V) : Fin 2 × Fin 2 :=
    if hv : inside v then (⟨rank v % 2, Nat.mod_lt _ (by omega)⟩, f (rank v) v)
    else (0, hrest.some ⟨v, hv⟩)
  have hproper : ∀ {v w : V}, G.Adj v w → color v ≠ color w := by
    intro v w hvw heq
    by_cases hv : inside v
    · have hw : inside w := ⟨rank v + 1, hnext _ v (hmem v hv) w hvw⟩
      have hvwRank : rank w ≤ rank v + 1 := hmin w hw (hnext _ v (hmem v hv) w hvw)
      have hwvRank : rank v ≤ rank w + 1 := hmin v hv (hnext _ w (hmem w hw) v hvw.symm)
      have hparity : rank v % 2 = rank w % 2 := by
        have := congrArg (fun p : Fin 2 × Fin 2 => p.1.val) heq
        simpa only [color, dif_pos hv, dif_pos hw] using this
      have hr : rank v = rank w := by omega
      have hc : f (rank v) v = f (rank v) w := by
        have := congrArg Prod.snd heq
        simpa only [color, dif_pos hv, dif_pos hw, ← hr] using this
      exact hf _ (hentry v hv) (by simpa only [hr] using hentry w hw) hvw hc
    · have hw : ¬ inside w := by
        intro hw
        exact hv ⟨rank w + 1, hnext _ w (hmem w hw) v hvw.symm⟩
      have hc : hrest.some ⟨v, hv⟩ = hrest.some ⟨w, hw⟩ := by
        have := congrArg Prod.snd heq
        simpa only [color, dif_neg hv, dif_neg hw] using this
      exact hrest.some.valid (v := ⟨v, hv⟩) (w := ⟨w, hw⟩) hvw hc
  simpa using (Coloring.mk color hproper).colorable

end BipartiteLayers

/-- **The expanding-layer four-color theorem.**  Deleting at most `i + 1`
(unordered) pairs at each scale, so that every sufficiently small induced
subgraph of the deletion is bipartite, forces the whole graph to be
four-colorable.  The vertex type may be infinite. -/
theorem colorable_four_of_small_bipartite_deletions (G : SimpleGraph V)
    (C : ℕ → Finset (Sym2 V))
    (hcard : ∀ i, (C i).card ≤ i + 1)
    (hsmall : ∀ i, ∀ U : Finset V, U.card ≤ layerScale i →
      ((G.deleteEdges (C i : Set (Sym2 V))).induce (U : Set V)).IsBipartite) :
    G.Colorable 4 := by
  apply BipartiteLayers.colorable_four_of_layers G (BipartiteLayers.neighborhood G C)
  · intro i v hv w hvw
    exact BipartiteLayers.neighborhood_adj G C hv hvw
  · exact BipartiteLayers.layers_bipartite G C hcard hsmall
  · exact BipartiteLayers.remainder_bipartite G C hsmall

end SimpleGraph
