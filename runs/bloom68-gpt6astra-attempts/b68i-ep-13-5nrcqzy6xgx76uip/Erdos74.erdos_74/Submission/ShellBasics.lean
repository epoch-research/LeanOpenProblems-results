import FormalConjecturesUtil

/-!
Independent audit of two non-arithmetic cores of the five-color shell argument.

1. Closed neighborhoods, defined by actual bounded walks, retain bounded paths
   to the root set after edges with both endpoints in that set are deleted.
   The surviving paths lie in the original closed neighborhood.
2. A bipartite induced graph on the deleted-edge endpoints supplies an
   independent vertex cover of those edges. Removing this cover leaves a
   bipartite graph whenever deleting the edges did.

Auxiliary neighborhood and independent-cover lemmas for the shell construction.
-/

namespace Erdos74.ShellBasics

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-- Use actual walks: `SimpleGraph.dist` is zero for unreachable vertices. -/
def within (G : SimpleGraph V) (S : Set V) (r : ℕ) : Set V :=
  {v | ∃ s ∈ S, ∃ p : G.Walk v s, p.length ≤ r}

lemma roots_subset_within (S : Set V) (r : ℕ) : S ⊆ within G S r := by
  intro v hv
  exact ⟨v, hv, .nil, Nat.zero_le r⟩

lemma within_empty (r : ℕ) : within G ∅ r = ∅ := by
  ext v
  simp [within]

lemma within_mono {S T : Set V} {r k : ℕ} (hST : S ⊆ T) (hr : r ≤ k) :
    within G S r ⊆ within G T k := by
  rintro v ⟨s, hs, p, hp⟩
  exact ⟨s, hST hs, p, hp.trans hr⟩

lemma neighbor_within_succ {S : Set V} {r : ℕ} {v w : V}
    (hv : v ∈ within G S r) (hvw : G.Adj v w) :
    w ∈ within G S (r + 1) := by
  obtain ⟨s, hs, p, hp⟩ := hv
  exact ⟨s, hs, .cons hvw.symm p, by simpa using Nat.add_le_add_right hp 1⟩

/-- Stop a walk at its first root; all earlier edges survive deletion. -/
lemma truncate_to_root_avoiding_deleted {S : Set V} {Z : Set (Sym2 V)}
    (hZ : ∀ ⦃u v⦄, s(u, v) ∈ Z → u ∈ S ∧ v ∈ S)
    {u v : V} (p : G.Walk u v) (hv : v ∈ S) :
    ∃ w ∈ S, ∃ q : (G.deleteEdges Z).Walk u w, q.length ≤ p.length := by
  induction p with
  | nil => exact ⟨_, hv, .nil, le_rfl⟩
  | @cons u v w huv p ih =>
    by_cases hu : u ∈ S
    · exact ⟨u, hu, .nil, Nat.zero_le _⟩
    · obtain ⟨z, hz, q, hq⟩ := ih hv
      have he : (G.deleteEdges Z).Adj u v :=
        deleteEdges_adj.mpr ⟨huv, fun h ↦ hu (hZ h).1⟩
      exact ⟨z, hz, .cons he q, by simpa using Nat.add_le_add_right hq 1⟩

/-- The radius bound survives deletion, with the entire witness walk in the ball. -/
lemma root_walk_in_ball_after_delete {S : Set V} {Z : Set (Sym2 V)}
    (hZ : ∀ ⦃u v⦄, s(u, v) ∈ Z → u ∈ S ∧ v ∈ S)
    {r : ℕ} {v : V} (hv : v ∈ within G S r) :
    ∃ w ∈ S, ∃ q : (G.deleteEdges Z).Walk v w,
      q.length ≤ r ∧ ∀ x ∈ q.support, x ∈ within G S r := by
  classical
  obtain ⟨s, hs, p, hp⟩ := hv
  obtain ⟨w, hw, q, hq⟩ := truncate_to_root_avoiding_deleted hZ p hs
  have hqr : q.length ≤ r := hq.trans hp
  refine ⟨w, hw, q, hqr, ?_⟩
  intro x hx
  refine ⟨w, hw, (q.dropUntil x hx).map (.ofLE (G.deleteEdges_le Z)), ?_⟩
  simpa using (q.length_dropUntil_le_length hx).trans hqr

lemma length_induce_eq {S : Set V} {u v : V} (p : G.Walk u v)
    (hp : ∀ x ∈ p.support, x ∈ S) : (p.induce S hp).length = p.length := by
  induction p with
  | nil => rfl
  | cons h p ih =>
    simp only [Walk.induce_cons, Walk.length_cons]
    rw [ih]

/-- Consequently the required bounded walks exist in the induced deleted ball itself. -/
lemma radius_in_induced_deleted_ball {S : Set V} {Z : Set (Sym2 V)}
    (hZ : ∀ ⦃u v⦄, s(u, v) ∈ Z → u ∈ S ∧ v ∈ S)
    (r : ℕ) (v : within G S r) :
    ∃ w : within G S r, w.val ∈ S ∧
      ∃ p : ((G.deleteEdges Z).induce (within G S r)).Walk v w, p.length ≤ r := by
  obtain ⟨w, hw, q, hqr, hqs⟩ := root_walk_in_ball_after_delete hZ v.property
  refine ⟨⟨w, hqs _ q.end_mem_support⟩, hw, q.induce _ hqs, ?_⟩
  rw [length_induce_eq]
  exact hqr

/-- The endpoint graph is induced in G, not just the graph of deleted edges. -/
lemma independent_cover_of_bipartite_endpoints (Z : Set (Sym2 V)) (T : Set V)
    (hZ : ∀ ⦃u v⦄, s(u, v) ∈ Z → G.Adj u v ∧ u ∈ T ∧ v ∈ T)
    (hT : (G.induce T).IsBipartite) :
    ∃ I ⊆ T, G.IsIndepSet I ∧
      ∀ ⦃u v⦄, s(u, v) ∈ Z → u ∈ I ∨ v ∈ I := by
  classical
  obtain ⟨c⟩ := hT
  let I : Set V := {v | ∃ hv : v ∈ T, c ⟨v, hv⟩ = 0}
  refine ⟨I, ?_, ?_, ?_⟩
  · rintro v ⟨hv, _⟩
    exact hv
  · rw [SimpleGraph.isIndepSet_iff]
    rintro u ⟨hu, huc⟩ v ⟨hv, hvc⟩ _ huv
    exact c.valid (show (G.induce T).Adj ⟨u, hu⟩ ⟨v, hv⟩ from huv)
      (huc.trans hvc.symm)
  · intro u v huv
    obtain ⟨ha, hu, hv⟩ := hZ huv
    have hne := c.valid (show (G.induce T).Adj ⟨u, hu⟩ ⟨v, hv⟩ from ha)
    by_cases hcu : c ⟨u, hu⟩ = 0
    · exact Or.inl ⟨hu, hcu⟩
    · have hcv : c ⟨v, hv⟩ = 0 := by
        have huval : (c ⟨u, hu⟩).val ≠ 0 := fun h ↦ hcu (Fin.ext h)
        have hneval : (c ⟨u, hu⟩).val ≠ (c ⟨v, hv⟩).val :=
          fun h ↦ hne (Fin.ext h)
        have hul := (c ⟨u, hu⟩).isLt
        have hvl := (c ⟨v, hv⟩).isLt
        apply Fin.ext
        change (c ⟨v, hv⟩).val = 0
        omega
      exact Or.inr ⟨hv, hcv⟩

lemma bipartite_after_independent_cover (Z : Set (Sym2 V)) (T : Set V)
    (hZ : ∀ ⦃u v⦄, s(u, v) ∈ Z → G.Adj u v ∧ u ∈ T ∧ v ∈ T)
    (hT : (G.induce T).IsBipartite)
    (hDelete : (G.deleteEdges Z).IsBipartite) :
    ∃ I ⊆ T, G.IsIndepSet I ∧ (G.induce Iᶜ).IsBipartite := by
  obtain ⟨I, hIT, hI, hcover⟩ := independent_cover_of_bipartite_endpoints Z T hZ hT
  obtain ⟨b⟩ := hDelete
  refine ⟨I, hIT, hI, ⟨Coloring.mk (fun v ↦ b v.val) ?_⟩⟩
  intro u v huv
  apply b.valid
  refine deleteEdges_adj.mpr ⟨huv, ?_⟩
  intro he
  rcases hcover he with hu | hv
  · exact u.property hu
  · exact v.property hv


section Coloring

variable {V : Type*} (G : SimpleGraph V)

/-- If each independent set has all its neighbors inside its current region,
and later independent sets are outside that region, the union is independent. -/
lemma sheltered_union_independent (U J : ℕ → Set V)
    (hlocal : ∀ i, G.IsIndepSet (J i))
    (houter : ∀ i j, i < j → J j ⊆ (U i)ᶜ)
    (hshelter : ∀ i ⦃u v⦄, u ∈ J i → G.Adj u v → v ∈ U i) :
    G.IsIndepSet (⋃ i, J i) := by
  rw [SimpleGraph.isIndepSet_iff]
  intro u hu v hv hne huv
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hu
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hv
  rcases lt_trichotomy i j with hij | hij | hji
  · exact (houter i j hij hj) (hshelter i hi huv)
  · subst j
    exact (hlocal i) hi hj hne huv
  · exact (houter j i hji hi) (hshelter j hj huv.symm)

noncomputable def shellColor (layer : V → ℕ) (b : V → Fin 2) (I : Set V) : V → Fin 5 := by
  classical
  exact fun v => if v ∈ I then ⟨4, by decide⟩ else
    ⟨2 * (layer v % 2) + (b v).val, by
      have hm : layer v % 2 < 2 := Nat.mod_lt _ (by decide)
      have hb := (b v).isLt
      omega⟩

/-- A graph whose edges stay in the same or adjacent shells is five-colorable
if removal of one global independent set leaves every shell bipartite.
The hypotheses supply the two-coloring of each shell as a single map `b`. -/
theorem five_colorable_of_shells (layer : V → ℕ) (b : V → Fin 2) (I : Set V)
    (hlayer : ∀ ⦃u v⦄, G.Adj u v →
      layer u ≤ layer v + 1 ∧ layer v ≤ layer u + 1)
    (hindep : G.IsIndepSet I)
    (hlocal : ∀ ⦃u v⦄, G.Adj u v → layer u = layer v →
      u ∉ I → v ∉ I → b u ≠ b v) :
    Nonempty (G.Coloring (Fin 5)) := by
  classical
  refine ⟨SimpleGraph.Coloring.mk (shellColor layer b I) ?_⟩
  intro u v huv heq
  have hvu := huv.symm
  have hne : u ≠ v := huv.ne
  have hvb := (b v).isLt
  have hub := (b u).isLt
  have hum : layer u % 2 < 2 := Nat.mod_lt _ (by decide)
  have hvm : layer v % 2 < 2 := Nat.mod_lt _ (by decide)
  have heqv := congrArg Fin.val heq
  by_cases hu : u ∈ I
  · by_cases hv : v ∈ I
    · exact hindep hu hv hne huv
    · simp [shellColor, hu, hv] at heqv
      omega
  · by_cases hv : v ∈ I
    · simp [shellColor, hu, hv] at heqv
      omega
    · simp [shellColor, hu, hv] at heqv
      obtain ⟨h1, h2⟩ := hlayer huv
      have hl : layer u = layer v := by omega
      exact hlocal huv hl hu hv (Fin.ext (by omega))

end Coloring


end Erdos74.ShellBasics
