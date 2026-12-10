import Submission.Bridge184Words
import Submission.ClusterDefs

/-! # From word partitions to edge decompositions of simple graphs -/

open SimpleGraph

namespace EG184

universe u

open scoped Classical in
/-- Turn a word partition of the ambient edges into a decomposition into
subgraphs, without increasing the number of pieces. -/
theorem decomposition_of_bound {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (k : ℝ) (hb : bound G.edgeFinset k) :
    ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, (H.coe.Connected ∧ H.coe.IsRegularOfDegree 2) ∨ H.coe.edgeFinset.card = 1) ∧
      IsDecomposition G D ∧ (D.card : ℝ) ≤ k := by
  obtain ⟨M, hM, hg, hk⟩ := hb
  unfold parts at hM
  -- Membership in the multiset sum gives coverage; nodup of the sum gives separation.
  have covered (e : Sym2 V) : e ∈ G.edgeSet ↔ ∃ p ∈ M, e ∈ edges p := by
    rw [← mem_edgeFinset, Finset.mem_def, ← hM, Multiset.mem_bind]
    rfl
  have hnd : (M.bind (fun p ↦ (edges p : Multiset (Sym2 V)))).Nodup :=
    hM.symm ▸ G.edgeFinset.nodup
  have separated := (Multiset.nodup_bind.mp hnd).2
  have realize (p : {p // p ∈ M}) := exists_subgraph_of_good (hg p p.property)
    (fun e he ↦ (covered e).mpr ⟨p, p.property, he⟩)
  choose F _ hE hgood using realize
  let D : Finset G.Subgraph := (M.attach.map F).toFinset
  have memD (H : G.Subgraph) : H ∈ D ↔ ∃ p, F p = H := by
    simp [D]
  have cardD : D.card ≤ M.card := by
    simpa only [Multiset.card_map, Multiset.card_attach] using (M.attach.map F).toFinset_card_le
  refine ⟨D, ?_, ⟨?_, ?_⟩, (Nat.cast_le.mpr cardD).trans hk⟩
  · intro H hH
    obtain ⟨p, rfl⟩ := (memD H).mp hH
    exact hgood p
  · intro H hH K hK hne
    obtain ⟨p, rfl⟩ := (memD H).mp hH
    obtain ⟨q, rfl⟩ := (memD K).mp hK
    have hpq : p.val ≠ q.val := fun h ↦ hne (congrArg F (Subtype.ext h))
    have hdis := separated.forall p.property q.property hpq
    change Disjoint (F p).edgeSet (F q).edgeSet
    rw [hE p, hE q]
    exact Set.disjoint_left.mpr fun _ hp hq ↦ Multiset.disjoint_left.mp hdis hp hq
  · ext e
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨H, _, he⟩
      exact H.edgeSet_subset he
    · intro he
      obtain ⟨p, hp, hep⟩ := (covered e).mp he
      let w : {p // p ∈ M} := ⟨p, hp⟩
      exact ⟨F w, (memD _).mpr ⟨w, rfl⟩, by rw [hE w]; exact hep⟩

/-- The edge finset of a simple graph contains no diagonal pairs. -/
theorem proper_edgeFinset {V : Type u} (G : SimpleGraph V) [Fintype G.edgeSet] :
    proper G.edgeFinset := fun _ he ↦ not_isDiag_of_mem_edgeFinset he

/-- The full vertex finset supports every edge family. -/
theorem supported_univ {V : Type u} [Fintype V] (E : Finset (Sym2 V)) :
    supported E Finset.univ := fun _ _ v _ ↦ Finset.mem_univ v

section Linear

variable (linear : ∃ C : ℝ, 0 < C ∧
  ∀ {V : Type u} [Fintype V] (E : Finset (Sym2 V)) (U : Finset V),
    proper E → supported E U → bound E (C * U.card))
include linear

open Filter

open scoped Classical in
/-- A uniform linear word bound on proper, supported edge families yields the
big-O decomposition statement with the same slope, by taking the entire vertex set. -/
theorem decomposition_of_linear_bound :
    ∃ f : ℕ → ℝ,
      (f =O[atTop] fun n : ℕ ↦ (n : ℝ)) ∧
      ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
        ∃ D : Finset G.Subgraph,
          (∀ H ∈ D, (H.coe.Connected ∧ H.coe.IsRegularOfDegree 2) ∨ H.coe.edgeFinset.card = 1) ∧
          IsDecomposition G D ∧ (D.card : ℝ) ≤ f (Fintype.card V) := by
  obtain ⟨C, _, hb⟩ := linear
  refine ⟨_, Asymptotics.isBigO_const_mul_self C (fun n : ℕ ↦ (n : ℝ)) atTop, ?_⟩
  intro V _ _ G
  apply decomposition_of_bound
  simpa only [Finset.card_univ] using
    hb G.edgeFinset Finset.univ (proper_edgeFinset G) (supported_univ _)

open scoped Classical in
/-- Graph-first spelling of the same result. Abstracting over `K` before
applying the test to `H.coe` selects the ordinary finite-graph neighbor
enumeration rather than `Subgraph.coeFiniteAt`. This form unfolds directly
to a statement using a separately defined predicate on finite graphs. -/
theorem decomposition_of_linear_bound_graph :
    let piece {W : Type u} [Fintype W] (K : SimpleGraph W) : Prop :=
      (K.Connected ∧ K.IsRegularOfDegree 2) ∨ K.edgeFinset.card = 1
    ∃ f : ℕ → ℝ,
      (f =O[atTop] fun n : ℕ ↦ (n : ℝ)) ∧
      ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
        ∃ D : Finset G.Subgraph, (∀ H ∈ D, piece H.coe) ∧
          IsDecomposition G D ∧ (D.card : ℝ) ≤ f (Fintype.card V) := by
  dsimp only
  convert! decomposition_of_linear_bound linear

end Linear
end EG184
