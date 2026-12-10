import Submission.Construction.Defs

/-! # The zero-exponent seed: a three-vertex path rooted at one endpoint -/

namespace TuranLift
namespace Seed

open SimpleGraph Function Finset

/-- Edge `0` goes from the root to free vertex `0`; edge `1` goes from `0` to `1`. -/
def path : Template Unit (Fin 2) (Fin 2) where
  lo e := if e = 0 then .inl () else .inr 0
  hi e := .inr e
  side := Sum.elim (fun _ => false) (fun i => decide (i = 0))

theorem path_fit : Fit path where
  root := inferInstance
  free := inferInstance
  edge := inferInstance
  counts := le_rfl
  simple := by
    intro e d h
    fin_cases e <;> fin_cases d <;> first | rfl | simp [path] at h
  proper := by intro e; fin_cases e <;> decide
  live e := Or.inr ⟨e, rfl⟩
  colors := by
    rintro (_ | _)
    · exact ⟨1, rfl⟩
    · exact ⟨0, rfl⟩
  conn := by
    intro c hc v w
    have h (u : Unit ⊕ Fin 2) : c u = c (.inr 0) := by
      rcases u with ⟨⟩ | i
      · exact hc 0
      · fin_cases i
        · rfl
        · exact (hc 1).symm
    exact (h v).trans (h w).symm

/-- The flower is a subdivided star: every vertex is within two steps of the
root, and the `2 * L` edge generators number one fewer than the vertices. -/
theorem flower_isTree (L : ℕ) : (flower path L).graph.IsTree := by
  let P := flower path L
  have branch (j : Fin L) : P.graph.Adj (.inl ()) (.inr (j, 0)) ∧
      P.graph.Adj (.inr (j, 0)) (.inr (j, 1)) :=
    ⟨⟨⟨(j, 0), rfl⟩, by simp⟩, ⟨⟨(j, 1), rfl⟩, by simp⟩⟩
  have conn : P.graph.Connected := by
    apply (connected_iff_exists_forall_reachable _).2
    refine ⟨.inl (), ?_⟩
    rintro (⟨⟩ | ⟨j, i⟩)
    · exact .refl _
    · fin_cases i
      · exact (branch j).1.reachable
      · exact (branch j).1.reachable.trans (branch j).2.reachable
  refine isTree_iff_connected_and_card.mpr
    ⟨conn, le_antisymm ?_ conn.card_vert_le_card_edgeSet_add_one⟩
  let ends (e : Fin L × Fin 2) := s(P.lo e, P.hi e)
  have sub : P.graph.edgeSet ⊆ Set.range ends := by
    rw [Pattern.graph, edgeSet_fromEdgeSet]
    exact Set.sdiff_subset
  have h := (Nat.card_mono (Set.finite_range ends) sub).trans (Finite.card_range_le ends)
  simpa [Nat.card_eq_fintype_card, Nat.add_comm] using Nat.add_le_add_right h 1

private abbrev Vertex (k : ℕ) := Unit ⊕ Fin k × Fin 2

/-- Separate the two vertices of petal zero from the old flower. -/
private def splitPetal (k : ℕ) : Vertex (k + 1) ↪ Fin 2 ⊕ Vertex k where
  toFun := Sum.elim (fun r => .inr (.inl r))
    (fun (j, i) => Fin.cases (.inl i) (fun t => .inr (.inr (t, i))) j)
  inj' := by
    apply LeftInverse.injective (g := Sum.elim (fun i => .inr (0, i))
      (Sum.map id (Prod.map Fin.succ id)))
    rintro (r | ⟨j, i⟩)
    · rfl
    · cases j using Fin.cases <;> rfl

/-- Place one more two-edge branch at the root. Both new vertices are chosen outside
all `1 + 2 * k` old images; the second is distinct from the first by adjacency. -/
private theorem place {V : Type} [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (L : ℕ) (hd : ∀ v, 2 * L ≤ G.degree v) : ∃ f : Vertex L ↪ V, ∀ j : Fin L,
      G.Adj (f (.inl ())) (f (.inr (j, 0))) ∧ G.Adj (f (.inr (j, 0))) (f (.inr (j, 1))) := by
  classical
  induction L with
  | zero =>
    have : Subsingleton (Vertex 0) := (Equiv.sumEmpty Unit (Fin 0 × Fin 2)).subsingleton
    exact ⟨⟨fun _ => Classical.arbitrary V, fun _ _ _ => Subsingleton.elim ..⟩, fun j => j.elim0⟩
  | succ k ih =>
    obtain ⟨f, hf⟩ := ih (fun v => by have := hd v; omega)
    have fresh (v : V) : ∃ w, G.Adj v w ∧ ∀ u, w ≠ f u := by
      have hcard : (univ.map f).card < (G.neighborFinset v).card := by
        simp only [card_map, card_univ, Vertex, Fintype.card_sum, Fintype.card_prod,
          Fintype.card_unit, Fintype.card_fin, card_neighborFinset_eq_degree]
        have := hd v
        omega
      obtain ⟨w, hw, hout⟩ := exists_mem_notMem_of_card_lt_card hcard
      exact ⟨w, (G.mem_neighborFinset v w).mp hw,
        fun u eq => hout (eq ▸ mem_map_of_mem f (mem_univ u))⟩
    obtain ⟨a, ha, afresh⟩ := fresh (f (.inl ()))
    obtain ⟨b, hb, bfresh⟩ := fresh a
    let p := Function.Embedding.embFinTwo hb.ne
    have sep (i : Fin 2) (u : Vertex k) : p i ≠ f u := by
      fin_cases i
      · exact afresh u
      · exact bfresh u
    let g : Fin 2 ⊕ Vertex k ↪ V := ⟨Sum.elim p f, p.injective.sumElim f.injective sep⟩
    refine ⟨(splitPetal k).trans g, ?_⟩
    intro j
    cases j using Fin.cases with
    | zero => exact ⟨ha, hb⟩
    | succ j => exact hf j

/-- A nonempty host of minimum degree at least `2 * L` contains the entire flower. -/
theorem flower_copy {V : Type} [Fintype V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (L : ℕ) (hd : ∀ v, 2 * L ≤ G.degree v) : (flower path L).graph ⊑ G := by
  obtain ⟨f, hf⟩ := place G L hd
  have edge (j : Fin L) (e : Fin 2) :
      G.Adj (f ((flower path L).lo (j, e))) (f ((flower path L).hi (j, e))) := by
    fin_cases e
    · exact (hf j).1
    · exact (hf j).2
  refine ⟨⟨⟨f, ?_⟩, f.injective⟩⟩
  rintro v w ⟨⟨⟨j, e⟩, he⟩, _⟩
  rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact edge j e
  · exact (edge j e).symm

private theorem low_degree {V : Type} [Fintype V] [Nonempty V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {L : ℕ} (hf : (flower path L).graph.Free G) : ∃ v, G.degree v < 2 * L := by
  by_contra! hd
  exact hf (flower_copy G L hd)

/-- Freeness passes to induced subgraphs, so the low-degree test gives degeneracy. -/
theorem flower_free_isDegenerate {V : Type} [Fintype V] {G : SimpleGraph V} {L : ℕ}
    (hf : (flower path L).graph.Free G) : G.IsDegenerate (2 * L) := by
  classical
  intro s hs
  have : Nonempty (s : Set V) := hs.to_subtype
  have hf' : (flower path L).graph.Free (G.induce (s : Set V)) :=
    fun h => hf (h.trans ⟨Copy.induce G _⟩)
  obtain ⟨v, hv⟩ := low_degree hf'
  refine ⟨v, v.property, ?_⟩
  refine le_trans ?_ hv.le
  rw [← card_neighborSet_eq_degree, ← Fintype.card_coe]
  have mem (w : G.neighborsWithin s v) : w.val ∈ s ∧ G.Adj v.val w.val := mem_filter.mp w.property
  apply Fintype.card_le_of_injective (fun w : G.neighborsWithin s v =>
    (⟨⟨w.val, (mem w).1⟩, (mem w).2⟩ : (G.induce (s : Set V)).neighborSet v))
  exact fun _ _ h => Subtype.ext (congrArg (fun w => w.val.val) h)

/-- Prune a low-degree vertex. The edges not incident to it lie in a flower-free
induced graph on `n` vertices, so they are bounded by the preceding extremal number. -/
theorem flower_extremal_le (L n : ℕ) :
    extremalNumber n (flower path L).graph ≤ 2 * L * n := by
  classical
  induction n with
  | zero =>
    rw [← Fintype.card_fin 0, extremalNumber_le_iff]
    intro G _ _
    exact G.card_edgeFinset_le_card_choose_two.trans (by simp)
  | succ n ih =>
    rw [← Fintype.card_fin (n + 1), extremalNumber_le_iff]
    intro G _ hf
    obtain ⟨v, hv⟩ := low_degree hf
    have hdel := card_edgeFinset_deleteIncidenceSet_le_extremalNumber hf v
    simp only [Fintype.card_fin, Nat.add_one_sub_one, card_edgeFinset_deleteIncidenceSet] at hdel
    rw [Fintype.card_fin, Nat.mul_succ]
    omega

theorem flower_upper (L : ℕ) : Upper (flower path L).graph 0 := by
  refine ⟨(2 * L : ℕ), by positivity, ?_⟩
  intro V _ G _ hf
  simp only [add_zero, Real.rpow_one]
  exact_mod_cast (card_edgeFinset_le_extremalNumber hf).trans (flower_extremal_le L (Fintype.card V))

end Seed

/-- The endpoint-rooted path has equally many free vertices and edges, and its
flowers (subdivided stars) have a linear extremal bound. -/
theorem realises_zero : TuranLift.Realises 0 := by
  refine ⟨Unit, Fin 2, Fin 2, inferInstance, inferInstance, inferInstance, Seed.path,
    Seed.path_fit, by norm_num, fun L _ => ?_⟩
  simpa using Seed.flower_upper L

end TuranLift

export TuranLift (realises_zero)
