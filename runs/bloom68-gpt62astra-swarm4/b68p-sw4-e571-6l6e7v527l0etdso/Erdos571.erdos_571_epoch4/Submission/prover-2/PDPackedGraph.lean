import Submission.PDWalk
import Submission.PDLift

/-! # The endpoint shadow of a packed family of paths

We use the actual ranges of the two endpoint maps as the two sides of the shadow.
Thus a reused endpoint contributes just one vertex. Role separation makes the
forgetful map to the host injective, and distinct oriented endpoint pairs give
distinct undirected edges. -/

namespace Erdos571

open SimpleGraph Function

/-- An oriented path family after the role separation and thinning of `pd_packing`.
The tags `x` and `y` are outside all central paths; endpoints may be shared within
each side, but internal slots are globally distinct and avoid both sides. -/
structure PDPackedData {W : Type*} [Fintype W] (G : SimpleGraph W) (x y : W)
    (L : ℕ) (ι : Type*) where
  p : ι → PDW W L
  u : ι → W
  v : ι → W
  mem_paths : ∀ i, p i ∈ pdPaths G L
  first : ∀ i, p i 0 = u i
  last : ∀ i, p i (Fin.last L) = v i
  adj_u : ∀ i, G.Adj x (u i)
  adj_v : ∀ i, G.Adj y (v i)
  avoid : ∀ i k, p i k ≠ x ∧ p i k ≠ y
  sep : ∀ i j, u i ≠ v j
  mid_inj : Injective (fun t : ι × Fin (L - 1) ↦ p t.1 (pdLiftIndex t.2))
  mid_sep : ∀ i (k : Fin (L - 1)) j, p i (pdLiftIndex k) ≠ u j ∧ p i (pdLiftIndex k) ≠ v j
  pair_inj : Injective (fun i ↦ (u i, v i))

section Shadow

variable {ι W : Type*} (u v : ι → W)

private abbrev EndVerts := Set.range u ⊕ Set.range v
private def leftEnd (i : ι) : EndVerts u v := .inl ⟨u i, i, rfl⟩
private def rightEnd (i : ι) : EndVerts u v := .inr ⟨v i, i, rfl⟩
private def endVal : EndVerts u v → W := Sum.elim Subtype.val Subtype.val
private def side : EndVerts u v → Bool := Sum.elim (fun _ ↦ false) (fun _ ↦ true)

/-- There is one undirected edge for each oriented endpoint pair. -/
private def endGraph : SimpleGraph (EndVerts u v) :=
  .fromRel (fun z z' ↦ ∃ i, z = leftEnd u v i ∧ z' = rightEnd u v i)

private lemma endGraph_proper : ∀ ⦃z z'⦄, (endGraph u v).Adj z z' → side u v z ≠ side u v z' := by
  intro z z' h
  rcases h.2 with ⟨i, rfl, rfl⟩ | ⟨i, rfl, rfl⟩
  exacts [Bool.false_ne_true, Bool.false_ne_true.symm]

/-- An oriented shadow edge has an index in the original family with the same
order of endpoints: the reverse witness from `fromRel` has the wrong color. -/
private lemma endGraph_index (e : PDEdge (endGraph u v) (side u v)) :
    ∃ i, e.val = (leftEnd u v i, rightEnd u v i) := by
  rcases e.property.1.2 with ⟨i, ha, hb⟩ | ⟨i, ha, hb⟩
  · exact ⟨i, Prod.ext ha hb⟩
  · have h := e.property.2.1
    rw [hb] at h
    contradiction

open scoped Classical in
private lemma card_le_endGraph [Fintype ι] [DecidableEq W] (hp : Injective (fun i ↦ (u i, v i))) :
    Fintype.card ι ≤ (endGraph u v).edgeFinset.card := by
  classical
  let edge (i : ι) : (endGraph u v).edgeSet :=
    ⟨s(leftEnd u v i, rightEnd u v i), ⟨Sum.inl_ne_inr, Or.inl ⟨i, rfl, rfl⟩⟩⟩
  rw [edgeFinset_card]
  apply Fintype.card_le_of_injective edge
  intro i j h
  have he : s(leftEnd u v i, rightEnd u v i) = s(leftEnd u v j, rightEnd u v j) :=
    congrArg Subtype.val h
  rcases Sym2.eq_iff.mp he with ⟨hl, hr⟩ | ⟨hrev, _⟩
  · exact hp (Prod.ext (congrArg (endVal u v) hl) (congrArg (endVal u v) hr))
  · cases hrev

private lemma card_range_le_degree [Fintype ι] [DecidableEq W] [Fintype W]
    {G : SimpleGraph W} [DecidableRel G.Adj] {z : W} (ha : ∀ i, G.Adj z (u i)) :
    Fintype.card (Set.range u) ≤ G.degree z := by
  let f (w : Set.range u) : G.neighborFinset z := ⟨w.val, by
    obtain ⟨i, hi⟩ := w.property
    exact (G.mem_neighborFinset ..).mpr (hi ▸ ha i)⟩
  calc
    _ ≤ Fintype.card ↥(G.neighborFinset z) := Fintype.card_le_of_injective f
      (fun _ _ h ↦ Subtype.ext (congrArg (fun w : G.neighborFinset z ↦ w.val) h))
    _ = _ := Fintype.card_coe _

end Shadow

/-- Lifting uses copies, not induced copies: every oriented edge of the shadow
gets a packed path, and `pd_isContained_of_shadow` handles the possible color flip. -/
private lemma endGraph_free {V W ι : Type*} [Fintype W]
    {F : SimpleGraph V} {χ : V → Bool} {L : ℕ} {G : SimpleGraph W} {x y : W}
    (hL : 0 < L) (hF : F.Connected) (hχ : ∀ ⦃v w⦄, F.Adj v w → χ v ≠ χ w)
    (hxy : x ≠ y) (P : PDPackedData G x y L ι) (hfree : (pathDens F χ L).Free G) :
    F.Free (endGraph P.u P.v) := by
  intro hc
  apply hfree
  choose idx hidx using endGraph_index P.u P.v
  have hi : Injective idx := by
    intro e e' h
    apply Subtype.ext
    rw [hidx e, hidx e', h]
  have ho : Injective (endVal P.u P.v) := by
    apply Subtype.val_injective.sumElim Subtype.val_injective
    rintro ⟨_, i, rfl⟩ ⟨_, j, rfl⟩
    exact P.sep i j
  let tag (b : Bool) := bif b then y else x
  have ht : Injective tag := by
    intro b c h
    cases b <;> cases c <;> first | rfl | exact (hxy h).elim | exact (hxy h.symm).elim
  have apart (i : ι) (k : Fin (L + 1)) (b : Bool) : P.p i k ≠ tag b := by
    cases b
    exacts [(P.avoid i k).1, (P.avoid i k).2]
  refine pd_isContained_of_shadow hL hF hχ (endGraph_proper P.u P.v) hc
    (endVal P.u P.v) tag ho ht ?_ ?_ (fun e ↦ P.p (idx e)) ?_ ?_ ?_ ?_ ?_ ?_
  · rintro (⟨_, i, rfl⟩ | ⟨_, i, rfl⟩) b
    · change P.u i ≠ tag b
      rw [← P.first i]
      exact apart i 0 b
    · change P.v i ≠ tag b
      rw [← P.last i]
      exact apart i (Fin.last L) b
  · rintro (⟨_, i, rfl⟩ | ⟨_, i, rfl⟩)
    exacts [(P.adj_u i).symm, (P.adj_v i).symm]
  · intro e
    rw [hidx e]
    exact P.first (idx e)
  · intro e
    rw [hidx e]
    exact P.last (idx e)
  · intro e j
    exact mem_pdWalks.mp (mem_pdPaths.mp (P.mem_paths (idx e))).1 j
  · exact P.mid_inj.comp (hi.prodMap injective_id)
  · rintro e k (⟨_, i, rfl⟩ | ⟨_, i, rfl⟩)
    exacts [(P.mid_sep (idx e) k i).1, (P.mid_sep (idx e) k i).2]
  · exact fun e k b ↦ apart (idx e) (pdLiftIndex k) b

/-- In a host excluding the path-densification, a packed family contributes
no more edges than the extremal number for `F` on the actual endpoint values. -/
theorem pd_bound_of_pathfamily {V W ι : Type*} [Fintype W] [DecidableEq W] [Fintype ι]
    {F : SimpleGraph V} {χ : V → Bool} {L : ℕ} {G : SimpleGraph W} [DecidableRel G.Adj]
    {x y : W} (hL : 0 < L) (hF : F.Connected) (hχ : ∀ ⦃v w⦄, F.Adj v w → χ v ≠ χ w)
    (hxy : x ≠ y) (P : PDPackedData G x y L ι) (hfree : (pathDens F χ L).Free G) :
    ∃ m ≤ G.degree x + G.degree y, Fintype.card ι ≤ extremalNumber m F := by
  classical
  refine ⟨Fintype.card (EndVerts P.u P.v), ?_, ?_⟩
  · rw [Fintype.card_sum]
    exact add_le_add (card_range_le_degree P.u P.adj_u) (card_range_le_degree P.v P.adj_v)
  · exact (card_le_endGraph P.u P.v P.pair_inj).trans
      (card_edgeFinset_le_extremalNumber (endGraph_free hL hF hχ hxy P hfree))

end Erdos571
