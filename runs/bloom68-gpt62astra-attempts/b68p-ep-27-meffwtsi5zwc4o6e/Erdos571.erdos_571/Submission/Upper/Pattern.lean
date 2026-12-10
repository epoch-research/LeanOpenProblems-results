import Submission.Upper.Defs

/-! # Lifting copies of pattern graphs to their expansions -/
namespace TuranLift
open SimpleGraph Function

variable {W E W' E' : Type}

/-- An edge ID presents one unordered, non-loop edge, and every edge is so presented. -/
private noncomputable def edgeEquiv (P : Pattern W E) (hs : P.Simple) (hp : P.Proper) :
    E ≃ P.graph.edgeSet :=
  Equiv.ofBijective
    (fun e => ⟨s(P.lo e, P.hi e), P.graph.mem_edgeSet.mpr ⟨⟨e, rfl⟩, fun h => hp e (congrArg P.side h)⟩⟩) (by
      constructor
      · intro e d he
        exact hs (congrArg Subtype.val he)
      · rintro ⟨z, hz⟩
        rw [Pattern.graph, edgeSet_fromEdgeSet] at hz
        obtain ⟨e, rfl⟩ := hz.1
        exact ⟨e, rfl⟩)

/-- Counting edges in the presented graph counts edge IDs, without multiplicities or loops. -/
theorem card_edges_graph [Fintype W] [Fintype E] (Q : Pattern W E) [Fintype Q.graph.edgeSet]
    (hs : Q.Simple) (hp : Q.Proper) : Q.graph.edgeFinset.card = Fintype.card E :=
  (edgeFinset_card (G := Q.graph)).trans (Fintype.card_congr (edgeEquiv Q hs hp).symm)

/-- Transport edge IDs through the copy. Each transported edge also has an orientation
bit telling whether the copy interchanges the designated endpoints. -/
private theorem lift_edges {P : Pattern W E} {Q : Pattern W' E'} (f : P.graph.Copy Q.graph)
    (ps : P.Simple) (pp : P.Proper) (qs : Q.Simple) (qp : Q.Proper) :
    ∃ g : E ↪ E', ∃ flip : E → Bool,
      (∀ e, f (P.lo e) = (bif flip e then Q.hi (g e) else Q.lo (g e))) ∧
      (∀ e, f (P.hi e) = (bif flip e then Q.lo (g e) else Q.hi (g e))) := by
  let a := edgeEquiv P ps pp
  let b := edgeEquiv Q qs qp
  let g := (a.toEmbedding.trans f.mapEdgeSet).trans b.symm.toEmbedding
  have hg (e : E) : s(f (P.lo e), f (P.hi e)) = s(Q.lo (g e), Q.hi (g e)) :=
    congrArg Subtype.val (b.apply_symm_apply (f.mapEdgeSet (a e))).symm
  have hor (e : E) : ∃ r : Bool,
      f (P.lo e) = (bif r then Q.hi (g e) else Q.lo (g e)) ∧
      f (P.hi e) = (bif r then Q.lo (g e) else Q.hi (g e)) := by
    rcases Sym2.eq_iff.mp (hg e) with h | h
    · exact ⟨false, h⟩
    · exact ⟨true, h⟩
  choose flip hlo hhi using hor
  exact ⟨g, flip, hlo, hhi⟩

/-- Use the same orientation on the interior positions and on the whole strand. -/
private def order {n : ℕ} (flip : Bool) : Fin n ≃ Fin n :=
  bif flip then Fin.revPerm else Equiv.refl _

private def interior {h : ℕ} (g : E ↪ E') (flip : E → Bool) : E × Fin h ↪ E' × Fin h where
  toFun p := (g p.1, order (flip p.1) p.2)
  inj' := by
    rintro ⟨e,i⟩ ⟨d,j⟩ he
    obtain rfl := g.injective (congrArg Prod.fst he)
    exact congrArg (Prod.mk e) ((order (flip e)).injective (congrArg Prod.snd he))

private def expandMap {h : ℕ} (b : Bool ≃ Bool) (f : W ↪ W') (g : E ↪ E') (flip : E → Bool) :
    EV W E h ↪ EV W' E' h :=
  b.toEmbedding.sumMap (f.sumMap (interior g flip))

private theorem map_strand {P : Pattern W E} {Q : Pattern W' E'} {h : ℕ}
    (b : Bool ≃ Bool) (f : W ↪ W') (g : E ↪ E') (flip : E → Bool) (e : E)
    (lo : f (P.lo e) = (bif flip e then Q.hi (g e) else Q.lo (g e)))
    (hi : f (P.hi e) = (bif flip e then Q.lo (g e) else Q.hi (g e))) (j : Fin (h+2)) :
    expandMap b f g flip (P.strand h e j) = Q.strand h (g e) (order (flip e) j) := by
  cases j using Fin.cases with
  | zero =>
    change (Sum.inr (.inl (f (P.lo e))) : EV W' E' h) = _
    rw [lo]
    cases flip e <;> simp [order, Pattern.strand, chain]
  | succ j =>
    cases j using Fin.lastCases with
    | last =>
      simp only [Pattern.strand, chain, Fin.cons_succ, Fin.snoc_last]
      change (Sum.inr (.inl (f (P.hi e))) : EV W' E' h) = _
      rw [hi]
      cases flip e <;> simp [order]
    | cast i =>
      simp only [Pattern.strand, chain, Fin.cons_succ, Fin.snoc_castSucc]
      change (Sum.inr (.inr (g e, order (flip e) i)) : EV W' E' h) = _
      cases flip e <;> simp [order, Fin.rev_succ, Fin.rev_castSucc, Fin.castSucc_succ]

/-- For an embedding of vertices, it suffices to check the unordered edge generators:
nonloops in the source cannot become loops. -/
private theorem fromEdgeSet_lift {V V' : Type} {s : Set (Sym2 V)} {t : Set (Sym2 V')}
    (F : V ↪ V') (hm : ∀ e ∈ s, Sym2.map F e ∈ t) : fromEdgeSet s ⊑ fromEdgeSet t := by
  refine ⟨⟨⟨F, ?_⟩, F.injective⟩⟩
  intro v w hvw
  exact ⟨hm s(v,w) hvw.1, F.injective.ne hvw.2⟩

/-- A hub copy lifts to a copy of expansions at the same strand length. Rigidity gives a
single permutation of the pivots, while reversal of a strand is chosen edge by edge. -/
theorem expanded_mono [Fintype W] [Fintype E] [Fintype W'] [Fintype E']
    (P : Pattern W E) (Q : Pattern W' E') (h : ℕ)
    (ps : P.Simple) (pp : P.Proper) (pr : P.Rigid) (qs : Q.Simple) (qp : Q.Proper)
    (hc : P.graph ⊑ Q.graph) : P.expanded h ⊑ Q.expanded h := by
  obtain ⟨f⟩ := hc
  obtain ⟨g, flip, hlo, hhi⟩ := lift_edges f ps pp qs qp
  have proper (e : E) : Q.side (f (P.lo e)) ≠ Q.side (f (P.hi e)) := by
    rw [hlo, hhi]
    cases flip e with
    | false => exact qp (g e)
    | true => exact (qp (g e)).symm
  obtain ⟨b, hb⟩ := pr (Q.side ∘ f) proper
  let F : EV W E h ↪ EV W' E' h := expandMap b f.toEmbedding g flip
  have hs (e : E) (j : Fin (h+2)) : F (P.strand h e j) = Q.strand h (g e) (order (flip e) j) :=
    map_strand b f.toEmbedding g flip e (hlo e) (hhi e) j
  apply fromEdgeSet_lift F
  rintro _ (⟨w, rfl⟩ | ⟨⟨e,i⟩, rfl⟩)
  · left
    exact ⟨f w, congrArg (fun c => s((Sum.inl c : EV W' E' h), Sum.inr (.inl (f w)))) (hb w)⟩
  · right
    rw [Sym2.map_mk, hs, hs]
    cases flip e with
    | false => exact ⟨(g e, i), rfl⟩
    | true =>
      refine ⟨(g e, i.rev), ?_⟩
      simp only [order, cond_true, Fin.revPerm_apply, Fin.rev_castSucc, Fin.rev_succ]
      exact Sym2.eq_swap

/-- An upper bound for forbidding a graph also applies when forbidding one of its subgraphs. -/
theorem upper_mono {H : SimpleGraph W} {H' : SimpleGraph W'} {β : ℝ} (hc : H ⊑ H')
    (hH' : Upper H' β) : Upper H β := by
  obtain ⟨C, hC, hb⟩ := hH'
  refine ⟨C, hC, ?_⟩
  intro V _ G _ hfree
  exact hb V G (fun h => hfree (hc.trans h))

/-- The uniform graph-by-graph upper bound is exactly a uniform bound on extremal numbers. -/
theorem upper_graph_eq_extremal (H : SimpleGraph W) (β : ℝ) :
    Upper H β ↔ ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      (extremalNumber n H : ℝ) ≤ C * (n : ℝ)^(1+β) := by
  constructor
  · rintro ⟨C, hC, hb⟩
    refine ⟨C, hC, fun n => ?_⟩
    conv_lhs => rw [← Fintype.card_fin n]
    apply (extremalNumber_le_iff_of_nonneg H (by positivity)).2
    intro G _ hfree
    simpa only [Fintype.card_fin] using hb (Fin n) G hfree
  · rintro ⟨C, hC, hb⟩
    refine ⟨C, hC, ?_⟩
    intro V _ G _ hfree
    exact (Nat.cast_le.mpr (card_edgeFinset_le_extremalNumber hfree)).trans (hb _)

end TuranLift
