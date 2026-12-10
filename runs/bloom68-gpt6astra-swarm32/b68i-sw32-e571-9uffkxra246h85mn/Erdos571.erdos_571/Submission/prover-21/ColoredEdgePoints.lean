import FormalConjecturesUtil

/-!
# Colored edges as distinct polynomial evaluation points

An edge joining a false-tagged vertex to a true-tagged vertex canonically
encodes an ordered pair. For vector vertices, this pair is an evaluation point
on the disjoint union of the coordinate types.
-/

namespace Erdos571.ColoredEdgePoints

open SimpleGraph Finset

variable {X σ K : Type*}

/-- The complete graph between the two Boolean color classes. -/
def crossGraph (X : Type*) : SimpleGraph (Bool × X) where
  Adj u v := u.1 ≠ v.1
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h rfl⟩

/-- Orient a colored edge from false to true. -/
def edgeOfPair (p : X × X) : (crossGraph X).edgeSet :=
  ⟨s((false, p.1), (true, p.2)), by change false ≠ true; decide⟩

lemma edgeOfPair_injective : Function.Injective (edgeOfPair : X × X → (crossGraph X).edgeSet) := by
  intro p q hpq
  have he : s((false, p.1), (true, p.2)) = s((false, q.1), (true, q.2)) :=
    congrArg Subtype.val hpq
  rcases Sym2.eq_iff.mp he with ⟨hl, hr⟩ | ⟨hl, hr⟩
  · exact Prod.ext (congrArg (fun z : Bool × X => z.2) hl)
      (congrArg (fun z : Bool × X => z.2) hr)
  · have := congrArg Prod.fst hl
    cases this

lemma edgeOfPair_surjective : Function.Surjective (edgeOfPair : X × X → (crossGraph X).edgeSet) := by
  rintro ⟨e, he⟩
  obtain ⟨u, v⟩ := e
  obtain ⟨a, x⟩ := u
  obtain ⟨b, y⟩ := v
  change a ≠ b at he
  cases a <;> cases b
  · exact (he rfl).elim
  · exact ⟨(x, y), rfl⟩
  · exact ⟨(y, x), Subtype.ext Sym2.eq_swap⟩
  · exact (he rfl).elim

/-- The endpoints of a properly colored unordered edge, in canonical color order. -/
noncomputable def edgeEquiv (X : Type*) : (crossGraph X).edgeSet ≃ X × X :=
  (Equiv.ofBijective edgeOfPair ⟨edgeOfPair_injective, edgeOfPair_surjective⟩).symm

@[simp] lemma edgeEquiv_edgeOfPair (p : X × X) : edgeEquiv X (edgeOfPair p) = p :=
  (Equiv.ofBijective edgeOfPair ⟨edgeOfPair_injective, edgeOfPair_surjective⟩).symm_apply_apply p

/-- Each colored vector edge is a distinct polynomial evaluation point. -/
noncomputable def pointEquiv (σ K : Type*) :
    (crossGraph (σ → K)).edgeSet ≃ ((σ ⊕ σ) → K) :=
  (edgeEquiv (σ → K)).trans (Equiv.sumArrowEquivProdArrow σ σ K).symm

@[simp] lemma pointEquiv_edgeOfPair (x y : σ → K) :
    pointEquiv σ K (edgeOfPair (x, y)) = Sum.elim x y := by
  simp only [pointEquiv, Equiv.trans_apply, edgeEquiv_edgeOfPair]
  ext i
  cases i <;> rfl

lemma pointEquiv_mk (u v : Bool × (σ → K)) (h : u.1 ≠ v.1) :
    pointEquiv σ K (⟨s(u, v), h⟩ : (crossGraph (σ → K)).edgeSet) =
      if u.1 then Sum.elim v.2 u.2 else Sum.elim u.2 v.2 := by
  obtain ⟨a, x⟩ := u
  obtain ⟨b, y⟩ := v
  cases a <;> cases b
  · exact (h rfl).elim
  · exact pointEquiv_edgeOfPair x y
  · have he : (⟨s((true, x), (false, y)), h⟩ : (crossGraph (σ → K)).edgeSet) =
        edgeOfPair (y, x) := Subtype.ext Sym2.eq_swap
    rw [he, pointEquiv_edgeOfPair]
    rfl
  · exact (h rfl).elim

/-- The evaluation points indexed by an arbitrary finite collection of cross edges. -/
noncomputable def evaluationEmbedding (E : Finset (Sym2 (Bool × (σ → K))))
    (hE : ∀ e ∈ E, e ∈ (crossGraph (σ → K)).edgeSet) :
    E ↪ ((σ ⊕ σ) → K) where
  toFun e := pointEquiv σ K ⟨e.1, hE e.1 e.2⟩
  inj' e f h := by
    apply Subtype.ext
    exact congrArg (fun z : (crossGraph (σ → K)).edgeSet => z.val)
      ((pointEquiv σ K).injective h)

noncomputable def evaluationPoints (E : Finset (Sym2 (Bool × (σ → K))))
    (hE : ∀ e ∈ E, e ∈ (crossGraph (σ → K)).edgeSet) :
    Finset ((σ ⊕ σ) → K) :=
  E.attach.map (evaluationEmbedding E hE)

@[simp] lemma card_evaluationPoints (E : Finset (Sym2 (Bool × (σ → K))))
    (hE : ∀ e ∈ E, e ∈ (crossGraph (σ → K)).edgeSet) :
    (evaluationPoints E hE).card = E.card := by
  simp [evaluationPoints]

/-- Coordinate labels for a finite family of tagged vector vertices. -/
def coordinateValue (S : Finset (Bool × (σ → K))) (z : S × σ) : K := z.1.val.2 z.2

lemma card_coordinate_labels [Fintype σ] (S : Finset (Bool × (σ → K))) :
    Fintype.card (S × σ) = S.card * Fintype.card σ := by simp

/-- Each edge-evaluation coordinate is one of the listed vertex coordinates. -/
lemma point_coordinate_mem_range (S : Finset (Bool × (σ → K)))
    (e : (crossGraph (σ → K)).edgeSet)
    (he : ∀ v ∈ e.val, v ∈ S) (i : σ ⊕ σ) :
    pointEquiv σ K e i ∈ Set.range (coordinateValue S) := by
  obtain ⟨e, hecross⟩ := e
  obtain ⟨u, v⟩ := e
  have hu : u ∈ S := he u (by simp)
  have hv : v ∈ S := he v (by simp)
  change u.1 ≠ v.1 at hecross
  change pointEquiv σ K (⟨s(u, v), hecross⟩ : (crossGraph (σ → K)).edgeSet) i ∈ _
  rw [pointEquiv_mk u v hecross]
  cases hcolor : u.1 <;> cases i <;> simp only [hcolor, Bool.false_eq_true,
    eq_self_iff_true, ↓reduceIte, Sum.elim_inl, Sum.elim_inr]
  · exact ⟨(⟨u, hu⟩, _), rfl⟩
  · exact ⟨(⟨v, hv⟩, _), rfl⟩
  · exact ⟨(⟨v, hv⟩, _), rfl⟩
  · exact ⟨(⟨u, hu⟩, _), rfl⟩


/-- A color-respecting embedding sends each source edge to a cross edge. -/
lemma mapped_edge_cross {U : Type*} [Fintype U]
    (T : SimpleGraph U) [DecidableRel T.Adj] (f : U ↪ Bool × X)
    (hf : ∀ u v, T.Adj u v → (f u).1 ≠ (f v).1)
    (e : Sym2 (Bool × X)) (he : e ∈ T.edgeFinset.map f.sym2Map) :
    e ∈ (crossGraph X).edgeSet := by
  obtain ⟨e₀, he₀, rfl⟩ := Finset.mem_map.mp he
  obtain ⟨u, v⟩ := e₀
  change (f u).1 ≠ (f v).1
  apply hf u v
  simpa only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] using he₀

/-- Every endpoint of a mapped source edge is a mapped source vertex. -/
lemma mapped_edge_endpoint {U Y : Type*} [Fintype U] (f : U ↪ Y)
    (E : Finset (Sym2 U)) {e : Sym2 Y} (he : e ∈ E.map f.sym2Map)
    {y : Y} (hy : y ∈ e) : y ∈ Finset.univ.map f := by
  obtain ⟨e, he, rfl⟩ := Finset.mem_map.mp he
  rw [Function.Embedding.sym2Map_apply, Sym2.mem_map] at hy
  obtain ⟨x, hx, hxy⟩ := hy
  exact Finset.mem_map.mpr ⟨x, Finset.mem_univ _, hxy⟩

/-- These properties pass to arbitrary finite overlapping unions of copies. -/
lemma union_edges_cross {U I : Type*} [Fintype U] [DecidableEq (Sym2 (Bool × X))]
    (T : SimpleGraph U) [DecidableRel T.Adj] (s : Finset I) (f : I → U ↪ Bool × X)
    (hf : ∀ i ∈ s, ∀ u v, T.Adj u v → (f i u).1 ≠ (f i v).1) :
    ∀ e ∈ s.biUnion (fun i => T.edgeFinset.map (f i).sym2Map),
      e ∈ (crossGraph X).edgeSet := by
  intro e he
  obtain ⟨i, hi, he⟩ := Finset.mem_biUnion.mp he
  exact mapped_edge_cross T (f i) (hf i hi) e he

lemma union_edge_endpoints {U I Y : Type*} [Fintype U] [DecidableEq Y]
    (s : Finset I) (E : Finset (Sym2 U)) (f : I → U ↪ Y) :
    ∀ e ∈ s.biUnion (fun i => E.map (f i).sym2Map), ∀ y ∈ e,
      y ∈ s.biUnion (fun i => Finset.univ.map (f i)) := by
  intro e he y hy
  obtain ⟨i, hi, he⟩ := Finset.mem_biUnion.mp he
  exact Finset.mem_biUnion.mpr ⟨i, hi, mapped_edge_endpoint (f i) E he hy⟩

end Erdos571.ColoredEdgePoints
