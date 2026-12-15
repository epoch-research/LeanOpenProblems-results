import Submission.RootedPower.AlgebraicHost
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Combinatorics.SimpleGraph.Extremal.Basic

/-!
# Graph interpretation of the algebraic host

A `SimpleGraph.Copy` induces its own proper colouring, with independent flips on
components allowed. Multiplying the guards over all proper colourings gives a
bound on ordinary rooted graph copies. It rules out arbitrary union witnesses
and, in particular, the disjoint rooted power.
-/

namespace Erdos571Rooted

noncomputable section

open Function MvPolynomial SimpleGraph

universe u v w

section Host

variable {K : Type*} [Field K] {a b d : ℕ}

/-- The bipartite host with one edge when all polynomial tests vanish. -/
def algebraicGraph (c : CoeffIndex a b d → K) : SimpleGraph (HostVertex K b) where
  Adj x y := match x, y with
    | .inl x, .inr y | .inr y, .inl x => EdgeVanishing c x y
    | _, _ => False
  symm := ⟨by intro x y h; cases x <;> cases y <;> exact h⟩
  loopless := ⟨by intro x; cases x <;> exact id⟩

@[simp] theorem algebraicGraph_adj_inl_inr (c : CoeffIndex a b d → K) (x y : Fin b → K) :
    (algebraicGraph c).Adj (.inl x) (.inr y) ↔ EdgeVanishing c x y := Iff.rfl

@[simp] theorem algebraicGraph_adj_inr_inl (c : CoeffIndex a b d → K) (x y : Fin b → K) :
    (algebraicGraph c).Adj (.inr y) (.inl x) ↔ EdgeVanishing c x y := Iff.rfl

theorem algebraicGraph_bipartite (c : CoeffIndex a b d → K) : (algebraicGraph c).IsBipartite := by
  let L := Set.range (Sum.inl : (Fin b → K) → HostVertex K b)
  let R := Set.range (Sum.inr : (Fin b → K) → HostVertex K b)
  have h : (algebraicGraph c).IsBipartiteWith L R := by
    refine ⟨?_, ?_⟩
    · rw [Set.disjoint_left]
      rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
      cases hy
    · rintro (x | x) (y | y) h
      · exact False.elim h
      · exact Or.inl ⟨⟨x, rfl⟩, ⟨y, rfl⟩⟩
      · exact Or.inr ⟨⟨x, rfl⟩, ⟨y, rfl⟩⟩
      · exact False.elim h
  exact h.isBipartite

theorem algebraicGraph_adj_side_ne (c : CoeffIndex a b d → K) {x y : HostVertex K b}
    (h : (algebraicGraph c).Adj x y) : vertexSide x ≠ vertexSide y := by
  cases x <;> cases y <;> simp_all [algebraicGraph, vertexSide]

theorem edgeVanishing_of_adj (c : CoeffIndex a b d → K) {x y : HostVertex K b}
    (h : (algebraicGraph c).Adj x y) (hx : vertexSide x = false) (hy : vertexSide y = true) :
    EdgeVanishing c (vertexVector x) (vertexVector y) := by
  cases x <;> cases y <;> simp_all [algebraicGraph, vertexSide, vertexVector]

/-- An edge of the algebraic host corresponds to exactly one ordered pair of vectors. -/
def algebraicEdgeEquiv (c : CoeffIndex a b d → K) :
    {p : (Fin b → K) × (Fin b → K) // EdgeVanishing c p.1 p.2} ≃ (algebraicGraph c).edgeSet := by
  classical
  let f (p : {p : (Fin b → K) × (Fin b → K) // EdgeVanishing c p.1 p.2}) :
      (algebraicGraph c).edgeSet :=
    ⟨s(Sum.inl p.val.1, Sum.inr p.val.2), (mem_edgeSet _).2 p.property⟩
  apply Equiv.ofBijective f
  constructor
  · intro p q h
    have he := Sym2.eq_iff.1 (congrArg Subtype.val h)
    rcases he with ⟨h₁, h₂⟩ | ⟨h₁, _⟩
    · exact Subtype.ext (Prod.ext (Sum.inl.inj h₁) (Sum.inr.inj h₂))
    · cases h₁
  · rintro ⟨e, he⟩
    refine Sym2.inductionOn e (fun x y he ↦ ?_) he
    have hadj := (mem_edgeSet (algebraicGraph c)).1 he
    rcases x with x | x <;> rcases y with y | y
    · exact False.elim hadj
    · exact ⟨⟨(x, y), hadj⟩, rfl⟩
    · exact ⟨⟨(y, x), hadj⟩, Subtype.ext Sym2.eq_swap⟩
    · exact False.elim hadj

open scoped Classical in
theorem card_algebraicGraph_edges [Fintype K] (c : CoeffIndex a b d → K) :
    Nat.card (algebraicGraph c).edgeSet =
      ((Finset.univ : Finset ((Fin b → K) × (Fin b → K))).filter
        (fun p ↦ EdgeVanishing c p.1 p.2)).card := by
  classical
  rw [← Nat.card_congr (algebraicEdgeEquiv c)]
  let S := (Finset.univ : Finset ((Fin b → K) × (Fin b → K))).filter (fun p ↦ EdgeVanishing c p.1 p.2)
  let e : {p : (Fin b → K) × (Fin b → K) // EdgeVanishing c p.1 p.2} ≃ S :=
    Equiv.subtypeEquivRight (fun p ↦ by simp [S])
  change _ = S.card
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]

omit [Field K] in
theorem card_hostVertex [Finite K] : Nat.card (HostVertex K b) = 2 * Nat.card K ^ b := by
  rw [Nat.card_sum, Nat.card_fun, Nat.card_fin, two_mul]

end Host

section RootedCopies

variable {α : Type u} [DecidableEq α]

/-- Ordinary injective graph copies which extend a prescribed assignment of the labelled roots. -/
abbrev RootedCopyFiber {β : Type*} (R : Finset α) (T : SimpleGraph α) (G : SimpleGraph β)
    (roots : R → β) := {f : Copy T G // ∀ x : R, f x = roots x}

omit [DecidableEq α] in
/-- Copies with arbitrary overlap outside the prescribed roots also witness a
forbidden configuration. No disjointness of the images is used. -/
theorem free_of_rootedCopy_bound {β γ : Type*} (R : Finset α) (T : SimpleGraph α)
    (U : SimpleGraph β) (G : SimpleGraph γ) {s : ℕ} (ρ : R → β)
    (witness : Fin s ↪ RootedCopyFiber R T U ρ)
    (hbound : ∀ roots : R → γ, Finite (RootedCopyFiber R T G roots) ∧ Nat.card (RootedCopyFiber R T G roots) < s) :
    U.Free G := by
  rintro ⟨f⟩
  let g (i : Fin s) : RootedCopyFiber R T G (f ∘ ρ) :=
    ⟨f.comp (witness i).val, fun x ↦ congrArg f ((witness i).property x)⟩
  have hg : Injective g := by
    intro i j h
    apply witness.injective
    apply Subtype.ext
    apply Copy.ext
    intro x
    exact f.injective (congrArg (fun p : RootedCopyFiber R T G (f ∘ ρ) ↦ p.val x) h)
  obtain ⟨hfinite, hcard⟩ := hbound (f ∘ ρ)
  have := Nat.card_le_card_of_injective g hg
  rw [Nat.card_fin] at this
  exact (not_lt_of_ge this) hcard

/-- A single rooted power: the nonroots of different copies are disjoint and
labelled roots are identified. Adjacency is the union of the copy adjacencies. -/
def rootedPower (R : Finset α) (T : SimpleGraph α) (s : ℕ) : SimpleGraph (Occurrence R s) where
  Adj x y := ∃ i : Fin s, ∃ u v, T.Adj u v ∧ occurrence R i u = x ∧ occurrence R i v = y
  symm := ⟨by
    rintro x y ⟨i, u, v, huv, rfl, rfl⟩
    exact ⟨i, v, u, huv.symm, rfl, rfl⟩⟩
  loopless := ⟨by
    rintro x ⟨i, u, v, huv, hu, hv⟩
    apply huv.ne
    simpa only [occurrenceVertex_occurrence] using congrArg occurrenceVertex (hu.trans hv.symm)⟩

/-- The source colouring induces a colouring of every disjoint rooted power. -/
theorem rootedPower_bipartite (R : Finset α) (T : SimpleGraph α) (s : ℕ) (h : T.IsBipartite) :
    (rootedPower R T s).IsBipartite := by
  obtain ⟨f, hf⟩ := h
  refine ⟨f ∘ occurrenceVertex, ?_⟩
  rintro _ _ ⟨i, x, y, hxy, rfl, rfl⟩
  simpa only [Function.comp_apply, occurrenceVertex_occurrence] using hf hxy

/-- The copy with a given nonroot label in a disjoint rooted power. -/
def powerCopy (R : Finset α) (T : SimpleGraph α) {s : ℕ} (i : Fin s) :
    RootedCopyFiber R T (rootedPower R T s) Sum.inl := by
  refine ⟨⟨⟨occurrence R i, fun h ↦ ⟨i, _, _, h, rfl, rfl⟩⟩, ?_⟩, ?_⟩
  · intro x y he
    change occurrence R i x = occurrence R i y at he
    simpa only [occurrenceVertex_occurrence] using congrArg occurrenceVertex he
  · intro x
    change occurrence R i x = Sum.inl x
    simp [occurrence, x.property]

theorem powerCopy_injective (R : Finset α) (T : SimpleGraph α) {s : ℕ}
    (hA : Nonempty (Nonroot R)) : Injective (powerCopy R T (s := s)) := by
  obtain ⟨x⟩ := hA
  intro i j he
  have h := congrArg (fun f : RootedCopyFiber R T (rootedPower R T s) Sum.inl ↦ f.val x.val) he
  change occurrence R i x.val = occurrence R j x.val at h
  simpa [occurrence, x.property] using h

end RootedCopies

section OrientedGraph

variable {α : Type u} [Fintype α] [DecidableEq α]

/-- Graph balance expressed without choosing a colouring or orientation. -/
def GraphBalanced (R : Finset α) (T : SimpleGraph α) : Prop :=
  ∀ S : Finset α, Disjoint S R → Nat.card T.edgeSet * S.card ≤
    nonrootCount R * Nat.card {e : T.edgeSet // ∃ x ∈ S, x ∈ e.val}

abbrev ProperColoring (T : SimpleGraph α) := {χ : α → Bool // ∀ ⦃x y⦄, T.Adj x y → χ x ≠ χ y}

/-- All edges in the unique orientation specified by a proper two-colouring. -/
def orientedEdges (T : SimpleGraph α) (χ : α → Bool) : Finset (α × α) := by
  classical
  exact Finset.univ.filter (fun e ↦ T.Adj e.1 e.2 ∧ χ e.1 = false ∧ χ e.2 = true)

omit [DecidableEq α] in
@[simp] theorem mem_orientedEdges {T : SimpleGraph α} {χ : α → Bool} {x y : α} :
    (x, y) ∈ orientedEdges T χ ↔ T.Adj x y ∧ χ x = false ∧ χ y = true := by
  classical
  simp [orientedEdges]

omit [DecidableEq α] in
theorem oriented_orientedEdges (T : SimpleGraph α) (χ : α → Bool) : Oriented χ (orientedEdges T χ) :=
  fun ⟨_x, _y⟩ he ↦ (mem_orientedEdges.1 he).2

/-- Erasing the colour orientation reindexes the original undirected edges. -/
def orientedEdgeEquiv (T : SimpleGraph α) (χ : ProperColoring T) : (orientedEdges T χ.val) ≃ T.edgeSet := by
  classical
  let f (e : orientedEdges T χ.val) : T.edgeSet :=
    ⟨s(e.val.1, e.val.2), (mem_edgeSet T).2 (mem_orientedEdges.1 e.property).1⟩
  apply Equiv.ofBijective f
  constructor
  · intro e e' he
    rcases Sym2.eq_iff.1 (congrArg Subtype.val he) with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact Subtype.ext (Prod.ext h₁ h₂)
    · have h := (oriented_orientedEdges T χ.val _ e.property).1
      rw [h₁, (oriented_orientedEdges T χ.val _ e'.property).2] at h
      contradiction
  · rintro ⟨e, he⟩
    refine Sym2.inductionOn e (fun x y he ↦ ?_) he
    have hxy : T.Adj x y := (mem_edgeSet T).1 he
    have hχ : χ.val x ≠ χ.val y := χ.property hxy
    cases hx : χ.val x <;> cases hy : χ.val y
    · exact False.elim (hχ (hx.trans hy.symm))
    · exact ⟨⟨(x, y), mem_orientedEdges.2 ⟨hxy, hx, hy⟩⟩, rfl⟩
    · exact ⟨⟨(y, x), mem_orientedEdges.2 ⟨hxy.symm, hy, hx⟩⟩, Subtype.ext Sym2.eq_swap⟩
    · exact False.elim (hχ (hx.trans hy.symm))

omit [DecidableEq α] in
theorem card_orientedEdges (T : SimpleGraph α) (χ : ProperColoring T) :
    (orientedEdges T χ.val).card = Nat.card T.edgeSet := by
  rw [← Nat.card_congr (orientedEdgeEquiv T χ), Nat.card_eq_fintype_card, Fintype.card_coe]

/-- The balance hypothesis transfers to the finite ordered-edge interface. -/
theorem GraphBalanced.oriented {R : Finset α} {T : SimpleGraph α}
    (h : GraphBalanced R T) (χ : ProperColoring T) : Balanced R (orientedEdges T χ.val) := by
  classical
  intro S hSR
  rw [card_orientedEdges T χ]
  let P (e : α × α) := e.1 ∈ S ∨ e.2 ∈ S
  let E := orientedEdges T χ.val
  let F := E.filter P
  let e₁ : F ≃ {e : E // P e.val} :=
    { toFun := fun p ↦ ⟨⟨p.val, (Finset.mem_filter.1 p.property).1⟩, (Finset.mem_filter.1 p.property).2⟩
      invFun := fun p ↦ ⟨p.val.val, Finset.mem_filter.2 ⟨p.val.property, p.property⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let e₂ : {e : E // P e.val} ≃ {e : T.edgeSet // ∃ x ∈ S, x ∈ e.val} := by
    refine Equiv.subtypeEquiv (orientedEdgeEquiv T χ) (fun z ↦ ?_)
    change P z.val ↔ ∃ x ∈ S, x ∈ s(z.val.1, z.val.2)
    simp only [P, Sym2.mem_iff]
    exact ⟨fun h ↦ h.elim (fun h₁ ↦ ⟨_, h₁, Or.inl rfl⟩) (fun h₂ ↦ ⟨_, h₂, Or.inr rfl⟩),
      by rintro ⟨x, hx, rfl | rfl⟩; exact Or.inl hx; exact Or.inr hx⟩
  have he := Nat.card_congr (e₁.trans e₂)
  rw [Nat.card_eq_fintype_card, Fintype.card_coe] at he
  change Nat.card T.edgeSet * S.card ≤ nonrootCount R * F.card
  rw [he]
  exact h S hSR

/-- Every nonroot is incident with an edge if there is any edge. Choosing one
incident edge per nonroot embeds the nonroots into the set of edge endpoints. -/
theorem GraphBalanced.nonrootCount_le_twice_edges {R : Finset α} {T : SimpleGraph α}
    (hbal : GraphBalanced R T) (hb : 0 < Nat.card T.edgeSet) :
    nonrootCount R ≤ 2 * Nat.card T.edgeSet := by
  classical
  have h (x : Nonroot R) : ∃ e : T.edgeSet, x.val ∈ e.val := by
    have hS := hbal {x.val} (by simp [x.property])
    by_contra! hn
    let : IsEmpty {e : T.edgeSet // ∃ y ∈ ({x.val} : Finset α), y ∈ e.val} :=
      ⟨fun e ↦ by
        obtain ⟨y, hy, he⟩ := e.property
        obtain rfl := Finset.mem_singleton.1 hy
        exact hn e.val he⟩
    have hz : Nat.card {e : T.edgeSet // ∃ y ∈ ({x.val} : Finset α), y ∈ e.val} = 0 :=
      Nat.card_eq_zero.2 (Or.inl inferInstance)
    rw [hz, Nat.mul_zero, Finset.card_singleton, Nat.mul_one] at hS
    exact (not_le_of_gt hb) hS
  choose e he using h
  let f (x : Nonroot R) : Σ e : T.edgeSet, (e.val.toFinset : Type u) :=
    ⟨e x, ⟨x.val, Sym2.mem_toFinset.2 (he x)⟩⟩
  have hf : Injective f := by
    intro x y hxy
    exact Subtype.ext (congrArg (fun p : Σ e : T.edgeSet, (e.val.toFinset : Type u) ↦ p.2.val) hxy)
  have hcard : Nat.card (Σ e : T.edgeSet, (e.val.toFinset : Type u)) = 2 * Nat.card T.edgeSet := by
    have htwo (q : T.edgeSet) : Nat.card (q.val.toFinset : Type u) = 2 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_coe]
      exact Sym2.card_toFinset_of_not_isDiag _ (T.not_isDiag_of_mem_edgeSet q.property)
    rw [Nat.card_sigma]
    simp only [htwo, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_id]
    rw [Nat.card_eq_fintype_card, mul_comm]
  change Fintype.card (Nonroot R) ≤ _
  rw [← Nat.card_eq_fintype_card, ← hcard]
  exact Nat.card_le_card_of_injective f hf

/-- Every copy into the algebraic host picks out one of the finitely many
proper two-colourings of the source, including its choices at isolated vertices. -/
def copyColor {K : Type*} [Field K] {T : SimpleGraph α} {a b d : ℕ}
    {c : CoeffIndex a b d → K} (f : Copy T (algebraicGraph c)) : ProperColoring T :=
  ⟨fun x ↦ vertexSide (f x), fun {_ _} h ↦ algebraicGraph_adj_side_ne c (f.toHom.map_adj h)⟩

private abbrev ColorCopyFiber {K : Type*} [Field K] (R : Finset α) (T : SimpleGraph α)
    (χ : ProperColoring T) {b d : ℕ} (c : CoeffIndex (nonrootCount R) b d → K)
    (roots : R → HostVertex K b) :=
  {f : RootedCopyFiber R T (algebraicGraph c) roots // ∀ x, vertexSide (f.val x) = χ.val x}

private theorem exists_one_color_graph_guard (𝕜 : Type v) [Field 𝕜]
    (R : Finset α) (T : SimpleGraph α) (χ : ProperColoring T)
    (hbal : GraphBalanced R T) {b d : ℕ} (hb : (orientedEdges T χ.val).card = b)
    (hd : incidenceLength R b * b ≤ d) :
    ∃ H : MvPolynomial (CoeffIndex (nonrootCount R) b d) 𝕜, H ≠ 0 ∧ ∃ B : ℕ,
      ∀ (K : Type w) [Field K] [Algebra 𝕜 K] (c : CoeffIndex (nonrootCount R) b d → K),
        aeval c H ≠ 0 → ∀ roots : R → HostVertex K b,
          Finite (ColorCopyFiber R T χ c roots) ∧ Nat.card (ColorCopyFiber R T χ c roots) ≤ B := by
  subst b
  obtain ⟨H, hH, B, hbound⟩ := exists_colored_fiber_guard 𝕜 R (orientedEdges T χ.val) χ.val
    (oriented_orientedEdges T χ.val) (hbal.oriented χ) hd
  refine ⟨H, hH, B, ?_⟩
  intro K _ _ c hc roots
  let g (f : ColorCopyFiber R T χ c roots) : ColoredFiber R (orientedEdges T χ.val) χ.val c roots := by
    refine ⟨f.val.val.toEmbedding, f.val.property, f.property, ?_⟩
    rintro ⟨x, y⟩ he
    obtain ⟨hadj, hx, hy⟩ := mem_orientedEdges.1 he
    exact edgeVanishing_of_adj c (f.val.val.toHom.map_adj hadj) ((f.property x).trans hx)
      ((f.property y).trans hy)
  have hg : Injective g := by
    intro f f' he
    apply Subtype.ext
    apply Subtype.ext
    apply Copy.ext
    intro x
    exact congrArg (fun z : ColoredFiber R (orientedEdges T χ.val) χ.val c roots ↦ z.val x) he
  have ⟨hfinite, hcard⟩ := hbound K c hc roots
  exact ⟨Finite.of_injective g hg, (Nat.card_le_card_of_injective g hg).trans hcard⟩

/-- A single nonzero coefficient guard bounds the whole rooted-copy fibre
of the `SimpleGraph` host, not just the embeddings respecting one colouring. -/
theorem exists_graph_fiber_guard (𝕜 : Type v) [Field 𝕜] (R : Finset α) (T : SimpleGraph α)
    (hbal : GraphBalanced R T) {d : ℕ} (hd : incidenceLength R (Nat.card T.edgeSet) * Nat.card T.edgeSet ≤ d) :
    ∃ H : MvPolynomial (CoeffIndex (nonrootCount R) (Nat.card T.edgeSet) d) 𝕜, H ≠ 0 ∧ ∃ B : ℕ,
      ∀ (K : Type w) [Field K] [Algebra 𝕜 K]
        (c : CoeffIndex (nonrootCount R) (Nat.card T.edgeSet) d → K), aeval c H ≠ 0 →
        ∀ roots : R → HostVertex K (Nat.card T.edgeSet),
          Finite (RootedCopyFiber R T (algebraicGraph c) roots) ∧
            Nat.card (RootedCopyFiber R T (algebraicGraph c) roots) ≤ B := by
  classical
  let : Fintype (ProperColoring T) := Fintype.ofFinite _
  choose H hH B hbound using fun χ : ProperColoring T ↦
    exists_one_color_graph_guard 𝕜 R T χ hbal (card_orientedEdges T χ) hd
  refine ⟨∏ χ, H χ, Finset.prod_ne_zero_iff.2 (fun χ _ ↦ hH χ), ∑ χ, B χ, ?_⟩
  intro K _ _ c hc roots
  have hc' (χ : ProperColoring T) : aeval c (H χ) ≠ 0 := by
    intro hz
    apply hc
    rw [map_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ χ) hz
  let : ∀ χ : ProperColoring T, Finite (ColorCopyFiber R T χ c roots) :=
    fun χ ↦ (hbound χ K c (hc' χ) roots).1
  let g (f : RootedCopyFiber R T (algebraicGraph c) roots) :
      Σ χ : ProperColoring T, ColorCopyFiber R T χ c roots := ⟨copyColor f.val, ⟨f, fun _ ↦ rfl⟩⟩
  have hg : Injective g := by
    intro f f' he
    exact congrArg (fun z : Σ χ : ProperColoring T, ColorCopyFiber R T χ c roots ↦ z.2.val) he
  refine ⟨Finite.of_injective g hg, (Nat.card_le_card_of_injective g hg).trans ?_⟩
  rw [Nat.card_sigma]
  exact Finset.sum_le_sum (fun χ _ ↦ (hbound χ K c (hc' χ) roots).2)

/-- For one sufficiently large fixed power, the same polynomial guard
certifies forbiddenness over every extension field simultaneously. -/
theorem exists_power_free_guard (𝕜 : Type v) [Field 𝕜] (R : Finset α) (T : SimpleGraph α)
    (hbal : GraphBalanced R T) (hA : Nonempty (Nonroot R)) {d : ℕ}
    (hd : incidenceLength R (Nat.card T.edgeSet) * Nat.card T.edgeSet ≤ d) :
    ∃ H : MvPolynomial (CoeffIndex (nonrootCount R) (Nat.card T.edgeSet) d) 𝕜, H ≠ 0 ∧ ∃ s : ℕ,
      0 < s ∧ ∀ (K : Type w) [Field K] [Algebra 𝕜 K]
        (c : CoeffIndex (nonrootCount R) (Nat.card T.edgeSet) d → K), aeval c H ≠ 0 →
        (rootedPower R T s).Free (algebraicGraph c) := by
  obtain ⟨H, hH, B, hbound⟩ := exists_graph_fiber_guard 𝕜 R T hbal hd
  refine ⟨H, hH, B + 1, Nat.succ_pos _, ?_⟩
  intro K _ _ c hc
  apply free_of_rootedCopy_bound R T _ _ Sum.inl ⟨powerCopy R T, powerCopy_injective R T hA⟩
  intro roots
  obtain ⟨hfin, hcard⟩ := hbound K c hc roots
  exact ⟨hfin, Nat.lt_succ_of_le hcard⟩

end OrientedGraph

end

end Erdos571Rooted
