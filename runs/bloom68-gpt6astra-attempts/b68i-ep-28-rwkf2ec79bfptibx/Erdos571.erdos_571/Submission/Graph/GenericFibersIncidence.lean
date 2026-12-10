import Submission.Graph.PolynomialGraph
import Submission.Graph.ConstructionsEdges
import Submission.Algebra.FiniteFibers

/-!
# Polynomial incidence data for ordinary graph copies

Every same-side pair of distinct vertices contributes a vector inequation.  In
particular root--nonroot pairs are not omitted.  The finite disjunction chooses
one nonzero coordinate for each such pair.  A union over all proper two-colorings
records every ordinary copy, with no orientation hypothesis on that copy.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Erdos571Proof.GenericFibers

open PolynomialSampling Constructible
attribute [local instance] Classical.propDecidable

/-- Tag a tuple with its specified host side. -/
def tag {K : Type*} {b : ℕ} (s : Fin 2) (x : Fin b → K) : PolynomialGraph.Vertex K b :=
  if s = 0 then .inl x else .inr x

@[simp] theorem coordinates_tag {K : Type*} {b : ℕ} (s : Fin 2) (x : Fin b → K) :
    PolynomialGraph.coordinates (tag s x) = x := by
  simp only [tag]; split_ifs <;> rfl

@[simp] theorem side_tag {K : Type*} {b : ℕ} (s : Fin 2) (x : Fin b → K) :
    PolynomialGraph.side (tag s x) = s := by
  fin_cases s <;> simp [tag, PolynomialGraph.side]

@[simp] theorem tag_side_coordinates {K : Type*} {b : ℕ} (v : PolynomialGraph.Vertex K b) :
    tag (PolynomialGraph.side v) (PolynomialGraph.coordinates v) = v := by
  cases v <;> simp [tag, PolynomialGraph.side, PolynomialGraph.coordinates]

theorem vertex_eq_of_side_coordinates {K : Type*} {b : ℕ}
    {u v : PolynomialGraph.Vertex K b}
    (hs : PolynomialGraph.side u = PolynomialGraph.side v)
    (hx : PolynomialGraph.coordinates u = PolynomialGraph.coordinates v) : u = v := by
  rw [← tag_side_coordinates u, hs, hx, tag_side_coordinates]

@[simp] theorem tag_eq_tag_iff {K : Type*} {b : ℕ} (s t : Fin 2) (x y : Fin b → K) :
    tag s x = tag t y ↔ s = t ∧ x = y := by
  constructor
  · intro h
    exact ⟨by simpa using congrArg PolynomialGraph.side h,
      by simpa using congrArg PolynomialGraph.coordinates h⟩
  · rintro ⟨rfl, rfl⟩; rfl

/-- Concatenation commutes with every map on coordinate values. -/
theorem pairPoint_map {K L : Type*} {b : ℕ} (f : K → L) (x y : Fin b → K) :
    pairPointEquiv L b (f ∘ x, f ∘ y) = f ∘ pairPointEquiv K b (x, y) := by
  funext i
  simp only [pairPointEquiv, Equiv.trans_apply, Equiv.arrowCongr_apply,
    Equiv.refl_apply, Function.comp_apply]
  cases (finSumFinEquiv.trans
    (Fin.castOrderIso (show b + b = 2 * b by omega)).toEquiv).symm i <;> rfl

section Incidence

variable {V k σ : Type*} [Fintype V] [Field k]
variable (H : SimpleGraph V) (χ : H.Coloring (Fin 2))
variable {a b d : ℕ}

/-- Distinct vertices on the same host side, including all root--nonroot pairs. -/
abbrev CollisionPair := {p : V × V // p.1 ≠ p.2 ∧ χ p.1 = χ p.2}

instance : Fintype (CollisionPair H χ) := Fintype.ofFinite _

/-- A specified colored placement is an ordinary injective graph homomorphism. -/
def IsPlacement {K : Type*} [Field K] (c : Coefficients K a (2 * b) d)
    (x : V → Fin b → K) : Prop :=
  Function.Injective (fun v => tag (χ v) (x v)) ∧
    ∀ u v, H.Adj u v → (PolynomialGraph.graph c).Adj
      (tag (χ u) (x u)) (tag (χ v) (x v))

def placementCopy {K : Type*} [Field K] {c : Coefficients K a (2 * b) d}
    {x : V → Fin b → K} (h : IsPlacement H χ c x) :
    H.Copy (PolynomialGraph.graph c) where
  toHom := { toFun := fun v => tag (χ v) (x v), map_rel' := fun h' => h.2 _ _ h' }
  injective' := h.1

omit [Fintype V] in
@[simp] theorem placementCopy_apply {K : Type*} [Field K]
    {c : Coefficients K a (2 * b) d} {x : V → Fin b → K}
    (h : IsPlacement H χ c x) (v : V) : placementCopy H χ h v = tag (χ v) (x v) := rfl

omit [Fintype V] in
theorem isPlacement_iff {K : Type*} [Field K] (c : Coefficients K a (2 * b) d)
    (x : V → Fin b → K) : IsPlacement H χ c x ↔
      (∀ p : CollisionPair H χ, ∃ i, x p.1.1 i ≠ x p.1.2 i) ∧
      ∀ e : ColoredEdge.Edge H χ,
        evaluate c (pairPointEquiv K b (x e.1.1, x e.1.2)) = 0 := by
  constructor
  · rintro ⟨hinj, hadj⟩
    constructor
    · intro p
      by_contra hn
      push Not at hn
      exact p.2.1 (hinj ((tag_eq_tag_iff _ _ _ _).2 ⟨p.2.2, funext hn⟩))
    · intro e
      have he := hadj _ _ e.2.1
      simpa [tag, e.2.2.1, e.2.2.2, PolynomialGraph.graph, PolynomialGraph.adjacency] using he
  · rintro ⟨hinj, he⟩
    constructor
    · intro u v huv
      obtain ⟨hs, hx⟩ := (tag_eq_tag_iff _ _ _ _).mp huv
      by_contra hne
      obtain ⟨i, hi⟩ := hinj ⟨(u, v), hne, hs⟩
      exact hi (congrFun hx i)
    · intro u v huv
      rcases ColoredEdge.colors_of_adj H χ huv with hc | hc
      · have h := he ⟨(u, v), huv, hc⟩
        simpa [tag, hc.1, hc.2, PolynomialGraph.graph, PolynomialGraph.adjacency] using h
      · have h := he ⟨(v, u), huv.symm, hc.2, hc.1⟩
        simpa [tag, hc.1, hc.2, PolynomialGraph.graph, PolynomialGraph.adjacency] using h

variable (c : CoefficientIndex a (2 * b) d → MvPolynomial σ k)
variable (x : V → Fin b → MvPolynomial σ k)

/-- The edge equations as actual polynomials in the incidence variables. -/
def edgeEquation (e : ColoredEdge.Edge H χ) (j : Fin a) : MvPolynomial σ k :=
  ∑ m : Box (2 * b) d, c (j, m) *
    ∏ i, (pairPointEquiv (MvPolynomial σ k) b (x e.1.1, x e.1.2) i) ^ (m i).val

/-- One disjunct: all edge equations and one distinguishing coordinate per collision pair. -/
def incidencePiece (w : CollisionPair H χ → Fin b) :
    PrimeSpectrum.BasicConstructibleSetData (MvPolynomial σ k) where
  f := ∏ p : CollisionPair H χ, (x p.1.1 (w p) - x p.1.2 (w p))
  n := Fintype.card (ColoredEdge.Edge H χ × Fin a)
  g i := let e := (Fintype.equivFin (ColoredEdge.Edge H χ × Fin a)).symm i
         edgeEquation H χ c x e.1 e.2

/-- Fixed finite constructible incidence data. -/
def incidenceData : PrimeSpectrum.ConstructibleSetData (MvPolynomial σ k) :=
  Finset.univ.image (incidencePiece H χ c x)

omit [Fintype V] in
theorem aeval_edgeEquation {K : Type*} [Field K] [Algebra k K] (y : σ → K)
    (e : ColoredEdge.Edge H χ) (j : Fin a) :
    MvPolynomial.aeval y (edgeEquation H χ c x e j) =
      evaluate (MvPolynomial.aeval y ∘ c)
        (pairPointEquiv K b (fun i => MvPolynomial.aeval y (x e.1.1 i),
          fun i => MvPolynomial.aeval y (x e.1.2 i))) j := by
  rw [show (fun i => MvPolynomial.aeval y (x e.1.1 i)) = MvPolynomial.aeval y ∘ x e.1.1 from rfl,
    show (fun i => MvPolynomial.aeval y (x e.1.2 i)) = MvPolynomial.aeval y ∘ x e.1.2 from rfl,
    pairPoint_map]
  simp [edgeEquation, evaluate, monomialValue]

/-- Exact incidence semantics, valid over every extension field. -/
theorem mem_incidenceData_iff {K : Type*} [Field K] [Algebra k K] (y : σ → K) :
    y ∈ points (incidenceData H χ c x) ↔
      IsPlacement H χ (MvPolynomial.aeval y ∘ c)
        (fun v i => MvPolynomial.aeval y (x v i)) := by
  classical
  rw [isPlacement_iff]
  simp only [mem_points_iff, incidenceData, Finset.mem_image, Finset.mem_univ, true_and]
  have hpiece (w : CollisionPair H χ → Fin b) :
      ((∀ j, MvPolynomial.aeval y ((incidencePiece H χ c x w).g j) = 0) ∧
        MvPolynomial.aeval y (incidencePiece H χ c x w).f ≠ 0) ↔
      (∀ e : ColoredEdge.Edge H χ, evaluate (MvPolynomial.aeval y ∘ c)
        (pairPointEquiv K b (fun i => MvPolynomial.aeval y (x e.1.1 i),
          fun i => MvPolynomial.aeval y (x e.1.2 i))) = 0) ∧
      ∀ p : CollisionPair H χ,
        MvPolynomial.aeval y (x p.1.1 (w p)) ≠ MvPolynomial.aeval y (x p.1.2 (w p)) := by
    constructor
    · rintro ⟨hg, hf⟩
      constructor
      · intro e
        funext j
        have h := hg (Fintype.equivFin _ (e, j))
        simpa only [incidencePiece, Equiv.symm_apply_apply, aeval_edgeEquation,
          Pi.zero_apply] using h
      · simpa only [incidencePiece, map_prod, map_sub, Finset.prod_ne_zero_iff,
          Finset.mem_univ, forall_const, sub_ne_zero] using hf
    · rintro ⟨hg, hf⟩
      constructor
      · intro j
        let e := (Fintype.equivFin (ColoredEdge.Edge H χ × Fin a)).symm j
        have h := congrFun (hg e.1) e.2
        simpa only [incidencePiece, aeval_edgeEquation, Pi.zero_apply] using h
      · simpa only [incidencePiece, map_prod, map_sub, Finset.prod_ne_zero_iff,
          Finset.mem_univ, forall_const, sub_ne_zero] using hf
  constructor
  · rintro ⟨_, ⟨w, rfl⟩, hg, hf⟩
    obtain ⟨he, hw⟩ := (hpiece w).mp ⟨hg, hf⟩
    exact ⟨fun p => ⟨w p, hw p⟩, he⟩
  · rintro ⟨hw, he⟩
    choose w hw using hw
    exact ⟨_, ⟨w, rfl⟩, (hpiece w).mpr ⟨he, hw⟩⟩

end Incidence

section Rooted

variable (F : RootedGraph) (χ : F.graph.Coloring (Fin 2))
variable {K : Type*} [Field K] {a b d : ℕ}

/-- Reassemble separately indexed root and nonroot coordinates. -/
def rootedCoordinates {L : Type*} (w : Fin F.roots × Fin b → L)
    (x : Fin F.nonroots × Fin b → L) : F.Vertex → Fin b → L :=
  Sum.elim (fun r i => w (r, i)) (fun u i => x (u, i))

/-- The rooted-copy family retains all root parameters before projection. -/
def rootedData (c : Coefficients K a (2 * b) d) :
    PrimeSpectrum.ConstructibleSetData
      (MvPolynomial ((Fin F.roots × Fin b) ⊕ (Fin F.nonroots × Fin b)) K) :=
  incidenceData F.graph χ (fun j => MvPolynomial.C (c j))
    (rootedCoordinates F (fun p => MvPolynomial.X (.inl p))
      (fun p => MvPolynomial.X (.inr p)))

theorem mem_rootedFiber_iff {L : Type*} [Field L] [Algebra K L]
    (c : Coefficients K a (2 * b) d) (w : Fin F.roots × Fin b → L)
    (x : Fin F.nonroots × Fin b → L) :
    x ∈ fiber (rootedData F χ c) w ↔
      IsPlacement F.graph χ (algebraMap K L ∘ c) (rootedCoordinates F w x) := by
  change Sum.elim w x ∈ points (rootedData F χ c) ↔ _
  rw [rootedData, mem_incidenceData_iff]
  have hc : (MvPolynomial.aeval (Sum.elim w x) ∘ fun j => MvPolynomial.C (c j)) =
      algebraMap K L ∘ c := by ext j; simp
  have hx : (fun v i => MvPolynomial.aeval (Sum.elim w x)
      (rootedCoordinates F (fun p => MvPolynomial.X (R := K) (.inl p))
        (fun p => MvPolynomial.X (.inr p)) v i)) = rootedCoordinates F w x := by
    funext v i
    cases v <;> simp [rootedCoordinates]
  rw [hc, hx]

end Rooted

section Coefficients

variable {V k : Type*} [Fintype V] [Field k] (H : SimpleGraph V)
variable (a b d : ℕ)

/-- Incidence over coefficient parameters and all vertex coordinates. -/
def copyData (χ : H.Coloring (Fin 2)) :
    PrimeSpectrum.ConstructibleSetData
      (MvPolynomial (CoefficientIndex a (2 * b) d ⊕ (V × Fin b)) k) :=
  incidenceData H χ (fun j => MvPolynomial.X (.inl j))
    (fun v i => MvPolynomial.X (.inr (v, i)))

/-- All proper two-colorings are included, so ordinary uncolored copies are recorded. -/
def fullIncidence : PrimeSpectrum.ConstructibleSetData
    (MvPolynomial (CoefficientIndex a (2 * b) d ⊕ (V × Fin b)) k) :=
  Finset.univ.biUnion (copyData (k := k) H a b d)

theorem mem_fullIncidence_iff {K : Type*} [Field K] [Algebra k K]
    (y : CoefficientIndex a (2 * b) d ⊕ (V × Fin b) → K) :
    y ∈ points (fullIncidence (k := k) H a b d) ↔
      ∃ χ : H.Coloring (Fin 2), IsPlacement H χ
        (fun j => y (.inl j)) (fun v i => y (.inr (v, i))) := by
  classical
  have hχ (χ : H.Coloring (Fin 2)) : y ∈ points (copyData (k := k) H a b d χ) ↔
      IsPlacement H χ (fun j => y (.inl j)) (fun v i => y (.inr (v, i))) := by
    rw [copyData, mem_incidenceData_iff]
    simp only [MvPolynomial.aeval_X, Function.comp_def]
  simp only [mem_points, fullIncidence, Finset.mem_biUnion, Finset.mem_univ,
    true_and]
  constructor
  · rintro ⟨C, ⟨χ, hC⟩, hy⟩
    exact ⟨χ, (hχ χ).mp ((mem_points _ _).mpr ⟨C, hC, hy⟩)⟩
  · rintro ⟨χ, hy⟩
    obtain ⟨C, hC, hy⟩ := (mem_points _ _).mp ((hχ χ).mpr hy)
    exact ⟨C, ⟨χ, hC⟩, hy⟩

/-- A copy produces a point of the full incidence relation with prescribed coefficients. -/
theorem incidence_of_copy {K : Type*} [Field K] [Algebra k K]
    (c : Coefficients K a (2 * b) d) (f : H.Copy (PolynomialGraph.graph c)) :
    Sum.elim c (fun p : V × Fin b => PolynomialGraph.coordinates (f p.1) p.2) ∈
      points (fullIncidence (k := k) H a b d) := by
  rw [mem_fullIncidence_iff]
  refine ⟨(PolynomialGraph.coloring c).comp f.toHom, ?_⟩
  have he (v : V) : tag (((PolynomialGraph.coloring c).comp f.toHom) v)
      (fun i => PolynomialGraph.coordinates (f v) i) = f v :=
    tag_side_coordinates (f v)
  change IsPlacement H ((PolynomialGraph.coloring c).comp f.toHom) c
    (fun v => PolynomialGraph.coordinates (f v))
  constructor
  · intro u v h
    apply f.injective
    change f u = f v
    rw [← he u, ← he v]
    exact h
  · intro u v h
    rw [he, he]
    exact f.toHom.map_rel h

end Coefficients

end Erdos571Proof.GenericFibers
