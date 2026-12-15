import Submission.RootedPower.BalanceOverlap
import Submission.RootedPower.Interpolation
import Submission.RootedPower.MatrixChart
import Submission.RootedPower.IncidenceCore
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.List.OfFn

/-!
# Algebraic hosts for rooted powers

This file constructs the coefficient space and its characteristic-wise parameter guard.
It deals with a finite oriented edge set and one fixed colouring at a time. Patterns are
setoids on the occurrences of source vertices, not a list of disjoint-copy configurations:
the same pattern formalism covers repetitions and arbitrary overlaps.
-/

namespace Erdos571Rooted

noncomputable section

open Function MvPolynomial
open scoped Matrix

universe u v w

/-- The exponent vectors of the monomials of total degree at most `d`. -/
abbrev BoundedMonomial (σ : Type*) (d : ℕ) := {m : σ →₀ ℕ // m.sum (fun _ n ↦ n) ≤ d}

instance {σ : Type*} [Finite σ] (d : ℕ) : Finite (BoundedMonomial σ d) := by
  classical
  have hb (m : BoundedMonomial σ d) (i : σ) : m.val i ≤ d := by
    by_cases h : m.val i = 0
    · simp [h]
    · exact (Finset.single_le_sum (f := fun i ↦ m.val i) (fun _ _ ↦ Nat.zero_le _)
        (Finsupp.mem_support_iff.mpr h)).trans m.property
  let f (m : BoundedMonomial σ d) (i : σ) : Fin (d + 1) := ⟨m.val i, Nat.lt_succ_of_le (hb m i)⟩
  exact Finite.of_injective f (fun x y h ↦ Subtype.ext (Finsupp.ext (fun i ↦
    congrArg Fin.val (congrFun h i))))

noncomputable instance {σ : Type*} [Finite σ] (d : ℕ) : Fintype (BoundedMonomial σ d) :=
  Fintype.ofFinite _

/-- Left and right scalar coordinates of an ordered bipartite edge. -/
abbrev EdgeCoord (b : ℕ) := Fin b ⊕ Fin b

/-- `a` separate coefficient blocks, one for each defining polynomial. -/
abbrev CoeffIndex (a b d : ℕ) := Fin a × BoundedMonomial (EdgeCoord b) d

/-- Evaluate a single monomial; used over the host field and over the chart ring. -/
def monomialValue {σ A : Type*} [CommSemiring A] {d : ℕ}
    (x : σ → A) (m : BoundedMonomial σ d) : A :=
  m.val.prod (fun i n ↦ x i ^ n)

@[simp] theorem map_monomialValue {σ A B : Type*} [CommSemiring A] [CommSemiring B] {d : ℕ}
    (f : A →+* B) (x : σ → A) (m : BoundedMonomial σ d) :
    f (monomialValue x m) = monomialValue (f ∘ x) m := by
  unfold monomialValue
  rw [map_finsuppProd]
  simp only [map_pow, Function.comp_apply]

/-- Evaluate every polynomial block at an ordered pair of coordinate vectors. -/
def edgeValue {K : Type*} [CommSemiring K] {a b d : ℕ}
    (c : CoeffIndex a b d → K) (x : EdgeCoord b → K) (l : Fin a) : K :=
  ∑ m, c (l, m) * monomialValue x m

/-- The edge test on a left coordinate vector and a right coordinate vector. -/
def EdgeVanishing {K : Type*} [CommSemiring K] {a b d : ℕ}
    (c : CoeffIndex a b d → K) (x y : Fin b → K) : Prop :=
  ∀ l, edgeValue c (Sum.elim x y) l = 0

/-- The monomial matrix of evaluation at finitely many distinct points has full row rank. -/
theorem surjective_monomialMatrix {K σ row : Type*} [Field K] [Finite σ] [Fintype row]
    {d : ℕ} (x : row → σ → K) (hx : Injective x) (hd : Fintype.card row - 1 ≤ d) :
    Surjective (Matrix.of (fun i (m : BoundedMonomial σ d) ↦ monomialValue (x i) m)).mulVec := by
  classical
  intro y
  obtain ⟨p, hp⟩ := surjective_bounded_eval x hx d hd y
  let B : Module.Basis (BoundedMonomial σ d) K (restrictTotalDegree σ K d) :=
    basisRestrictSupport K _
  refine ⟨B.equivFun p, funext (fun i ↦ ?_)⟩
  have h (m : BoundedMonomial σ d) : (B m).val = monomial m.val 1 := by
    rw [← B.repr_symm_single_one]
    change AddMonoidAlgebra.ofCoeff ((Finsupp.supportedEquivFinsupp (R := K)
      {n : σ →₀ ℕ | n.sum (fun _ e ↦ e) ≤ d}).symm (Finsupp.single m 1)).val = _
    rw [Finsupp.supportedEquivFinsupp_symm_single]
    rfl
  have hp' := congrArg (fun q : restrictTotalDegree σ K d ↦ eval (x i) q.val) (B.sum_equivFun p)
  have hi : eval (x i) p.val = y i := congrFun hp i
  rw [hi] at hp'
  simpa only [Matrix.mulVec, dotProduct, Submodule.coe_sum, Submodule.coe_smul_of_tower,
    h, monomialValue, eval_monomial, smul_eq_C_mul, map_sum, map_mul, eval_C,
    one_mul, Matrix.of_apply, mul_comm] using hp'

/-- All polynomial blocks can be evaluated independently at the same list of points. -/
theorem surjective_edgeValue {K row : Type*} [Field K] [Fintype row] {a b d : ℕ}
    (x : row → EdgeCoord b → K) (hx : Injective x) (hd : Fintype.card row - 1 ≤ d) :
    Surjective (fun (c : CoeffIndex a b d → K) i l ↦ edgeValue c (x i) l) := by
  classical
  intro y
  choose c hc using fun l : Fin a ↦ surjective_monomialMatrix x hx hd (fun i ↦ y i l)
  refine ⟨fun p ↦ c p.1 p.2, funext (fun i ↦ funext (fun l ↦ ?_))⟩
  simpa [edgeValue, Matrix.mulVec, dotProduct, mul_comm] using congrFun (hc l) i

/-- Joint evaluation, bundled as a linear map on the coefficient space. This
interface also applies at one point or two distinct points for density counts. -/
def edgeEvaluation {K row : Type*} [Field K] {a b d : ℕ} (x : row → EdgeCoord b → K) :
    (CoeffIndex a b d → K) →ₗ[K] (row → Fin a → K) where
  toFun c i l := edgeValue c (x i) l
  map_add' c c' := by
    ext i l
    simp only [Pi.add_apply, edgeValue, add_mul, Finset.sum_add_distrib]
  map_smul' r c := by
    ext i l
    simp only [Pi.smul_apply, smul_eq_mul, edgeValue, mul_assoc, Finset.mul_sum,
      RingHom.id_apply]

@[simp] theorem edgeEvaluation_apply {K row : Type*} [Field K] {a b d : ℕ}
    (x : row → EdgeCoord b → K) (c : CoeffIndex a b d → K) (i : row) (l : Fin a) :
    edgeEvaluation x c i l = edgeValue c (x i) l := rfl

theorem edgeEvaluation_surjective {K row : Type*} [Field K] [Fintype row] {a b d : ℕ}
    (x : row → EdgeCoord b → K) (hx : Injective x) (hd : Fintype.card row - 1 ≤ d) :
    Surjective (edgeEvaluation (a := a) x (d := d)) := surjective_edgeValue x hx hd

/-- Passing an ordered pair to the edge test preserves all coordinates. -/
theorem edgePoint_injective {K : Type*} {b : ℕ} :
    Injective (fun p : (Fin b → K) × (Fin b → K) ↦ Sum.elim p.1 p.2) := by
  intro p q h
  exact Prod.ext (funext (fun k ↦ congrFun h (Sum.inl k)))
    (funext (fun k ↦ congrFun h (Sum.inr k)))

/-- The two sides of the host are disjoint, even when their coordinate vectors coincide. -/
abbrev HostVertex (K : Type*) (b : ℕ) := (Fin b → K) ⊕ (Fin b → K)

def vertexSide {K : Type*} {b : ℕ} : HostVertex K b → Bool
  | .inl _ => false
  | .inr _ => true

def vertexVector {K : Type*} {b : ℕ} : HostVertex K b → Fin b → K :=
  Sum.elim id id

theorem vertex_eq_of_side_eq_of_vector_eq {K : Type*} {b : ℕ} {x y : HostVertex K b}
    (hs : vertexSide x = vertexSide y) (hv : vertexVector x = vertexVector y) : x = y := by
  cases x <;> cases y <;> simp_all [vertexSide, vertexVector]

variable {α : Type u} [Fintype α] [DecidableEq α]

abbrev Nonroot (R : Finset α) := {x : α // x ∉ R}

abbrev nonrootCount (R : Finset α) : ℕ := Fintype.card (Nonroot R)

/-- The balance inequality for oriented edges. Each edge is listed once. -/
def Balanced (R : Finset α) (E : Finset (α × α)) : Prop :=
  ∀ S : Finset α, Disjoint S R →
    E.card * S.card ≤ nonrootCount R * (E.filter (fun e ↦ e.1 ∈ S ∨ e.2 ∈ S)).card

/-- Every edge is listed with its left endpoint first. -/
def Oriented (χ : α → Bool) (E : Finset (α × α)) : Prop :=
  ∀ e ∈ E, χ e.1 = false ∧ χ e.2 = true

/-- One root fibre, with the source sides prescribed by `χ`. -/
def ColoredFiber {K : Type*} [Field K] (R : Finset α) (E : Finset (α × α))
    (χ : α → Bool) {d : ℕ} (c : CoeffIndex (nonrootCount R) E.card d → K)
    (roots : R → HostVertex K E.card) :=
  {f : α ↪ HostVertex K E.card // (∀ x : R, f x = roots x) ∧
    (∀ x, vertexSide (f x) = χ x) ∧
    ∀ e ∈ E, EdgeVanishing c (vertexVector (f e.1)) (vertexVector (f e.2))}

instance {K : Type*} [Field K] [Finite K] (R : Finset α) (E : Finset (α × α))
    (χ : α → Bool) {d : ℕ} (c : CoeffIndex (nonrootCount R) E.card d → K)
    (roots : R → HostVertex K E.card) : Finite (ColoredFiber R E χ c roots) := by
  unfold ColoredFiber
  infer_instance

/-- One occurrence per labelled root, and one per (copy, nonroot) pair. -/
abbrev Occurrence (R : Finset α) (j : ℕ) := R ⊕ (Fin j × Nonroot R)

def occurrenceVertex {R : Finset α} {j : ℕ} : Occurrence R j → α
  | .inl x => x
  | .inr (_, x) => x

def occurrence (R : Finset α) {j : ℕ} (i : Fin j) (x : α) : Occurrence R j :=
  if h : x ∈ R then .inl ⟨x, h⟩ else .inr (i, ⟨x, h⟩)

omit [Fintype α] in
@[simp] theorem occurrenceVertex_occurrence (R : Finset α) {j : ℕ} (i : Fin j) (x : α) :
    occurrenceVertex (occurrence R i x) = x := by
  by_cases hx : x ∈ R <;> simp [occurrence, occurrenceVertex, hx]

/-- An admissible equality pattern keeps the roots distinct, keeps each copy
injective, and identifies only occurrences of the same side. -/
structure EqualityPattern (R : Finset α) (χ : α → Bool) (j : ℕ) where
  partition : Setoid (Occurrence R j)
  roots_injective : Injective (fun x : R ↦ Quotient.mk partition (Sum.inl x))
  copy_injective : ∀ i : Fin j, Injective (fun x ↦ Quotient.mk partition (occurrence R i x))
  same_side : ∀ x y, partition x y → χ (occurrenceVertex x) = χ (occurrenceVertex y)

namespace EqualityPattern

variable {R : Finset α} {χ : α → Bool} {j : ℕ}

instance : Finite (EqualityPattern R χ j) := by
  classical
  let f (P : EqualityPattern R χ j) (x y : Occurrence R j) : Bool := decide (P.partition x y)
  apply Finite.of_injective f
  intro P Q h
  have h' : P.partition = Q.partition := Setoid.ext (fun x y ↦ by
    have he := congrFun (congrFun h x) y
    change decide (P.partition x y) = decide (Q.partition x y) at he
    exact decide_eq_decide.1 he)
  cases P; cases Q; cases h'; rfl

noncomputable instance : Fintype (EqualityPattern R χ j) := Fintype.ofFinite _

abbrev Class (P : EqualityPattern R χ j) := Quotient P.partition

instance (P : EqualityPattern R χ j) : Finite P.Class :=
  Finite.of_surjective (Quotient.mk P.partition) Quotient.mk_surjective

noncomputable instance (P : EqualityPattern R χ j) : Fintype P.Class := Fintype.ofFinite _

def root (P : EqualityPattern R χ j) : R ↪ P.Class :=
  ⟨fun x ↦ Quotient.mk P.partition (Sum.inl x), P.roots_injective⟩

def copy (P : EqualityPattern R χ j) (i : Fin j) : α ↪ P.Class :=
  ⟨fun x ↦ Quotient.mk P.partition (occurrence R i x), P.copy_injective i⟩

def side (P : EqualityPattern R χ j) : P.Class → Bool :=
  Quotient.lift (fun x ↦ χ (occurrenceVertex x)) P.same_side

omit [Fintype α] in
@[simp] theorem side_copy (P : EqualityPattern R χ j) (i : Fin j) (x : α) :
    P.side (P.copy i x) = χ x := by
  change χ (occurrenceVertex (occurrence R i x)) = χ x
  rw [occurrenceVertex_occurrence]

/-- The distinct ordered edges on equality classes. -/
def edges (P : EqualityPattern R χ j) (E : Finset (α × α)) : Finset (P.Class × P.Class) := by
  classical
  exact overlapEdges E (List.ofFn P.copy)

omit [Fintype α] [DecidableEq α] in
private theorem mem_overlapEdges_iff {β : Type*} [DecidableEq β]
    (E : Finset (α × α)) (fs : List (α ↪ β)) (e : β × β) :
    e ∈ overlapEdges E fs ↔ ∃ f ∈ fs, ∃ d ∈ E, f.prodMap f d = e := by
  induction fs with
  | nil => simp [overlapEdges]
  | cons f fs ih =>
    change e ∈ E.map (f.prodMap f) ∪ overlapEdges E fs ↔ _
    simp only [Finset.mem_union, Finset.mem_map, ih, List.mem_cons]
    constructor
    · rintro (⟨d, hd, he⟩ | ⟨g, hg, d, hd, he⟩)
      · exact ⟨f, Or.inl rfl, d, hd, he⟩
      · exact ⟨g, Or.inr hg, d, hd, he⟩
    · rintro ⟨g, rfl | hg, d, hd, he⟩
      · exact Or.inl ⟨d, hd, he⟩
      · exact Or.inr ⟨g, hg, d, hd, he⟩

omit [Fintype α] in
theorem mem_edges_iff (P : EqualityPattern R χ j) (E : Finset (α × α)) (e : P.Class × P.Class) :
    e ∈ P.edges E ↔ ∃ i : Fin j, ∃ d ∈ E, (P.copy i).prodMap (P.copy i) d = e := by
  classical
  rw [edges, mem_overlapEdges_iff]
  constructor
  · rintro ⟨f, hf, d, hd, he⟩
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hf
    exact ⟨i, d, hd, he⟩
  · rintro ⟨i, d, hd, he⟩
    exact ⟨P.copy i, List.mem_ofFn.2 ⟨i, rfl⟩, d, hd, he⟩

omit [Fintype α] [DecidableEq α] in
private theorem card_overlapEdges_le {β : Type*} [DecidableEq β]
    (E : Finset (α × α)) (fs : List (α ↪ β)) : (overlapEdges E fs).card ≤ fs.length * E.card := by
  induction fs with
  | nil => simp [overlapEdges]
  | cons f fs ih =>
    change (E.map (f.prodMap f) ∪ overlapEdges E fs).card ≤ (fs.length + 1) * E.card
    exact (Finset.card_union_le _ _).trans (by
      simpa only [Finset.card_map, Nat.succ_mul, Nat.add_comm] using
        Nat.add_le_add_left ih E.card)

omit [Fintype α] in
theorem card_edges_le (P : EqualityPattern R χ j) (E : Finset (α × α)) :
    (P.edges E).card ≤ j * E.card := by
  classical
  simpa [edges] using card_overlapEdges_le E (List.ofFn P.copy)

omit [DecidableEq α] in
private theorem mem_overlapVertices_of_mem {β : Type*} [DecidableEq β]
    (VR : Finset β) (fs : List (α ↪ β)) (f : α ↪ β) (hf : f ∈ fs) (x : α) :
    f x ∈ overlapVertices VR fs := by
  induction fs with
  | nil => simp at hf
  | cons g fs ih =>
    change f x ∈ Finset.univ.map g ∪ overlapVertices VR fs
    rcases List.mem_cons.1 hf with rfl | hf
    · exact Finset.mem_union_left _ (Finset.mem_map_of_mem _ (Finset.mem_univ _))
    · exact Finset.mem_union_right _ (ih hf)

/-- The parameter inequality before subtracting the pivot coordinates. -/
theorem balance_classes (P : EqualityPattern R χ j) (E : Finset (α × α))
    (hbal : Balanced R E) :
    E.card * (Fintype.card P.Class - R.card) ≤ nonrootCount R * (P.edges E).card := by
  classical
  let VR : Finset P.Class := Finset.univ.map P.root
  have hVR : VR.card = R.card := by simp [VR]
  have hr (i : Fin j) (x : R) : P.copy i x = P.root x := by
    simp [copy, root, occurrence, x.property]
  have hs : ∀ f ∈ List.ofFn P.copy, R.map f ⊆ VR := by
    intro f hf x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hf
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.1 hx
    rw [hr i ⟨y, hy⟩]
    exact Finset.mem_map_of_mem _ (Finset.mem_univ _)
  have hu : overlapVertices VR (List.ofFn P.copy) = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro y
    obtain ⟨x, rfl⟩ := Quotient.mk_surjective (s := P.partition) y
    rcases x with r | ⟨i, x⟩
    · exact roots_subset_overlapVertices VR _ (Finset.mem_map_of_mem _ (Finset.mem_univ r))
    · have he : P.copy i x = Quotient.mk P.partition (Sum.inr (i, x)) := by
        simp [copy, occurrence, x.property]
      rw [← he]
      exact mem_overlapVertices_of_mem VR (List.ofFn P.copy) (P.copy i)
        (List.mem_ofFn.2 ⟨i, rfl⟩) x
  simpa [edges, hu, hVR] using
    balance_under_overlap R E (nonrootCount R) E.card hbal VR (List.ofFn P.copy) hs

/-- The equality pattern of an ordered tuple of rooted embeddings. -/
def ofTuple {K : Type*} [Field K] {E : Finset (α × α)} {d : ℕ}
    {c : CoeffIndex (nonrootCount R) E.card d → K} {roots : R → HostVertex K E.card}
    (f : Fin j → ColoredFiber R E χ c roots) (h : 0 < j) : EqualityPattern R χ j := by
  let v : Occurrence R j → HostVertex K E.card := Sum.elim roots (fun p ↦ (f p.1).val p.2)
  have hv (i : Fin j) (x : α) : v (occurrence R i x) = (f i).val x := by
    by_cases hx : x ∈ R
    · simp [v, occurrence, hx, (f i).property.1 ⟨x, hx⟩]
    · simp [v, occurrence, hx]
  refine ⟨Setoid.ker v, ?_, ?_, ?_⟩
  · intro x y he
    let i : Fin j := ⟨0, h⟩
    have hxy : roots x = roots y := Quotient.exact he
    rw [← (f i).property.1 x, ← (f i).property.1 y] at hxy
    exact Subtype.ext ((f i).val.injective hxy)
  · intro i x y he
    have hxy : v (occurrence R i x) = v (occurrence R i y) := Quotient.exact he
    rw [hv, hv] at hxy
    exact (f i).val.injective hxy
  · have hv' (x : Occurrence R j) : vertexSide (v x) = χ (occurrenceVertex x) := by
      rcases x with x | ⟨i, x⟩
      · let i : Fin j := ⟨0, h⟩
        change vertexSide (roots x) = χ x
        rw [← (f i).property.1 x]
        exact (f i).property.2.1 x
      · exact (f i).property.2.1 x
    intro x y hxy
    change v x = v y at hxy
    rw [← hv', ← hv', hxy]

/-- The classes of an actual tuple inject into the host. -/
def realize {K : Type*} [Field K] {E : Finset (α × α)} {d : ℕ}
    {c : CoeffIndex (nonrootCount R) E.card d → K} {roots : R → HostVertex K E.card}
    (f : Fin j → ColoredFiber R E χ c roots) (h : 0 < j) : (ofTuple f h).Class ↪ HostVertex K E.card where
  toFun := Quotient.lift (Sum.elim roots (fun p ↦ (f p.1).val p.2)) (fun _ _ he ↦ he)
  inj' := by
    intro x y
    refine Quotient.inductionOn₂ x y (fun p q he ↦ ?_)
    exact Quotient.sound he

@[simp] theorem realize_copy {K : Type*} [Field K] {E : Finset (α × α)} {d : ℕ}
    {c : CoeffIndex (nonrootCount R) E.card d → K} {roots : R → HostVertex K E.card}
    (f : Fin j → ColoredFiber R E χ c roots) (h : 0 < j) (i : Fin j) (x : α) :
    realize f h ((ofTuple f h).copy i x) = (f i).val x := by
  change Sum.elim roots (fun p ↦ (f p.1).val p.2) (occurrence R i x) = (f i).val x
  by_cases hx : x ∈ R
  · simpa [occurrence, hx] using ((f i).property.1 ⟨x, hx⟩).symm
  · simp [occurrence, hx]

end EqualityPattern

namespace EvaluationChart

/-- Columns outside a proposed pivot. -/
abbrev Free {row col : Type*} (I : row ↪ col) := {m : col // m ∉ Set.range I}

noncomputable instance {row col : Type*} [Finite col] (I : row ↪ col) : Fintype (Free I) :=
  Fintype.ofFinite _

/-- Separating the pivot columns from the free columns. -/
def splitColumns {row col : Type*} (I : row ↪ col) : row ⊕ Free I ≃ col := by
  classical
  exact (Equiv.sumCongr (Equiv.ofInjective I I.injective) (Equiv.refl _)).trans
    (Equiv.Set.sumCompl (Set.range I))

@[simp] theorem splitColumns_inl {row col : Type*} (I : row ↪ col) (i : row) :
    splitColumns I (.inl i) = I i := rfl

@[simp] theorem splitColumns_inr {row col : Type*} (I : row ↪ col) (m : Free I) :
    splitColumns I (.inr m) = m.val := rfl

variable {V row : Type*} [Fintype V] [Fintype row] [DecidableEq row]
variable {a b d j : ℕ} {𝕜 : Type v} [Field 𝕜]

abbrev Vars (V : Type*) (a b : ℕ) {row col : Type*} (I : row ↪ col) :=
  (V × Fin b) ⊕ (Fin a × Free I)

variable (I : row ↪ BoundedMonomial (EdgeCoord b) d)

private abbrev Poly := MvPolynomial (Fin (Fintype.card (Vars V a b I))) 𝕜

private def variableAt (t : Vars V a b I) : Poly (V := V) (a := a) (𝕜 := 𝕜) I :=
  X (Fintype.equivFin _ t)

private def matrixAt {A : Type*} [CommSemiring A] (ends : row → V × V) (x : V → Fin b → A) :
    Matrix row (BoundedMonomial (EdgeCoord b) d) A :=
  Matrix.of (fun e m ↦ monomialValue (Sum.elim (x (ends e).1) (x (ends e).2)) m)

private def symbolicMatrix (ends : row → V × V) :
    Matrix row (BoundedMonomial (EdgeCoord b) d) (Poly (V := V) (a := a) (𝕜 := 𝕜) I) :=
  matrixAt ends (fun x k ↦ variableAt I (.inl (x, k)))

private def pivot (ends : row → V × V) : Matrix row row (Poly (V := V) (a := a) (𝕜 := 𝕜) I) :=
  (symbolicMatrix (a := a) I ends).submatrix id I

private def rhs (ends : row → V × V) (l : Fin a) (e : row) : Poly (V := V) (a := a) (𝕜 := 𝕜) I :=
  -∑ m : Free I, symbolicMatrix (a := a) I ends e m.val * variableAt I (.inr (l, m))

/-- The index set for pivot choices depends only on data over the ground field. -/
abbrev Pivots (𝕜 : Type v) [Field 𝕜] (a : ℕ) (ends : row → V × V) (b d : ℕ) :=
  {I : row ↪ BoundedMonomial (EdgeCoord b) d // (pivot (a := a) (𝕜 := 𝕜) I ends).det ≠ 0}

noncomputable instance (𝕜 : Type v) [Field 𝕜] (a : ℕ) (ends : row → V × V) (b d : ℕ) :
    Fintype (Pivots 𝕜 a ends b d) := Fintype.ofFinite _

/-- Free parameters are all class coordinates and all nonpivot coefficients.
For each block the selected coefficients are the Cramer solution. -/
def chart (ends : row → V × V) (mark : Fin j → V × Fin b) (I : Pivots 𝕜 a ends b d)
    (h : Fintype.card (Vars V a b I.val) < Fintype.card (Fin j ⊕ CoeffIndex a b d)) :
    RationalChart 𝕜 (Fin j ⊕ CoeffIndex a b d) := by
  let M := pivot (a := a) (𝕜 := 𝕜) I.val ends
  let Q := M.det
  let g : Poly (V := V) (a := a) (𝕜 := 𝕜) I.val →+* Localization.Away Q := algebraMap _ _
  refine ⟨Fintype.card (Vars V a b I.val), h, Q, I.property, ?_⟩
  exact Sum.elim
    (fun i ↦ g (variableAt I.val (.inl (mark i))))
    (fun p ↦ Sum.elim (cramerChart M (rhs I.val ends p.1))
      (fun m ↦ g (variableAt I.val (.inr (p.1, m)))) ((splitColumns I.val).symm p.2))

variable {K : Type w} [Field K] [Algebra 𝕜 K]

private def point (x : V → Fin b → K) (c : CoeffIndex a b d → K) :
    Fin (Fintype.card (Vars V a b I)) → K :=
  (Sum.elim (fun p : V × Fin b ↦ x p.1 p.2) (fun p : Fin a × Free I ↦ c (p.1, p.2.val))) ∘
    (Fintype.equivFin _).symm

omit [Fintype row] [DecidableEq row] in
@[simp] private theorem eval_variableAt (x : V → Fin b → K) (c : CoeffIndex a b d → K)
    (t : Vars V a b I) :
    aeval (point I x c) (variableAt (𝕜 := 𝕜) I t) =
      Sum.elim (fun p : V × Fin b ↦ x p.1 p.2) (fun p : Fin a × Free I ↦ c (p.1, p.2.val)) t := by
  simp [variableAt, point]

omit [Fintype row] [DecidableEq row] in
private theorem eval_symbolicMatrix (ends : row → V × V) (x : V → Fin b → K)
    (c : CoeffIndex a b d → K) :
    (symbolicMatrix (𝕜 := 𝕜) I ends).map (aeval (point I x c)).toRingHom =
      matrixAt ends x := by
  ext e m
  simp only [symbolicMatrix, matrixAt, Matrix.map_apply, Matrix.of_apply, map_monomialValue]
  congr 1
  funext t
  cases t <;> simp

omit [Fintype row] [DecidableEq row] in
private theorem eval_pivot (ends : row → V × V) (x : V → Fin b → K)
    (c : CoeffIndex a b d → K) :
    (pivot (𝕜 := 𝕜) I ends).map (aeval (point I x c)).toRingHom =
      (matrixAt ends x).submatrix id I := by
  ext e i
  exact congrFun (congrFun (eval_symbolicMatrix (𝕜 := 𝕜) I ends x c) e) (I i)

set_option maxHeartbeats 600000 in
/-- Full row rank at a concrete tuple gives a pivot with nonzero determinant
polynomial. Specializing its chart recovers every coefficient and tracked entry. -/
theorem cover (ends : row → V × V) (mark : Fin j → V × Fin b)
    (hparams : ∀ I : Pivots 𝕜 a ends b d,
      Fintype.card (Vars V a b I.val) < Fintype.card (Fin j ⊕ CoeffIndex a b d))
    (x : V → Fin b → K) (c : CoeffIndex a b d → K)
    (hinj : Injective (fun e ↦ Sum.elim (x (ends e).1) (x (ends e).2)))
    (hd : Fintype.card row - 1 ≤ d)
    (hc : ∀ e l, edgeValue c (Sum.elim (x (ends e).1) (x (ends e).2)) l = 0) :
    ∃ I : Pivots 𝕜 a ends b d,
      (chart ends mark I (hparams I)).Realizes (Sum.elim (fun i ↦ x (mark i).1 (mark i).2) c) := by
  classical
  obtain ⟨I, hI⟩ := exists_pivot_minor (matrixAt ends x)
    (surjective_monomialMatrix _ hinj hd)
  let z := point I x c
  let f : Poly (V := V) (a := a) (𝕜 := 𝕜) I →+* K := (aeval z).toRingHom
  have hdet : f (pivot I ends).det ≠ 0 := by
    rw [RingHom.map_det]
    change ((pivot (𝕜 := 𝕜) I ends).map f).det ≠ 0
    rw [eval_pivot]
    exact hI
  let p : Pivots 𝕜 a ends b d := ⟨I, fun hz ↦ hdet (by rw [hz, map_zero])⟩
  refine ⟨p, z, hdet, ?_⟩
  have hsolve (l : Fin a) : (pivot I ends).map f *ᵥ (fun i ↦ c (l, I i)) = f ∘ rhs I ends l := by
    funext e
    have he : ∑ m, matrixAt ends x e m * c (l, m) = 0 := by
      simpa [edgeValue, matrixAt, mul_comm] using hc e l
    have hreindex := Fintype.sum_equiv (splitColumns I)
      (fun m ↦ matrixAt ends x e (splitColumns I m) * c (l, splitColumns I m))
      (fun m ↦ matrixAt ends x e m * c (l, m)) (fun _ ↦ rfl)
    rw [← hreindex, Fintype.sum_sum_type] at he
    simp only [splitColumns_inl, splitColumns_inr] at he
    have hfm (m : BoundedMonomial (EdgeCoord b) d) :
        f (symbolicMatrix I ends e m) = matrixAt ends x e m :=
      congrFun (congrFun (eval_symbolicMatrix I ends x c) e) m
    have hvar (m : Free I) : f (variableAt I (.inr (l, m))) = c (l, m.val) :=
      eval_variableAt I x c (.inr (l, m))
    change ((pivot I ends).map (aeval (point I x c)).toRingHom *ᵥ _) e = f (rhs I ends l e)
    rw [eval_pivot]
    simpa only [rhs, map_neg, map_sum, map_mul, hfm, hvar, Matrix.mulVec, dotProduct,
      Matrix.submatrix_apply, id_eq] using eq_neg_of_add_eq_zero_left he
  let M := pivot (a := a) (𝕜 := 𝕜) I ends
  let Q := M.det
  let g : Poly (V := V) (a := a) (𝕜 := 𝕜) I →+* Localization.Away Q := algebraMap _ _
  let spec : Localization.Away Q →+* K :=
    IsLocalization.Away.lift Q (g := f) (isUnit_iff_ne_zero.mpr hdet)
  funext i
  rcases i with i | ⟨l, m⟩
  · change x (mark i).1 (mark i).2 =
      spec (g (variableAt I (.inl (mark i))))
    simp only [spec, g, IsLocalization.Away.lift_eq]
    exact (eval_variableAt I x c (.inl (mark i))).symm
  · obtain ⟨m, rfl⟩ := (splitColumns I).surjective m
    have he : (splitColumns I).symm (splitColumns I m) = m := (splitColumns I).symm_apply_apply m
    change c (l, splitColumns I m) =
      spec (Sum.elim (cramerChart M (rhs I ends l))
          (fun n ↦ g (variableAt I (.inr (l, n))))
          ((splitColumns I).symm (splitColumns I m)))
    rw [he]
    rcases m with i | m
    · exact (eval_cramerChart (pivot I ends) (rhs I ends l) f hdet _ (hsolve l) i).symm
    · change c (l, m.val) = spec (g (variableAt I (.inr (l, m))))
      simp only [spec, g, IsLocalization.Away.lift_eq]
      exact (eval_variableAt I x c (.inr (l, m))).symm

end EvaluationChart

/-- The root coordinates cost `b * |R|` extra parameters, so we track one more
scalar than that in each joint incidence. -/
abbrev incidenceLength (R : Finset α) (b : ℕ) : ℕ := b * R.card + 1

open EvaluationChart

private theorem chart_param_bound (R : Finset α) (E : Finset (α × α)) (χ : α → Bool)
    (hbal : Balanced R E) {d : ℕ} (P : EqualityPattern R χ (incidenceLength R E.card))
    (I : (P.edges E : Type u) ↪ BoundedMonomial (EdgeCoord E.card) d) :
    Fintype.card (Vars P.Class (nonrootCount R) E.card I) <
      Fintype.card (Fin (incidenceLength R E.card) ⊕ CoeffIndex (nonrootCount R) E.card d) := by
  classical
  have hrows : Fintype.card (P.edges E : Type u) = (P.edges E).card := Fintype.card_coe _
  have hm := Fintype.card_congr (splitColumns I)
  rw [Fintype.card_sum, hrows] at hm
  have hr := Fintype.card_le_of_embedding P.root
  rw [Fintype.card_coe] at hr
  have he := P.balance_classes E hbal
  rw [Nat.mul_comm E.card (Fintype.card P.Class - R.card)] at he
  have hv : Fintype.card P.Class * E.card =
      (Fintype.card P.Class - R.card) * E.card + R.card * E.card := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hr]
  have hM : nonrootCount R * Fintype.card (BoundedMonomial (EdgeCoord E.card) d) =
      nonrootCount R * (P.edges E).card + nonrootCount R * Fintype.card (Free I) := by
    rw [← hm, Nat.mul_add]
  simp only [Vars, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, incidenceLength]
  have hc := (Nat.mul_comm R.card E.card).le
  rw [hv, hM]
  omega

private abbrev ChartIndex (𝕜 : Type v) [Field 𝕜] (R : Finset α) (E : Finset (α × α))
    (χ : α → Bool) (d : ℕ) : Type u := by
  classical
  exact Σ P : EqualityPattern R χ (incidenceLength R E.card),
    Pivots 𝕜 (nonrootCount R) (fun e : P.edges E ↦ e.val) E.card d

private def patternChart (𝕜 : Type v) [Field 𝕜] (R : Finset α) (E : Finset (α × α))
    (χ : α → Bool) (hbal : Balanced R E) {d : ℕ} (l : Nonroot R × Fin E.card)
    (i : ChartIndex 𝕜 R E χ d) :
    RationalChart 𝕜 (Fin (incidenceLength R E.card) ⊕ CoeffIndex (nonrootCount R) E.card d) := by
  classical
  exact chart (fun e : i.1.edges E ↦ e.val) (fun k ↦ (i.1.copy k l.1, l.2)) i.2
    (chart_param_bound R E χ hbal i.1 i.2.val)

/-- The nonroot scalar coordinates of an embedding in one coloured root fibre. -/
def fiberCoords {K : Type w} [Field K] {R : Finset α} {E : Finset (α × α)}
    {χ : α → Bool} {d : ℕ} {c : CoeffIndex (nonrootCount R) E.card d → K}
    {roots : R → HostVertex K E.card} (f : ColoredFiber R E χ c roots)
    (l : Nonroot R × Fin E.card) : K := vertexVector (f.val l.1) l.2

theorem fiberCoords_injective {K : Type w} [Field K] {R : Finset α} {E : Finset (α × α)}
    {χ : α → Bool} {d : ℕ} {c : CoeffIndex (nonrootCount R) E.card d → K}
    {roots : R → HostVertex K E.card} :
    Injective (fiberCoords (χ := χ) (c := c) (roots := roots)) := by
  intro f g he
  apply Subtype.ext
  apply Function.Embedding.ext
  intro x
  by_cases hx : x ∈ R
  · exact ((f.property.1 ⟨x, hx⟩).trans (g.property.1 ⟨x, hx⟩).symm)
  · apply vertex_eq_of_side_eq_of_vector_eq
    · exact (f.property.2.1 x).trans (g.property.2.1 x).symm
    · exact funext (fun k ↦ congrFun he (⟨x, hx⟩, k))

private theorem patternChart_cover {𝕜 : Type v} [Field 𝕜] {K : Type w} [Field K] [Algebra 𝕜 K]
    (R : Finset α) (E : Finset (α × α)) (χ : α → Bool) (hor : Oriented χ E) (hbal : Balanced R E)
    {d : ℕ} (hd : incidenceLength R E.card * E.card ≤ d)
    (c : CoeffIndex (nonrootCount R) E.card d → K) (roots : R → HostVertex K E.card)
    (l : Nonroot R × Fin E.card) (f : Fin (incidenceLength R E.card) → ColoredFiber R E χ c roots) :
    ∃ i : ChartIndex 𝕜 R E χ d,
      (patternChart 𝕜 R E χ hbal l i).Realizes (Sum.elim (fun k ↦ fiberCoords (f k) l) c) := by
  classical
  have hj : 0 < incidenceLength R E.card := Nat.succ_pos _
  let P := EqualityPattern.ofTuple f hj
  let z := EqualityPattern.realize f hj
  let x (p : P.Class) : Fin E.card → K := vertexVector (z p)
  let mark (i : Fin (incidenceLength R E.card)) := (P.copy i l.1, l.2)
  have hedge (e : P.edges E) : ∃ i, ∃ q ∈ E, (P.copy i).prodMap (P.copy i) q = e.val :=
    (P.mem_edges_iff E e.val).1 e.property
  have hside (e : P.edges E) : vertexSide (z e.val.1) = false ∧ vertexSide (z e.val.2) = true := by
    obtain ⟨i, q, hq, he⟩ := hedge e
    have h1 : P.copy i q.1 = e.val.1 := congrArg Prod.fst he
    have h2 : P.copy i q.2 = e.val.2 := congrArg Prod.snd he
    obtain ⟨hleft, hright⟩ := hor q hq
    rw [← h1, ← h2]
    change vertexSide (EqualityPattern.realize f hj ((EqualityPattern.ofTuple f hj).copy i q.1)) = false ∧ _
    rw [EqualityPattern.realize_copy, show z (P.copy i q.2) = (f i).val q.2 from
      EqualityPattern.realize_copy f hj i q.2]
    exact ⟨((f i).property.2.1 q.1).trans hleft, ((f i).property.2.1 q.2).trans hright⟩
  have hinj : Injective (fun e : P.edges E ↦ Sum.elim (x e.val.1) (x e.val.2)) := by
    intro e e' he
    apply Subtype.ext
    apply Prod.ext <;> apply z.injective <;> apply vertex_eq_of_side_eq_of_vector_eq
    · exact (hside e).1.trans (hside e').1.symm
    · exact funext (fun k ↦ congrFun he (Sum.inl k))
    · exact (hside e).2.trans (hside e').2.symm
    · exact funext (fun k ↦ congrFun he (Sum.inr k))
  have hvan (e : P.edges E) (k : Fin (nonrootCount R)) :
      edgeValue c (Sum.elim (x e.val.1) (x e.val.2)) k = 0 := by
    obtain ⟨i, q, hq, he⟩ := hedge e
    have h1 : P.copy i q.1 = e.val.1 := congrArg Prod.fst he
    have h2 : P.copy i q.2 = e.val.2 := congrArg Prod.snd he
    rw [← h1, ← h2]
    simpa only [x, z, P, EqualityPattern.realize_copy] using (f i).property.2.2 q hq k
  have hrows : Fintype.card (P.edges E : Type u) - 1 ≤ d := by
    rw [Fintype.card_coe]
    exact ((Nat.sub_le ..).trans (P.card_edges_le E)).trans hd
  obtain ⟨I, hI⟩ := cover (𝕜 := 𝕜) (fun e : P.edges E ↦ e.val) mark
    (fun I ↦ chart_param_bound R E χ hbal P I.val) x c hinj hrows hvan
  refine ⟨⟨P, I⟩, ?_⟩
  have hm (i : Fin (incidenceLength R E.card)) : x (mark i).1 (mark i).2 = fiberCoords (f i) l := by
    simp [x, mark, z, P, fiberCoords]
  change (chart (fun e : P.edges E ↦ e.val) mark I _).Realizes _
  simpa only [hm] using hI

set_option maxHeartbeats 1200000 in
/-- A single nonzero guard over the ground field bounds every coloured root fibre
uniformly over all extension fields, even infinite ones. The charts cover ordered
lists with repeats, which is needed for all Cartesian grids in the fibre argument. -/
theorem exists_colored_fiber_guard (𝕜 : Type v) [Field 𝕜] (R : Finset α)
    (E : Finset (α × α)) (χ : α → Bool) (hor : Oriented χ E) (hbal : Balanced R E)
    {d : ℕ} (hd : incidenceLength R E.card * E.card ≤ d) :
    ∃ H : MvPolynomial (CoeffIndex (nonrootCount R) E.card d) 𝕜, H ≠ 0 ∧ ∃ B : ℕ,
      ∀ (K : Type w) [Field K] [Algebra 𝕜 K] (c : CoeffIndex (nonrootCount R) E.card d → K),
        aeval c H ≠ 0 → ∀ roots : R → HostVertex K E.card,
          Finite (ColoredFiber R E χ c roots) ∧ Nat.card (ColoredFiber R E χ c roots) ≤ B := by
  classical
  let κ := ChartIndex 𝕜 R E χ d
  let : Fintype κ := Fintype.ofFinite _
  obtain ⟨H, hH, B, hB⟩ := exists_fiber_chart_guard (κ := fun _ ↦ κ)
    (fun l i ↦ patternChart 𝕜 R E χ hbal l i)
  let C := B ^ Fintype.card (Nonroot R × Fin E.card)
  refine ⟨H, hH, C, ?_⟩
  intro K _ _ c hc roots
  let S := ColoredFiber R E χ c roots
  have hbound (T : Type (max u w)) [Fintype T] (g : T ↪ S) : Fintype.card T ≤ C := by
    apply hB K c hc T (fiberCoords ∘ g) (fiberCoords_injective.comp g.injective)
    intro l f
    exact patternChart_cover R E χ hor hbal hd c roots l (g ∘ f)
  have hfinite : Finite S := by
    apply not_infinite_iff_finite.1
    intro h
    let : Infinite S := h
    let g : ULift.{max u w} (Fin (C + 1)) ↪ S :=
      ((Equiv.ulift : ULift.{max u w} (Fin (C + 1)) ≃ Fin (C + 1)).toEmbedding.trans
        ⟨Fin.val, Fin.val_injective⟩).trans (Infinite.natEmbedding S)
    have hh := hbound _ g
    simp at hh
  let : Finite S := hfinite
  let : Fintype S := Fintype.ofFinite _
  refine ⟨hfinite, ?_⟩
  change Nat.card S ≤ C
  rw [Nat.card_eq_fintype_card]
  exact hbound _ (Function.Embedding.refl _)

end

end Erdos571Rooted
