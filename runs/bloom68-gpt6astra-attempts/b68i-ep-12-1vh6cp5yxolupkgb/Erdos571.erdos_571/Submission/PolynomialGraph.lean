import Submission.RootedGraph
import Submission.LowerPolynomialTools
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Fixed-coefficient polynomial graphs

All coefficient indices depend only on the rooted graph.  We use the box of
monomials with each exponent at most `degree F`; it contains every monomial of
that total degree.  `Coord F = Bool × Fin F.b` is the two-block version of
`Fin (2 * F.b)`.  The graph itself is defined over every commutative semiring;
the escape theorem will apply over arbitrary characteristic-two fields.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace TuranLower.PolynomialGraph

open scoped BigOperators

variable (F : Turan.RootedGraph)

/-- Number of scalar root parameters. -/
def rootDimension : ℕ := F.b * F.roots.card
/-- Number of copies in the transcendence-degree argument. -/
def sampleSize : ℕ := rootDimension F + 1
/-- Interpolation degree, fixed independently of the field. -/
def degree : ℕ := sampleSize F * F.b - 1

/-- The two ordered blocks of edge coordinates (false block first). -/
abbrev Coord := Bool × Fin F.b
/-- A rectangular monomial box; larger than the total-degree simplex. -/
abbrev Mono := Coord F → Fin (degree F + 1)
/-- One independent coefficient block for each of the `a` equations. -/
abbrev CoeffIndex := Fin F.a × Mono F
/-- Total number of coefficients. -/
def coeffCount : ℕ := Fintype.card (CoeffIndex F)

/-- The two disjoint copies of affine `b`-space. -/
abbrev Vertex (K : Type*) := Bool × (Fin F.b → K)

/-- Concatenate a left point and a right point without arithmetic reindexing. -/
def pairPoint {K : Type*} (x y : Fin F.b → K) : Coord F → K :=
  fun j => if j.1 then y j.2 else x j.2

@[simp] theorem pairPoint_false {K : Type*} (x y : Fin F.b → K) (j : Fin F.b) :
    pairPoint F x y (false, j) = x j := rfl
@[simp] theorem pairPoint_true {K : Type*} (x y : Fin F.b → K) (j : Fin F.b) :
    pairPoint F x y (true, j) = y j := rfl

theorem pairPoint_injective {K : Type*} :
    Function.Injective (fun xy : (Fin F.b → K) × (Fin F.b → K) => pairPoint F xy.1 xy.2) := by
  intro x y h
  exact Prod.ext (funext fun j => congrFun h (false, j))
    (funext fun j => congrFun h (true, j))

/-- Evaluation of an individual box monomial. -/
def monomialValue {K : Type*} [CommSemiring K] (m : Mono F) (x : Coord F → K) : K :=
  ∏ j, x j ^ (m j).val

/-- The fixed-coefficient polynomial evaluation. -/
def evaluate {K : Type*} [CommSemiring K] (C : CoeffIndex F → K)
    (i : Fin F.a) (x : Coord F → K) : K :=
  ∑ m, C (i, m) * monomialValue F m x

/-- The same equation as an ordinary multivariate polynomial. -/
def polynomial {K : Type*} [CommSemiring K] (C : CoeffIndex F → K)
    (i : Fin F.a) : MvPolynomial (Coord F) K :=
  ∑ m, MvPolynomial.C (C (i, m)) * ∏ j, MvPolynomial.X j ^ (m j).val

@[simp] theorem eval_polynomial {K : Type*} [CommSemiring K]
    (C : CoeffIndex F → K) (i : Fin F.a) (x : Coord F → K) :
    MvPolynomial.eval x (polynomial F C i) = evaluate F C i x := by
  classical
  simp [polynomial, evaluate, monomialValue]

/-- All equations vanish at a potential left-right edge. -/
def EdgeCondition {K : Type*} [CommSemiring K] (C : CoeffIndex F → K)
    (x y : Fin F.b → K) : Prop :=
  ∀ i, evaluate F C i (pairPoint F x y) = 0

/-- Native undirected simple graph, with no edges within either colour class. -/
def graph {K : Type*} [CommSemiring K] (C : CoeffIndex F → K) :
    SimpleGraph (Vertex F K) where
  Adj x y := x.1 ≠ y.1 ∧
    EdgeCondition F C (if x.1 then y.2 else x.2) (if x.1 then x.2 else y.2)
  symm := ⟨by
    rintro ⟨c, x⟩ ⟨d, y⟩ h
    cases c <;> cases d <;> simp_all⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

@[simp] theorem graph_adj_left_right {K : Type*} [CommSemiring K]
    (C : CoeffIndex F → K) (x y : Fin F.b → K) :
    (graph F C).Adj (false, x) (true, y) ↔ EdgeCondition F C x y := by
  simp [graph]

@[simp] theorem graph_adj_right_left {K : Type*} [CommSemiring K]
    (C : CoeffIndex F → K) (x y : Fin F.b → K) :
    (graph F C).Adj (true, y) (false, x) ↔ EdgeCondition F C x y := by
  simp [graph]

@[simp] theorem graph_not_adj_same {K : Type*} [CommSemiring K]
    (C : CoeffIndex F → K) (c : Bool) (x y : Fin F.b → K) :
    ¬ (graph F C).Adj (c, x) (c, y) := by
  simp [graph]

theorem proper {K : Type*} [CommSemiring K] (C : CoeffIndex F → K) :
    Turan.ProperBoolColor (graph F C) Prod.fst := fun _ _ h => h.1

@[simp] theorem card_coeffIndex :
    Fintype.card (CoeffIndex F) = F.a * Fintype.card (Mono F) := by simp

@[simp] theorem card_vertex {K : Type*} [Fintype K] :
    Fintype.card (Vertex F K) = 2 * Fintype.card K ^ F.b := by simp

theorem degree_pos (hF : F.Admissible) : 1 ≤ degree F := by
  have hb := hF.b_pos
  have hr := Finset.card_pos.mpr hF.2.1
  have hu : 1 ≤ rootDimension F := Nat.mul_pos hb hr
  have hs : 2 ≤ sampleSize F := by dsimp [sampleSize]; omega
  have hh := Nat.mul_le_mul hs hb
  dsimp [degree]
  omega

/-- The finitely-supported exponent vector of a box monomial. -/
def exponent (m : Mono F) : Coord F →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun j => (m j).val)

@[simp] theorem exponent_apply (m : Mono F) (j : Coord F) :
    exponent F m j = (m j).val := rfl

theorem exponent_injective : Function.Injective (exponent F) := by
  intro m n h
  funext j
  exact Fin.ext (congrArg (fun d => d j) h)

/-- The box contains the support of every polynomial of total degree at most `D`. -/
theorem eval_eq_box_sum {K : Type*} [CommSemiring K]
    (p : MvPolynomial (Coord F) K) (hp : p.totalDegree ≤ degree F) (x : Coord F → K) :
    MvPolynomial.eval x p =
      ∑ m : Mono F, p.coeff (exponent F m) * monomialValue F m x := by
  classical
  have hsupport : p.support ⊆ Finset.univ.image (exponent F) := by
    intro d hd
    let m : Mono F := fun j => ⟨d j, Nat.lt_succ_of_le
      ((MvPolynomial.monomial_le_degreeOf j hd).trans
        ((MvPolynomial.degreeOf_le_totalDegree p j).trans hp))⟩
    exact Finset.mem_image.mpr ⟨m, Finset.mem_univ _, by ext; rfl⟩
  rw [MvPolynomial.eval_eq']
  calc
    _ = ∑ d ∈ Finset.univ.image (exponent F), p.coeff d * ∏ j, x j ^ d j := by
      apply Finset.sum_subset hsupport
      intro d _ hd
      have hc : p.coeff d = 0 := by simpa only [MvPolynomial.mem_support_iff, not_not] using hd
      simp [hc]
    _ = _ := by
      rw [Finset.sum_image (fun _ _ _ _ h => exponent_injective F h)]
      rfl

/-- Monomial evaluation matrix on any finite family of edge-coordinate points. -/
def evaluationMatrix {K ι : Type*} [CommSemiring K] (x : ι → Coord F → K) :
    Matrix ι (Mono F) K := fun i m => monomialValue F m (x i)

/-- Full row rank over every field, with no field-cardinality restriction. -/
theorem evaluationMatrix_surjective {K ι : Type*} [Field K] [Fintype ι]
    (x : ι → Coord F → K) (hx : Function.Injective x)
    (hD : Fintype.card ι - 1 ≤ degree F) :
    Function.Surjective (evaluationMatrix F x).mulVecLin := by
  classical
  intro values
  obtain ⟨p, hp, hv⟩ := TuranLower.exists_interpolation_polynomial x hx values
  refine ⟨fun m => p.coeff (exponent F m), ?_⟩
  funext i
  change (∑ m, monomialValue F m (x i) * p.coeff (exponent F m)) = values i
  simpa only [mul_comm] using ((eval_eq_box_sum F p (hp.trans hD) (x i)).symm.trans (hv i))

/-- Coordinates of an unordered bichromatic pair, ordered false-to-true. -/
def edgeCoordinates {K : Type*} (x y : Vertex F K) : Coord F → K :=
  pairPoint F (if x.1 then y.2 else x.2) (if x.1 then x.2 else y.2)

theorem edgeCoordinates_eq_imp {K : Type*} {x y z w : Vertex F K}
    (hxy : x.1 ≠ y.1) (hzw : z.1 ≠ w.1)
    (h : edgeCoordinates F x y = edgeCoordinates F z w) : s(x, y) = s(z, w) := by
  obtain ⟨cx, x⟩ := x
  obtain ⟨cy, y⟩ := y
  obtain ⟨cz, z⟩ := z
  obtain ⟨cw, w⟩ := w
  cases cx <;> cases cy <;> cases cz <;> cases cw <;>
    simp only [ne_eq, not_true_eq_false] at hxy hzw
  all_goals
    have h₀ := fun j => congrFun h (false, j)
    have h₁ := fun j => congrFun h (true, j)
    dsimp [edgeCoordinates, pairPoint] at h₀ h₁
    have hx := funext h₀
    have hy := funext h₁
    cases hx
    cases hy
    simp [Sym2.eq_swap]

end TuranLower.PolynomialGraph
