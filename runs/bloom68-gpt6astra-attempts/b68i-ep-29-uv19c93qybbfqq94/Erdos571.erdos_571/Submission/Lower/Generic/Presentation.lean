import Submission.Rooted.Basic
import Submission.Lower.Geometry

/-!
# The fixed random-polynomial rooted-copy presentation

There is one coefficient for each polynomial label and each box monomial. The
endpoint variables are in two blocks (`false`, `true`), independently of the
original orientation of the graph's edge labels. The inequations impose vertex
injectivity within each host part, including collisions with roots.
-/

noncomputable section

namespace Submission.Lower.Generic

open Erdos571.Rooted MvPolynomial
open Submission.Lower.Geometry Submission.Lower.Geometry.Presentation
open scoped BigOperators

variable (F : Graph)

def sampleSize : ℕ := F.b * F.r + 1

def degree : ℕ := sampleSize F * F.b

abbrev EndpointCoord := Bool × Fin F.b
abbrev Monomial := EndpointCoord F → Fin (degree F + 1)
abbrev Coeff := Fin F.a × Monomial F
abbrev RootCoord := F.Root × Fin F.b
abbrev NonrootCoord := F.Nonroot × Fin F.b
abbrev Coord := (Coeff F ⊕ RootCoord F) ⊕ NonrootCoord F

@[simp] theorem card_endpointCoord : Fintype.card (EndpointCoord F) = 2 * F.b := by
  simp [EndpointCoord]

@[simp] theorem card_coeff : Fintype.card (Coeff F) =
    F.a * (degree F + 1) ^ (2 * F.b) := by
  simp [Coeff, Monomial]

/-- Select the endpoint lying in the specified host part. -/
def endpoint (c : F.Bicoloring) (e : F.Edge) (s : Bool) : F.Vertex :=
  if c.side (F.ends.left e) = s then F.ends.left e else F.ends.right e

@[simp] theorem side_endpoint (c : F.Bicoloring) (e : F.Edge) (s : Bool) :
    c.side (endpoint F c e s) = s := by
  have h := c.proper e
  cases hl : c.side (F.ends.left e) <;>
    cases hr : c.side (F.ends.right e) <;> cases s <;> simp_all [endpoint]

theorem endpoint_left (c : F.Bicoloring) (e : F.Edge) :
    endpoint F c e (c.side (F.ends.left e)) = F.ends.left e := by
  simp [endpoint]

theorem endpoint_right (c : F.Bicoloring) (e : F.Edge) :
    endpoint F c e (c.side (F.ends.right e)) = F.ends.right e := by
  simp [endpoint, c.proper e]

theorem endpoint_injective (c : F.Bicoloring) :
    Function.Injective (fun e => endpoint F c e) := by
  intro e f h
  apply F.ends.unique e f
  have h₁ := congrFun h (c.side (F.ends.left e))
  have h₂ := congrFun h (c.side (F.ends.right e))
  dsimp only at h₁ h₂
  rw [endpoint_left] at h₁
  rw [endpoint_right] at h₂
  by_cases hs : c.side (F.ends.left f) = c.side (F.ends.left e)
  · left
    rw [endpoint, if_pos hs] at h₁
    have hs' : c.side (F.ends.left f) ≠ c.side (F.ends.right e) :=
      hs ▸ c.proper e
    rw [endpoint, if_neg hs'] at h₂
    exact ⟨h₁, h₂⟩
  · right
    rw [endpoint, if_neg hs] at h₁
    have hs' : c.side (F.ends.left f) = c.side (F.ends.right e) := by
      have hp := c.proper e
      cases hle : c.side (F.ends.left e) <;>
        cases hre : c.side (F.ends.right e) <;>
        cases hlf : c.side (F.ends.left f) <;> simp_all
    rw [endpoint, if_pos hs'] at h₂
    exact ⟨h₁, h₂⟩

/-- Coordinate label of an arbitrary vertex, roots included. -/
def vertexCoord : F.Vertex → Fin F.b → Coord F
  | .inl r, j => .inl (.inr (r, j))
  | .inr n, j => .inr (n, j)

/-- The coefficient-linear polynomial evaluated at a graph edge. -/
def edgeEquation (c : F.Bicoloring) (i : Fin F.a) (e : F.Edge) :
    MvPolynomial (Coord F) (ZMod 2) :=
  ∑ m : Monomial F, X (.inl (.inl (i, m))) *
    ∏ j : EndpointCoord F, X (vertexCoord F (endpoint F c e j.1) j.2) ^ (m j).val

/-- The value of one of the edge polynomials at a pair of host vertices. -/
def polynomialValue {K : Type*} [CommSemiring K]
    (coeff : Coeff F → K) (i : Fin F.a) (z : EndpointCoord F → K) : K :=
  ∑ m : Monomial F, coeff (i, m) * ∏ j : EndpointCoord F, z j ^ (m j).val

/-- A fixed family over the prime field; the extension field is not a parameter
of this definition. All vertices on a given side are required to be distinct. -/
def fixedPresentation (c : F.Bicoloring) : Presentation (ZMod 2) (Coord F) :=
  (Presentation.all fun ie : Fin F.a × F.Edge =>
    Presentation.equation (edgeEquation F c ie.1 ie.2)).inter
    (Presentation.all fun s : Bool =>
      Presentation.injectiveTuples fun (v : {v : F.Vertex // c.side v = s}) j =>
        vertexCoord F v.val j)

/-- The host vertex includes its part, so equal vectors in opposite parts are
allowed. This is the injectivity notion used in the union-of-copies argument. -/
def hostVertex {K : Type*} (c : F.Bicoloring) (root : RootCoord F → K)
    (x : NonrootCoord F → K) (v : F.Vertex) : Bool × (Fin F.b → K) :=
  (c.side v, fun j => Sum.elim root x (v.map (fun r => (r, j)) (fun n => (n, j))))

@[simp] theorem realize_fixedPresentation {K : Type*} [Field K] [Algebra (ZMod 2) K]
    (c : F.Bicoloring) (coeff : Coeff F → K) (root : RootCoord F → K)
    (x : NonrootCoord F → K) :
    (fixedPresentation F c).Realize (Sum.elim (Sum.elim coeff root) x) ↔
      (∀ (i : Fin F.a) (e : F.Edge), polynomialValue F coeff i
        (fun j => (hostVertex F c root x (endpoint F c e j.1)).2 j.2) = 0) ∧
      Function.Injective (hostVertex F c root x) := by
  classical
  have hv (v : F.Vertex) (j : Fin F.b) :
      (Sum.elim (Sum.elim coeff root) x) (vertexCoord F v j) =
        (hostVertex F c root x v).2 j := by
    cases v <;> rfl
  simp only [fixedPresentation, realize_inter, realize_all, realize_equation,
    edgeEquation, map_sum, map_mul, map_prod, map_pow, aeval_X,
    Sum.elim_inl, hv, realize_injectiveTuples]
  constructor
  · rintro ⟨he, hi⟩
    refine ⟨fun i e => he (i, e), ?_⟩
    intro v w h
    have hs : c.side v = c.side w := congrArg Prod.fst h
    have hh := hi (c.side w) (a₁ := ⟨v, hs⟩) (a₂ := ⟨w, rfl⟩)
      (congrArg Prod.snd h)
    exact congrArg Subtype.val hh
  · rintro ⟨he, hi⟩
    refine ⟨fun ie => he ie.1 ie.2, ?_⟩
    intro s v w h
    apply Subtype.ext
    apply hi
    exact Prod.ext (v.property.trans w.property.symm) h

@[simp] theorem mem_fixed_fiber {K : Type*} [Field K] [Algebra (ZMod 2) K]
    (c : F.Bicoloring) (coeff : Coeff F → K) (root : RootCoord F → K)
    (x : NonrootCoord F → K) :
    x ∈ (fixedPresentation F c).fiber (Sum.elim coeff root) ↔
      (∀ (i : Fin F.a) (e : F.Edge), polynomialValue F coeff i
        (fun j => (hostVertex F c root x (endpoint F c e j.1)).2 j.2) = 0) ∧
      Function.Injective (hostVertex F c root x) :=
  realize_fixedPresentation F c coeff root x

/-- Explicitly record the nonroot--root collision exclusion. Requiring only
injectivity among nonroots would not suffice for union balance. -/
theorem fiber_nonroot_root_ne {K : Type*} [Field K] [Algebra (ZMod 2) K]
    (c : F.Bicoloring) (coeff : Coeff F → K) (root : RootCoord F → K)
    {x : NonrootCoord F → K}
    (hx : x ∈ (fixedPresentation F c).fiber (Sum.elim coeff root))
    (n : F.Nonroot) (r : F.Root) (hs : c.side (.inr n) = c.side (.inl r)) :
    (fun j => x (n, j)) ≠ (fun j => root (r, j)) := by
  intro heq
  have hi := ((mem_fixed_fiber F c coeff root x).mp hx).2
  have hv : hostVertex F c root x (.inr n) = hostVertex F c root x (.inl r) :=
    Prod.ext hs heq
  cases hi hv

end Submission.Lower.Generic
