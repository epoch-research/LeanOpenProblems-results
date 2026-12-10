import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.List.ChainOfFn
import Mathlib.Data.List.FinRange
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic

/-!
# Finite rooted simple paths for protected Pósa rotations

An `IndexedPath G a n` has `n` edges and `n+1` distinct original vertices.
It is a finite representation, not an abstract rotation certificate. Its
`toWalk` is an actual mathlib `G.Walk a last`, with exactly the listed support.
All adjacency assertions refer to the unchanged graph `G`.
-/

set_option autoImplicit false

namespace ProtectedRotation

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {a : V} {n : ℕ}

/-- A rooted vertex-simple path, indexed from `0` through `n`. -/
@[ext]
structure IndexedPath (G : SimpleGraph V) (a : V) (n : ℕ) where
  vertex : Fin (n + 1) → V
  injective : Function.Injective vertex
  root : vertex 0 = a
  adjacent : ∀ (i : ℕ) (hi : i < n),
    G.Adj (vertex ⟨i, by omega⟩) (vertex ⟨i + 1, by omega⟩)

namespace IndexedPath

instance : CoeFun (IndexedPath G a n) (fun _ => Fin (n + 1) → V) := ⟨vertex⟩

/-- The endpoint that is not fixed by rotations. -/
def last (p : IndexedPath G a n) : V := p (Fin.last n)

/-- The ordered vertex list, without repeating either endpoint. -/
def vertices (p : IndexedPath G a n) : List V := List.ofFn p.vertex

@[simp] theorem length_vertices (p : IndexedPath G a n) : p.vertices.length = n + 1 := by
  simp [vertices]

@[simp] theorem mem_vertices (p : IndexedPath G a n) (v : V) :
    v ∈ p.vertices ↔ ∃ i, p i = v := by
  simp only [vertices, List.mem_ofFn]

@[simp] theorem vertices_ne_nil (p : IndexedPath G a n) : p.vertices ≠ [] := by
  simp [vertices]

theorem vertices_nodup (p : IndexedPath G a n) : p.vertices.Nodup :=
  List.nodup_ofFn_ofInjective p.injective

theorem vertices_chain (p : IndexedPath G a n) : p.vertices.IsChain G.Adj := by
  apply List.isChain_ofFn.mpr
  intro i hi
  exact p.adjacent i (by omega)

@[simp] theorem head_vertices (p : IndexedPath G a n) :
    p.vertices.head p.vertices_ne_nil = a := by
  simpa [vertices] using p.root

@[simp] theorem getLast_vertices (p : IndexedPath G a n) :
    p.vertices.getLast p.vertices_ne_nil = p.last := by
  exact List.getLast_ofFn p.vertices_ne_nil

/-- Conversion to a genuine walk in the original graph. -/
def toWalk (p : IndexedPath G a n) : G.Walk a p.last :=
  (Walk.ofSupport p.vertices p.vertices_ne_nil p.vertices_chain).copy
    p.head_vertices p.getLast_vertices

@[simp] theorem support_toWalk (p : IndexedPath G a n) : p.toWalk.support = p.vertices := by
  simp [toWalk]

@[simp] theorem length_toWalk (p : IndexedPath G a n) : p.toWalk.length = n := by
  simp [toWalk]

theorem isPath_toWalk (p : IndexedPath G a n) : p.toWalk.IsPath := by
  apply Walk.IsPath.mk'
  simpa using p.vertices_nodup

/-- Every mathlib simple walk has the finite indexed representation used here.
Thus maximizing indexed paths really maximizes all rooted simple walks. -/
def ofWalk {b : V} (q : G.Walk a b) (hq : q.IsPath) : IndexedPath G a q.length where
  vertex := fun i => q.getVert i.val
  injective := by
    intro i j hij
    apply Fin.ext
    exact hq.getVert_injOn (by simpa only [Set.mem_ofPred_eq] using Nat.le_of_lt_succ i.isLt)
      (by simpa only [Set.mem_ofPred_eq] using Nat.le_of_lt_succ j.isLt) hij
  root := q.getVert_zero
  adjacent := fun _ hi => q.adj_getVert_succ hi

@[simp] theorem last_ofWalk {b : V} (q : G.Walk a b) (hq : q.IsPath) :
    (ofWalk q hq).last = b := q.getVert_length

/-- The one-vertex path. -/
def singleton (G : SimpleGraph V) (a : V) : IndexedPath G a 0 where
  vertex := fun _ => a
  injective := by
    intro i j _
    apply Fin.ext
    omega
  root := rfl
  adjacent := by omega

instance [Finite V] : Finite (IndexedPath G a n) :=
  Finite.of_injective IndexedPath.vertex (fun _ _ h => IndexedPath.ext h)

noncomputable instance [Fintype V] : Fintype (IndexedPath G a n) := Fintype.ofFinite _

/-- Simplicity bounds the order by the number of original labels. -/
theorem length_lt_card [Fintype V] (p : IndexedPath G a n) : n < Fintype.card V := by
  have := Fintype.card_le_of_injective p.vertex p.injective
  simp only [Fintype.card_fin] at this
  omega

/-- Append an original neighbor outside the path. -/
def extend (p : IndexedPath G a n) (v : V) (hadj : G.Adj p.last v)
    (hv : v ∉ Set.range p.vertex) : IndexedPath G a (n + 1) where
  vertex := Fin.snoc p.vertex v
  injective := Fin.snoc_injective_of_injective p.injective hv
  root := by simpa using p.root
  adjacent := by
    intro i hi
    by_cases h : i < n
    · have h₀ : (⟨i, by omega⟩ : Fin (n + 1 + 1)) =
          (⟨i, by omega⟩ : Fin (n + 1)).castSucc := rfl
      have h₁ : (⟨i + 1, by omega⟩ : Fin (n + 1 + 1)) =
          (⟨i + 1, by omega⟩ : Fin (n + 1)).castSucc := rfl
      rw [h₀, h₁, Fin.snoc_castSucc, Fin.snoc_castSucc]
      exact p.adjacent i h
    · have hieq : i = n := by omega
      subst i
      simpa only [show (⟨n, by omega⟩ : Fin (n + 1 + 1)) =
          (Fin.last n).castSucc from rfl,
        show (⟨n + 1, by omega⟩ : Fin (n + 1 + 1)) = Fin.last (n + 1) from rfl,
        Fin.snoc_castSucc, Fin.snoc_last, last] using hadj

/-- Longest among all simple paths with this fixed root, not merely in a
chosen rotation class. -/
def IsLongest (_p : IndexedPath G a n) : Prop :=
  ∀ (m : ℕ), IndexedPath G a m → m ≤ n

/-- Standard-walk interface to rooted maximality. -/
theorem IsLongest.walk_length_le {p : IndexedPath G a n} (hp : p.IsLongest)
    {b : V} (q : G.Walk a b) (hq : q.IsPath) : q.length ≤ p.toWalk.length := by
  simpa only [length_toWalk] using hp q.length (ofWalk q hq)

/-- The finite representation does not omit any rooted vertex-simple paths. -/
theorem isLongest_iff_walk (p : IndexedPath G a n) :
    p.IsLongest ↔ ∀ (b : V) (q : G.Walk a b), q.IsPath → q.length ≤ p.toWalk.length := by
  constructor
  · intro hp b q hq
    exact hp.walk_length_le q hq
  · intro hp m q
    simpa only [length_toWalk] using hp q.last q.toWalk q.isPath_toWalk

/-- A longest rooted path exists by finite bounded maximization. -/
theorem exists_longest [Fintype V] (G : SimpleGraph V) (a : V) :
    ∃ n, ∃ p : IndexedPath G a n, p.IsLongest := by
  classical
  let s := (Finset.range (Fintype.card V)).filter (fun m => Nonempty (IndexedPath G a m))
  have hs : s.Nonempty := by
    refine ⟨0, Finset.mem_filter.mpr ⟨?_, ⟨singleton G a⟩⟩⟩
    exact Finset.mem_range.mpr (singleton G a).length_lt_card
  obtain ⟨n, hn, hmax⟩ := s.exists_max_image id hs
  obtain ⟨p⟩ := (Finset.mem_filter.mp hn).2
  refine ⟨n, p, fun m q => ?_⟩
  exact hmax m (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr q.length_lt_card, ⟨q⟩⟩)

/-- Maximal rooted length forbids *every original* neighbor outside the path. -/
theorem IsLongest.neighbor_mem {p : IndexedPath G a n} (h : p.IsLongest)
    (q : IndexedPath G a n) {v : V} (hv : G.Adj q.last v) :
    v ∈ Set.range q.vertex := by
  by_contra hn
  have := h (n + 1) (q.extend v hv hn)
  omega

/-- Suffix beginning at index `i`; it is itself an actual simple path. -/
def suffix (p : IndexedPath G a n) (i : Fin (n + 1)) :
    IndexedPath G (p i) (n - i.val) where
  vertex := fun k => p ⟨i.val + k.val, by omega⟩
  injective := by
    intro j k h
    have := congrArg Fin.val (p.injective h)
    change i.val + j.val = i.val + k.val at this
    apply Fin.ext
    omega
  root := by simp
  adjacent := by
    intro j hj
    simpa only [Nat.add_assoc] using p.adjacent (i.val + j) (by omega)

@[simp] theorem suffix_apply (p : IndexedPath G a n) (i : Fin (n + 1))
    (k : Fin (n - i.val + 1)) : p.suffix i k = p ⟨i.val + k.val, by omega⟩ := rfl

@[simp] theorem last_suffix (p : IndexedPath G a n) (i : Fin (n + 1)) :
    (p.suffix i).last = p.last := by
  unfold last
  simp only [suffix_apply, Fin.val_last]
  congr 1
  apply Fin.ext
  simp only [Fin.val_last]
  omega

/-- Unordered consecutive pairs of the *path*, distinguished from ambient
adjacency (which can also include arbitrary chords). -/
def Neighbor (p : IndexedPath G a n) (x y : V) : Prop :=
  ∃ (i : ℕ) (hi : i < n),
    (p ⟨i, by omega⟩ = x ∧ p ⟨i + 1, by omega⟩ = y) ∨
    (p ⟨i, by omega⟩ = y ∧ p ⟨i + 1, by omega⟩ = x)

theorem Neighbor.symm {p : IndexedPath G a n} {x y : V} (h : p.Neighbor x y) :
    p.Neighbor y x := by
  obtain ⟨i, hi, h⟩ := h
  exact ⟨i, hi, h.symm⟩

theorem Neighbor.adj {p : IndexedPath G a n} {x y : V} (h : p.Neighbor x y) :
    G.Adj x y := by
  obtain ⟨i, hi, h | h⟩ := h
  · simpa only [h.1, h.2] using p.adjacent i hi
  · simpa only [h.1, h.2] using (p.adjacent i hi).symm

end IndexedPath
end ProtectedRotation
