import Submission.ConflictBadCycleMoment
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix

/-!
# Walk fibers and the adjacency matrix

A path homomorphism with prescribed endpoints is explicitly equivalent
to a Mathlib graph walk of the prescribed length.  Consequently its fiber
cardinality is an adjacency-matrix power entry.  This bridge lets ordinary
finite-matrix inequalities be applied to the actual paired-walk counts.
-/

open Finset SimpleGraph
open scoped BigOperators Classical

namespace E571ConflictWalkAverage

open E571ConflictFiberAverage

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Build a Mathlib walk from a finite sequence with adjacent successive
vertices. -/
def walkFromSequence : (k : ℕ) → (f : Fin (k+1) → V) →
    (∀ i : Fin k, G.Adj (f ⟨i.val, by have := i.isLt; omega⟩)
      (f ⟨i.val+1, by have := i.isLt; omega⟩)) →
    G.Walk (f ⟨0, by omega⟩) (f ⟨k, by omega⟩)
  | 0, f, _ => .nil
  | k+1, f, hf =>
      .cons (hf ⟨0, by omega⟩)
        (walkFromSequence k (fun u => f ⟨u.val+1, by have := u.isLt; omega⟩)
          (fun i => hf ⟨i.val+1, by have := i.isLt; omega⟩))

/-- The constructed walk has exactly the prescribed length. -/
theorem walkFromSequence_length : ∀ (k : ℕ) (f : Fin (k+1) → V)
    (hf : ∀ i : Fin k, G.Adj (f ⟨i.val, by have := i.isLt; omega⟩)
      (f ⟨i.val+1, by have := i.isLt; omega⟩)),
    (walkFromSequence G k f hf).length = k := by
  intro k
  induction k with
  | zero => intro f hf; rfl
  | succ k ih =>
    intro f hf
    simp only [walkFromSequence, Walk.length_cons, ih]

/-- Every vertex of the constructed walk is the corresponding sequence
entry. -/
theorem walkFromSequence_getVert : ∀ (k : ℕ) (f : Fin (k+1) → V)
    (hf : ∀ i : Fin k, G.Adj (f ⟨i.val, by have := i.isLt; omega⟩)
      (f ⟨i.val+1, by have := i.isLt; omega⟩)) (t : ℕ) (ht : t ≤ k),
    (walkFromSequence G k f hf).getVert t = f ⟨t, by omega⟩ := by
  intro k
  induction k with
  | zero =>
    intro f hf t ht
    have : t = 0 := by omega
    subst t
    rfl
  | succ k ih =>
    intro f hf t ht
    cases t with
    | zero => rfl
    | succ t =>
      change (walkFromSequence G k
        (fun u => f ⟨u.val+1, by have := u.isLt; omega⟩)
        (fun i => hf ⟨i.val+1, by have := i.isLt; omega⟩)).getVert t = _
      exact ih _ _ t (by omega)

/-- Read a fixed-length Mathlib walk as a path-homomorphism walk. -/
def kWalkFromMathlib (k : ℕ) (x y : V) (p : {p : G.Walk x y // p.length = k}) : KWalk G k := by
  refine ⟨fun u => p.val.getVert u.val, ?_⟩
  intro u v huv
  rcases pathGraph_adj.mp huv with h | h
  · have hu : u.val < p.val.length := by rw [p.property]; have := v.isLt; omega
    have ha := p.val.adj_getVert_succ hu
    simpa only [h] using ha
  · have hv : v.val < p.val.length := by rw [p.property]; have := u.isLt; omega
    have ha := p.val.adj_getVert_succ hv
    exact (by simpa only [h] using ha : G.Adj (p.val.getVert v.val) (p.val.getVert u.val)).symm

/-- Reading a walk lands in its prescribed ordered-endpoint fiber. -/
def fiberFromMathlib (k : ℕ) (x y : V) (p : {p : G.Walk x y // p.length = k}) :
    Fiber (endpoints G k) (x,y) := by
  refine ⟨kWalkFromMathlib G k x y p, ?_⟩
  apply Prod.ext
  · exact p.val.getVert_zero
  · change p.val.getVert k = y
    exact p.val.getVert_of_length_le (le_of_eq p.property)

/-- A Mathlib walk is determined by all of its listed vertices. -/
theorem fiberFromMathlib_injective (k : ℕ) (x y : V) :
    Function.Injective (fiberFromMathlib G k x y) := by
  intro p q hpq
  have hv (i : Fin (k+1)) : p.val.getVert i.val = q.val.getVert i.val := by
    have h := congrArg (fun w : Fiber (endpoints G k) (x,y) => w.val.val i) hpq
    exact h
  apply Subtype.ext
  apply Walk.ext_getVert
  intro t
  by_cases ht : t ≤ k
  · exact hv ⟨t, by omega⟩
  · have hp : p.val.length ≤ t := by rw [p.property]; omega
    have hq : q.val.length ≤ t := by rw [q.property]; omega
    rw [p.val.getVert_of_length_le hp, q.val.getVert_of_length_le hq]

/-- Every path-homomorphism walk is obtained by reading a Mathlib walk. -/
theorem fiberFromMathlib_surjective (k : ℕ) (x y : V) :
    Function.Surjective (fiberFromMathlib G k x y) := by
  intro w
  let f : Fin (k+1) → V := w.val.val
  have hf : ∀ i : Fin k, G.Adj (f ⟨i.val, by have := i.isLt; omega⟩)
      (f ⟨i.val+1, by have := i.isLt; omega⟩) := by
    intro i
    apply w.val.property
    rw [pathGraph_adj]
    left
    rfl
  have hx : f ⟨0, by omega⟩ = x := congrArg Prod.fst w.property
  have hy : f ⟨k, by omega⟩ = y := congrArg Prod.snd w.property
  let p : G.Walk x y := (walkFromSequence G k f hf).copy hx hy
  have hp : p.length = k := by
    change ((walkFromSequence G k f hf).copy hx hy).length = k
    rw [Walk.length_copy, walkFromSequence_length]
  refine ⟨⟨p,hp⟩, ?_⟩
  apply Subtype.ext
  apply Subtype.ext
  funext i
  change p.getVert i.val = f i
  rw [show p.getVert i.val = (walkFromSequence G k f hf).getVert i.val from
    Walk.getVert_copy (walkFromSequence G k f hf) i.val hx hy]
  exact walkFromSequence_getVert G k f hf i.val (by have := i.isLt; omega)

/-- Endpoint fibers of path-homomorphism walks are equivalent to Mathlib
walks of the same fixed length. -/
noncomputable def mathlibWalkEquivFiber (k : ℕ) (x y : V) :
    {p : G.Walk x y // p.length = k} ≃ Fiber (endpoints G k) (x,y) :=
  Equiv.ofBijective (fiberFromMathlib G k x y)
    ⟨fiberFromMathlib_injective G k x y, fiberFromMathlib_surjective G k x y⟩

/-- The number of homomorphic walks with specified endpoints is the
corresponding entry of the `k`th adjacency-matrix power. -/
theorem card_fromToWalks_eq_adjMatrix_pow (k : ℕ) (x y : V) :
    (fromToWalks G k x y).card = (G.adjMatrix ℕ ^ k) x y := by
  classical
  rw [card_fromToWalks, adjMatrix_pow_apply_eq_card_walk]
  have hc := Fintype.card_congr (mathlibWalkEquivFiber G k x y)
  exact hc.symm

/-- The paired-walk count is the sum of squared adjacency-matrix entries. -/
theorem totalPairedWalks_eq_sum_adjMatrix_sq (k : ℕ) :
    totalPairedWalks G k = ∑ x : V, ∑ y : V, ((G.adjMatrix ℕ ^ k) x y)^2 := by
  rw [← sum_fromToWalks_sq G k]
  simp only [card_fromToWalks_eq_adjMatrix_pow]

end E571ConflictWalkAverage
