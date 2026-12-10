import Mathlib

/-!
# Finite indexed walks and paths for the upper transfer

A walk is a map `Fin (k+1) → V` with consecutive vertices adjacent. A path is
an injective walk. These definitions deliberately do not depend on rooted
graph presentations. All finiteness and counting below concern actual finite
vertex sequences, not a postulated path-counting system.
-/

namespace Erdos571.Upper

open Finset Function

variable {V : Type*}

/-- An oriented walk with exactly `k` edges. -/
abbrev FWalk (G : SimpleGraph V) (k : ℕ) :=
  {p : Fin (k + 1) → V // ∀ i : Fin k, G.Adj (p i.castSucc) (p i.succ)}

/-- An oriented injective path with exactly `k` edges. -/
abbrev FPath (G : SimpleGraph V) (k : ℕ) :=
  {p : FWalk G k // Function.Injective p.val}

namespace FWalk

variable {G : SimpleGraph V} {k : ℕ}

/-- The initial vertex. -/
def start (p : FWalk G k) : V := p.val 0

/-- The terminal vertex. -/
def finish (p : FWalk G k) : V := p.val (Fin.last k)

/-- Remove the first vertex of a nonempty walk. -/
def tail (p : FWalk G (k + 1)) : FWalk G k :=
  ⟨fun i => p.val i.succ, fun i => by simpa using p.property i.succ⟩

/-- Prepend one adjacent vertex. -/
def cons (v : V) (p : FWalk G k) (h : G.Adj v p.start) : FWalk G (k + 1) :=
  ⟨Fin.cons v p.val, fun i => by
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa [start] using h
    · simpa using p.property j⟩

@[simp] theorem start_cons (v : V) (p : FWalk G k) (h : G.Adj v p.start) :
    (cons v p h).start = v := rfl

@[simp] theorem tail_cons (v : V) (p : FWalk G k) (h : G.Adj v p.start) :
    (cons v p h).tail = p := by
  apply Subtype.ext
  funext i
  simp [tail, cons]

@[simp] theorem cons_start_tail (p : FWalk G (k + 1)) :
    cons p.start p.tail (by simpa [start, tail] using p.property 0) = p := by
  apply Subtype.ext
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [cons, start, tail]

@[simp] theorem finish_cons (v : V) (p : FWalk G k) (h : G.Adj v p.start) :
    (cons v p h).finish = p.finish := by
  rfl

@[simp] theorem tail_finish (p : FWalk G (k + 1)) : p.tail.finish = p.finish := rfl

/-- A walk with prescribed initial vertex. -/
abbrev From (G : SimpleGraph V) (k : ℕ) (v : V) :=
  {p : FWalk G k // p.start = v}

/-- Splitting off the first step is an actual equivalence of finite types. -/
def fromSuccEquiv (G : SimpleGraph V) (k : ℕ) (v : V) :
    From G (k + 1) v ≃ Σ w : G.neighborSet v, From G k w.val where
  toFun p :=
    ⟨⟨p.val.tail.start, by
        have h := p.val.property (0 : Fin (k + 1))
        simpa [start, tail, ← p.property] using h⟩,
      ⟨p.val.tail, rfl⟩⟩
  invFun p := ⟨cons v p.2.val (by rw [p.2.property]; exact p.1.property), rfl⟩
  left_inv p := by
    apply Subtype.ext
    apply Subtype.ext
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa [cons, start] using p.property.symm
    · simp [cons, tail]
  right_inv p := by
    rcases p with ⟨⟨w, hw⟩, p, hp⟩
    dsimp
    cases hp
    rfl

/-- A zero-edge walk from a given vertex is unique. -/
def fromZeroEquiv (G : SimpleGraph V) (v : V) : From G 0 v ≃ Unit where
  toFun _ := ()
  invFun _ := ⟨⟨fun _ => v, fun i => Fin.elim0 i⟩, rfl⟩
  left_inv p := by
    apply Subtype.ext
    apply Subtype.ext
    funext i
    have hi : i = 0 := Fin.ext (by omega)
    simpa [hi, start] using p.property.symm
  right_inv _ := rfl

section Finite

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

/-- Number of all walks from `v` to a terminal set. -/
noncomputable def countTo (G : SimpleGraph V) [DecidableRel G.Adj]
    (Y : Finset V) (k : ℕ) (v : V) : ℕ :=
  Fintype.card {p : From G k v // p.val.finish ∈ Y}

@[simp] theorem card_from_zero (v : V) : Fintype.card (From G 0 v) = 1 := by
  rw [Fintype.card_congr (fromZeroEquiv G v)]
  simp

@[simp] theorem card_from_succ (k : ℕ) (v : V) :
    Fintype.card (From G (k + 1) v) =
      ∑ w : G.neighborSet v, Fintype.card (From G k w.val) := by
  rw [Fintype.card_congr (fromSuccEquiv G k v), Fintype.card_sigma]

/-- Maximum-degree walk bound, with no positivity assumption on the degree. -/
theorem card_from_le (Δ : ℕ) (hΔ : ∀ v, G.degree v ≤ Δ) (k : ℕ) (v : V) :
    Fintype.card (From G k v) ≤ Δ ^ k := by
  induction k generalizing v with
  | zero => simp
  | succ k ih =>
    rw [card_from_succ]
    calc
      (∑ w : G.neighborSet v, Fintype.card (From G k w.val)) ≤
          ∑ _w : G.neighborSet v, Δ ^ k := sum_le_sum fun w _ => ih w.val
      _ = G.degree v * Δ ^ k := by simp only [sum_const, card_univ, nsmul_eq_mul, SimpleGraph.card_neighborSet_eq_degree, Nat.cast_id]
      _ ≤ Δ * Δ ^ k := Nat.mul_le_mul_right _ (hΔ v)
      _ = Δ ^ (k + 1) := by rw [pow_succ']

theorem countTo_le (Y : Finset V) (Δ : ℕ) (hΔ : ∀ v, G.degree v ≤ Δ)
    (k : ℕ) (v : V) : countTo G Y k v ≤ Δ ^ k := by
  exact (Fintype.card_subtype_le _).trans (card_from_le Δ hΔ k v)

/-- The first-step decomposition also respects the terminal vertex. -/
def toSuccEquiv (Y : Finset V) (k : ℕ) (v : V) :
    {p : From G (k + 1) v // p.val.finish ∈ Y} ≃
      Σ w : G.neighborSet v, {p : From G k w.val // p.val.finish ∈ Y} where
  toFun p := ⟨(fromSuccEquiv G k v p.val).1,
    ⟨(fromSuccEquiv G k v p.val).2, p.property⟩⟩
  invFun p := ⟨(fromSuccEquiv G k v).symm ⟨p.1, p.2.val⟩, by
    simpa [fromSuccEquiv] using p.2.property⟩
  left_inv p := by
    apply Subtype.ext
    exact (fromSuccEquiv G k v).left_inv p.val
  right_inv p := by
    rcases p with ⟨⟨w, hw⟩, ⟨p, hp⟩, hy⟩
    dsimp [fromSuccEquiv]
    cases hp
    rfl

@[simp] theorem countTo_succ (Y : Finset V) (k : ℕ) (v : V) :
    countTo G Y (k + 1) v = ∑ w : G.neighborSet v, countTo G Y k w.val := by
  rw [countTo, Fintype.card_congr (toSuccEquiv Y k v), Fintype.card_sigma]
  rfl

@[simp] theorem countTo_zero (Y : Finset V) (v : V) :
    countTo G Y 0 v = if v ∈ Y then 1 else 0 := by
  classical
  have hf (p : From G 0 v) : p.val.finish = v := p.property
  by_cases h : v ∈ Y
  · simp [countTo, hf, h]
  · simp [countTo, hf, h]

end Finite
end FWalk

namespace FPath

variable {G : SimpleGraph V} {k : ℕ}

/-- The underlying indexed vertex function. -/
def vertex (p : FPath G k) : Fin (k + 1) → V := p.val.val

@[simp] theorem vertex_injective (p : FPath G k) : Function.Injective p.vertex := p.property

/-- Vertices used by a path, including its two endpoints. -/
noncomputable def vertices (p : FPath G k) : Finset V := by
  classical
  exact Finset.univ.image p.vertex

@[simp] theorem card_vertices (p : FPath G k) : p.vertices.card = k + 1 := by
  classical
  rw [vertices, Finset.card_image_of_injective _ p.vertex_injective]
  simp

/-- Paths with a prescribed initial vertex. -/
abbrev From (G : SimpleGraph V) (k : ℕ) (v : V) :=
  {p : FPath G k // p.val.start = v}

section Finite
variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

theorem card_from_le (Δ : ℕ) (hΔ : ∀ v, G.degree v ≤ Δ) (k : ℕ) (v : V) :
    Fintype.card (From G k v) ≤ Δ ^ k := by
  apply le_trans _ (FWalk.card_from_le Δ hΔ k v)
  apply Fintype.card_le_of_injective (fun p : From G k v =>
    (⟨p.val.val, p.property⟩ : FWalk.From G k v))
  intro p q h
  have hw : p.val.val = q.val.val := congrArg (fun r : FWalk.From G k v => r.val) h
  have hp : p.val = q.val := Subtype.ext hw
  exact Subtype.ext hp

end Finite
end FPath

end Erdos571.Upper
