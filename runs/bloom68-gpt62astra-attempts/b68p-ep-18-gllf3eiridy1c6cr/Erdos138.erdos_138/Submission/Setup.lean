import FormalConjecturesUtil

/-! # Finite tables and arithmetic progression charts -/

namespace VDW

open Finset Filter
open scoped Classical

/-- Counts, in natural numbers, the weight having the specified bit. -/
def hits {α : Type} [Fintype α] (w : α → ℕ) (t : α → Bool) (bit : Bool) : ℕ :=
  ∑ x : α, if t x = bit then w x else 0

def total {α : Type} [Fintype α] (w : α → ℕ) : ℕ := ∑ x : α, w x

/-- Abstract table selection task, with explicit resource bounds on the collection of tests. -/
def CanTable (k mass u p budget nlo nhi : ℕ) : Prop :=
  ∀ (α : Type) [Fintype α] (lo hi : Finset (α → ℕ)) (off : α → Bool),
    lo.card ≤ nlo → hi.card ≤ nhi →
    (∀ w ∈ lo, mass ≤ total w ∧ ∀ x, w x ≤ u) →
    (∀ w ∈ hi, total w ≤ k ∧ ∀ x, w x ≤ 2) →
    ∃ t : α → Bool,
      (∀ w ∈ lo, ∀ c : Bool, total w ≤ 4 * p * hits w (fun x => Bool.xor (off x) (t x)) c) ∧
      (∀ w ∈ hi, hits w t true ≤ budget)

/-- Probability bound sufficient for `CanTable`. The high term is only needed when `nhi ≠ 0`. -/
def ProbSmall (k mass u p budget nlo nhi : ℕ) : Prop :=
  2 * (nlo : ℝ) * Real.exp (-(mass : ℝ) / (4 * p * u)) +
    (nhi : ℝ) * (2:ℝ)^k * Real.exp (-(budget : ℝ) * Real.log (p : ℝ) / 2) < 1

/-- Shapes used in the proof along the cofinal, bounded-ratio lengths `n^60`. -/
abbrev K (n : ℕ) := n^60
abbrev D (n : ℕ) := n^20
abbrev T (n : ℕ) := n^36
abbrev L (n : ℕ) := n^45
abbrev B (n : ℕ) := 2^(n^41)
abbrev Wd (n : ℕ) := 2^(n^21)
abbrev Tests₁ (n : ℕ) := 2^(n^22)
abbrev Tests₂ (n : ℕ) := 2^(n^33)
abbrev Tests₃ (n : ℕ) := 2^(n^42)
abbrev N (C n : ℕ) := C ^ K n
abbrev Base (C n : ℕ) := C ^ (n^40)
abbrev Q (n : ℕ) := 2 * K n + 1
abbrev ZTy (n : ℕ) := Fin (D n + 1) → Fin (Q n)

/-- Integer APs wholly inside `[0,N-1]`, represented by start and positive difference. -/
abbrev Row (C n : ℕ) := {v : Fin (N C n) × Fin (N C n) //
  0 < v.2.val ∧ v.1.val + (K n - 1) * v.2.val < N C n}

def point (C n : ℕ) (r : Row C n) (j : Fin (K n)) : Fin (N C n) :=
  ⟨r.val.1.val + j.val * r.val.2.val, by
    have := Nat.mul_le_mul_right r.val.2.val (show j.val ≤ K n - 1 by omega)
    exact lt_of_le_of_lt (Nat.add_le_add_left this _) r.property.2⟩

/-- The chart's coordinate `i` is the quotient by `base^i`, reduced modulo `Q`. -/
def key (C n : ℕ) (x : Fin (N C n)) : ZTy n := fun i ↦
  ⟨x.val / (Base C n)^i.val % Q n, Nat.mod_lt _ (by unfold Q; omega)⟩

noncomputable def wordSet {V Z : Type} [Fintype V] {k : ℕ}
    (keyw : V → Fin k → Z) : Finset (Fin k → Z) := univ.image keyw

noncomputable def fiber {k : ℕ} {Z : Type} (w : Fin k → Z) (z : Z) : Finset (Fin k) :=
  univ.filter fun j ↦ w j = z

/-- A word in one fiber, with `none` off the fiber. -/
noncomputable def localWord {k : ℕ} {Z β : Type} (w : Fin k → Z) (v : Fin k → β) (z : Z) :
    Fin k → Option β := fun j ↦ if w j = z then some (v j) else none

noncomputable def localSet {V Z β : Type} [Fintype V] [Fintype Z] {k : ℕ}
    (kw : V → Fin k → Z) (valw : V → Fin k → β) : Finset (Fin k → Option β) :=
  univ.image fun x : V × Z ↦ localWord (kw x.1) (valw x.1) x.2

/-- Shared quadratic shape; denominators, leading coefficients, and local coefficients all
have explicit bounds. Bounds on `b,c` include the cost of translating the time origin. -/
def Shape {k : ℕ} {V Z : Type} (bound : ℕ) (kw : V → Fin k → Z) (rv : V → Fin k → ℕ) : Prop :=
  ∀ v, ∃ g A : ℕ, 0 < g ∧ g ≤ k ∧ 0 < A ∧ A ≤ bound ∧
    ∀ z : Z, ∃ b c : ℤ, b.natAbs ≤ bound ∧ c.natAbs ≤ bound ∧
      ∀ j : Fin k, kw v j = z → (g : ℤ)^2 * (rv v j : ℤ) =
        (A : ℤ) * (j.val : ℤ)^2 + b * (j.val : ℤ) + c

/-- Data used by the three-table argument. Each row is an actual AP, but the numbers
of distinct coarse words and one-fiber words can be vastly smaller than the number of rows. -/
structure Pal {V X Z E F : Type} [Fintype V] [Fintype Z] (n : ℕ)
    (pt : V → Fin (K n) → X) (f : X → F) (fe : F → E) (ez : E → Z)
    (good : V → Z → Prop) : Prop where
  wcount : (wordSet (fun v j ↦ ez (fe (f (pt v j))))).card ≤ Tests₁ n
  ecount : (localSet (fun v j ↦ ez (fe (f (pt v j)))) (fun v j ↦ fe (f (pt v j)))).card ≤ Tests₂ n
  fcount : (localSet (fun v j ↦ ez (fe (f (pt v j)))) (fun v j ↦ f (pt v j))).card ≤ Tests₃ n
  bad : ∀ v, let w := fun j ↦ ez (fe (f (pt v j)))
             64 * (univ.filter fun j ↦ ¬good v (w j) ∧ (fiber w (w j)).card < L n).card ≤ K n
  emult : ∀ v e, good v (ez e) → (univ.filter fun j ↦ fe (f (pt v j)) = e).card ≤ 2
  fmult : ∀ v y, (univ.filter fun j ↦ f (pt v j) = y).card ≤ 2

/-- Numerical conditions for all three successive choices. -/
def CanSplit (C n s t : ℕ) : Prop :=
  2 ≤ s ∧ 2 ≤ t ∧ 2 ≤ n ∧
  CanTable (K n) (K n / 2) (T n) 2 0 (Tests₁ n) 0 ∧
  CanTable (K n) (T n) 2 s (K n / 64) (Tests₂ n) ((N C n)^2) ∧
  CanTable (K n) (L n) 2 t (K n / (64*s)) (Tests₃ n) ((N C n)^2)

end VDW
