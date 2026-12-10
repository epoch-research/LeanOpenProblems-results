import FormalConjecturesUtil

/-! Combinatorial interfaces for colorings of finite digit progressions. -/

namespace E138
open Finset

/-- A fiber of a word of labels. -/
noncomputable def fiber {Y : Type*} {k : ℕ} (w : Fin k → Y) (y : Y) : Finset (Fin k) :=
  open Classical in univ.filter fun i ↦ w i = y

@[simp] theorem mem_fiber {Y : Type*} {k : ℕ} (w : Fin k → Y) (y : Y) (i : Fin k) :
    i ∈ fiber w y ↔ w i = y := by classical simp [fiber]

/-- Actual integer APs in `[0,N)`. -/
abbrev Edge (N k : ℕ) := {e : Fin N × Fin N // 0 < e.2.val ∧ e.1.val + (k-1)*e.2.val < N}

def value {N k : ℕ} (e : Edge N k) (i : Fin k) : ℕ := e.1.1.val + i.val*e.1.2.val

/-- Values on one fiber can be enumerated by a single quadratic, with the common
leading coefficient `A`. The enumeration need not preserve the order of the fiber. -/
def QuadraticFiber {Y : Type*} {k : ℕ} (w : Fin k → Y) (z : Fin k → ℕ) (A : ℕ) (y : Y) : Prop :=
  ∃ (e : Fin (fiber w y).card ≃ ↥(fiber w y)) (b c : ℤ),
    ∀ j, (z (e j).1 : ℤ) = (A : ℤ) * (j.val : ℤ)^2 + b * (j.val : ℤ) + c

/-- Upper bound for the number of compressed signatures `(w,A)`. -/
def sigBound (B m k : ℕ) : ℕ := (B+1)^8 * (k+1)^(200*(m+1))

/-- A convenient common upper bound on quadratic values and (nonzero) curvature. -/
def quadBound (B m k : ℕ) : ℕ := (m+1)*(k+1)^4*(B+1)^4

end E138
