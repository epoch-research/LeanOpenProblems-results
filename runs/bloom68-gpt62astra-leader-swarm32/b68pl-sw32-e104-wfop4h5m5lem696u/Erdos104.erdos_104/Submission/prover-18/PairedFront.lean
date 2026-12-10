import Mathlib

/-! # Ordinary finite interface for the paired-height terminal -/
namespace Erdos104.PairedFront
universe u

/-- Elementary standard logarithmic height identities, specialized to an integral degree height. -/
structure Rules {K : Type*} [Field K] (h : K → ℕ) : Prop where
  zero_eq : h 0=0
  one_eq : h 1=0
  add_le (x y : K) : h (x+y) ≤ h x + h y
  mul_le (x y : K) : h (x*y) ≤ h x + h y
  inv_eq (x : K) : h x⁻¹=h x
  neg_eq (x : K) : h (-x)=h x
  sq_eq (x : K) : h (x^2)=2*h x

def quad {K : Type*} [Field K] (c : Fin 4 → K) (z w : K) := c 0*z*w+c 1*z+c 2*w+c 3

/-- The oriented true edges whose *two* actual sites lie on one common field carrier. -/
noncomputable def hits {K I : Type*} [Field K] (E : Finset (I×I)) (z w : I → K) (c : Fin 4 → K) := by
  classical
  exact E.filter (fun e ↦ quad c (z e.1) (w e.1)=0 ∧ quad c (z e.2) (w e.2)=0)

/-- Finite conclusion with one fixed desired accuracy `m`. Labels, thresholds, and rosters
are all ordinary. `E` is a simple shadow of actual pairs on the original proper site roster. -/
def Law (d b m : ℕ) : Prop :=
  ∀ {I K : Type u} [Fintype I] [Field K] [CharZero K] (E : Finset (I×I))
    (z w γ : I → K) (h : K → ℕ) (H : ℕ), Rules h → Function.Injective z → Function.Injective w →
    m ≤ Fintype.card I → Fintype.card I ^ 2 ≤ d*E.card →
    (∀ e ∈ E, let a := e.1; let j := e.2; let D := (z a-z j)*(w a-w j)
       γ a≠0 ∧ γ j≠0 ∧ H < b*h D ∧ ∃ u t : K, u≠0 ∧ t≠0 ∧ u=γ a/γ j*t ∧ D=2-u-u⁻¹ ∧ m*h t≤H) →
    ∃ c : Fin 4→K, c≠0 ∧ Fintype.card I ^ 2 ≤ m*(hits E z w c).card

end Erdos104.PairedFront
