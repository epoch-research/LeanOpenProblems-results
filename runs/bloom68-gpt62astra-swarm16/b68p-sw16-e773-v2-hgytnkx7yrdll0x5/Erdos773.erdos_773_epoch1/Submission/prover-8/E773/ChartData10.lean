import Mathlib

/-! Finite arithmetic interface for the signed integral square chart. Full chart
records keep the two primitive slopes and the two integer parameters. -/
namespace Erdos773.SignedChart

/-- One integral chart record before evaluating its four roots. -/
structure Record where
  m : ℕ
  n : ℕ
  u : ℤ
  v : ℤ
  deriving DecidableEq

/-- Unsorted signed slots of an integral chart. -/
def out (p : Record) : Fin 4 → ℤ :=
  ![(p.m : ℤ)*p.u + (p.n : ℤ)*p.v, (p.m : ℤ)*p.u - (p.n : ℤ)*p.v,
    (p.n : ℤ)*p.u + (p.m : ℤ)*p.v, (p.n : ℤ)*p.u - (p.m : ℤ)*p.v]

/-- Primitivity, needed only to count the parameter multiplicity of fixed outputs. -/
def Primitive (p : Record) : Prop := 0 < p.m ∧ 0 < p.n ∧ p.m.Coprime p.n

/-- A clipped starred record has all four absolute outputs distinct and in `[1,N]`. -/
def Star (N : ℕ) (p : Record) : Prop :=
  (∀ i, (out p i).natAbs ∈ Finset.Icc 1 N) ∧ Function.Injective (fun i => (out p i).natAbs)

/-- The actual four absolute roots of the record, as an unordered support. -/
def support (p : Record) : Finset ℕ := Finset.univ.image fun i => (out p i).natAbs

end Erdos773.SignedChart
