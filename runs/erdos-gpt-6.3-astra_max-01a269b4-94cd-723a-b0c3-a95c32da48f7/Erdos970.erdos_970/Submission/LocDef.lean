import Submission.IncDef

/-! # Local improvement: conditions on the three prime blocks -/

set_option autoImplicit false
noncomputable section
namespace E970.Loc
open Real Finset Filter E970.Inc E970.Zip

structure Window (x R S P : ℝ) : Prop where
  hS : 1 < S
  hR : 2*S < R
  hP : 1 < P
  hPS : 2*P < S
  hSlog : log x / 10 ≤ log S
  hlo : 0.46 * log (x/(R*S)) ≤ log P
  hhi : log P ≤ 0.48 * log (x/(R*S))

/-- An exceptional triple. -/
def exc (A x : ℝ) (a : ℤ) (r s p : ℕ) : Prop :=
  let y := x / ((r*s*p:ℕ) : ℝ)
  y/(log y / 2 + A*log (log x)) < col x a (r*s*p) p

instance (A x : ℝ) (a : ℤ) (r s p : ℕ) : Decidable (exc A x a r s p) := by
  unfold exc; infer_instance

/-- Pairs with a substantial number of exceptions in the third variable. -/
def pairs (A x R S P : ℝ) (a : ℤ) : Finset ℕ :=
  (((block R) ×ˢ (block S)).filter fun t ↦
      ((block P).card:ℝ) / 1000 ≤ (((block P).filter (exc A x a t.1 t.2)).card:ℝ)).image
    (fun t ↦ t.1 * t.2)

/-- A common scale for the number and size of the rational centres. -/
def J (x : ℝ) := exp (Real.sqrt (log x))

def Regime (B C x R S P : ℝ) : Prop := Window x R S P ∧
    B*log (log x) ≤ log (x/(R*S)) ∧ log (x/(R*S)) ≤ C*B*log (log x)

/-- Consequence of compression and alignment. -/
def Paired : Prop := ∀ A C : ℝ, 1 ≤ A → 1 ≤ C → ∀ᶠ B : ℝ in atTop,
  ∀ᶠ x : ℝ in atTop, ∀ R S P : ℝ, Regime B C x R S P → ∀ a : ℤ,
    ∃ G : Finset Centre, (G.card:ℝ) ≤ (J x)^12 ∧ (∀ c ∈ G, sizeOK x (J x) c) ∧
      (((pairs A x R S P a).filter fun d ↦ ¬ covered a G d).card:ℝ) ≤ x/(J x)^3

/-- The same centre for most first primes in a single exceptional slice. -/
def Slice (A x R S P : ℝ) (a : ℤ) : Prop :=
  ∃ s ∈ block S, ∃ p ∈ block P, ∃ c : Centre, sizeOK x (J x) c ∧ aligns a c s ∧
    0.95 * ((block R).card:ℝ) <
      (((block R).filter fun r ↦ aligns a c r ∧ exc A x a r s p).card:ℝ)

def SliceStep : Prop := ∀ A C : ℝ, 1 ≤ A → 1 ≤ C → ∀ᶠ B : ℝ in atTop,
    ∀ᶠ x : ℝ in atTop, ∀ R S P : ℝ, Regime B C x R S P → ∀ a : ℤ,
      (∑ r ∈ block R, ∑ s ∈ block S, ∑ p ∈ block P,
        let y := x / ((r*s*p:ℕ) : ℝ)
        if col x a (r*s*p) p ≤ y/(log y / 2 + A*log (log x)) then (1:ℝ) else 0) <
        ((block R).card:ℝ) * (block S).card * (block P).card / 100 → Slice A x R S P a

end E970.Loc

namespace E970.RatCol
open Real Finset Filter

/-- A prime with a prescribed rational residue and an unusually large sifted column. -/
def exceptional (R y : ℝ) (z : ℕ) (a U : ℤ) (V r : ℕ) : Prop :=
  (r:ℤ) ∣ (V:ℤ)*a - U ∧ 1.95 * (R*y/r)/log y < col (R*y) a r z

instance (R y : ℝ) (z : ℕ) (a U : ℤ) (V r : ℕ) : Decidable (exceptional R y z a U V r) := by
  unfold exceptional; infer_instance

/-- Conditions in the average over the first prime after the other two are fixed. -/
structure Params (C : ℕ) (R y : ℝ) (z : ℕ) (U : ℤ) (V : ℕ) : Prop where
  hy : 1 < y
  hlo : (log R)^50 ≤ y
  hhi : y ≤ (log R)^C
  hz : 2 ≤ z
  hzlo : 0.82 * log y ≤ log z
  hzhi : log z ≤ 0.96 * log y
  hv : 0 < V
  hV : (V:ℝ) ≤ R^(0.01:ℝ)
  hU : |(U:ℝ)| ≤ R^(1.03:ℝ)
  hc : V.Coprime U.natAbs

def RatBound : Prop := ∀ C : ℕ, ∀ᶠ R : ℝ in atTop, ∀ y : ℝ, ∀ z : ℕ,
    ∀ a U : ℤ, ∀ V : ℕ, Params C R y z U V →
    (((block R).filter (exceptional R y z a U V)).card:ℝ) ≤ 0.95 * (block R).card

end E970.RatCol
