import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-! # Finite hyperbola and the unnormalized, positive-sign Fourier convention -/

namespace Erdos970.Research.Sheet57

open Finset

/-- The full product level set, with no parametrization or multiplicities. -/
def hyper (q : ℕ) [NeZero q] (c : ZMod q) : Finset (ZMod q × ZMod q) :=
  univ.filter fun x => x.1 * x.2 = c

@[simp] theorem mem_hyper {q : ℕ} [NeZero q] {c : ZMod q} {x : ZMod q × ZMod q} :
    x ∈ hyper q c ↔ x.1 * x.2 = c := by simp [hyper]

/-- Multiplicity of the **ordered** difference `d`, counting pairs `(x,y)` with `x - y = d`. -/
def diffCount {K : Type*} [Sub K] [DecidableEq K] (H : Finset (K × K)) (d : K × K) : ℕ :=
  ((H ×ˢ H).filter fun p => p.1 - p.2 = d).card

/-- Plane wave `exp(2πi (u a + v b) / q)` for `w = (u,v)`, `x = (a,b)`. -/
noncomputable def klooPhase {q : ℕ} [NeZero q] (w x : ZMod q × ZMod q) : ℂ :=
  ZMod.stdAddChar (w.1 * x.1 + w.2 * x.2)

/-- Unnormalized positive-sign Fourier coefficient of a set in the plane (counting measure). -/
noncomputable def fourierSum {q : ℕ} [NeZero q] (H : Finset (ZMod q × ZMod q))
    (w : ZMod q × ZMod q) : ℂ := ∑ x ∈ H, klooPhase w x

end Erdos970.Research.Sheet57
