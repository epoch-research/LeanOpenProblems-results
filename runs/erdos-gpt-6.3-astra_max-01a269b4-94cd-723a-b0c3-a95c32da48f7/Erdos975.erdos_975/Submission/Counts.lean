import Mathlib

/-!
# Congruence and ideal counts

`rho f q` counts roots modulo q. In all arithmetic functions we use the value 0 at 0.
-/

noncomputable section

open Polynomial NumberField

namespace Erdos975

/-- Number of roots of `f` modulo `q` for positive `q`. -/
def rho (f : ℤ[X]) (q : ℕ) : ℕ :=
  if q = 0 then 0 else
    Nat.card {x : ZMod q // (f.map (Int.castRingHom (ZMod q))).eval x = 0}

@[simp] lemma rho_zero (f : ℤ[X]) : rho f 0 = 0 := by simp [rho]

/-- Root counts regarded as a real-valued arithmetic function. -/
def rhoFun (f : ℤ[X]) : ArithmeticFunction ℝ := ⟨fun q => rho f q, by simp⟩

@[simp] lemma rhoFun_apply (f : ℤ[X]) (q : ℕ) : rhoFun f q = (rho f q : ℝ) := rfl

variable (K : Type) [Field K] [NumberField K]

/-- Coefficients of the Dedekind zeta function. -/
def idealCount : ArithmeticFunction ℝ :=
  ⟨fun n => if n = 0 then 0 else Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n},
    by simp⟩

lemma idealCount_apply {n : ℕ} (hn : n ≠ 0) :
    idealCount K n = (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} : ℝ) :=
  if_neg hn

end Erdos975
