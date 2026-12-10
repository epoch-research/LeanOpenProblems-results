import FormalConjecturesUtil
/-! # Finite input for the two-snapshot plane-quartic obstruction -/

namespace Erdos104.QuarticRows
open Polynomial Finset

/-- The two snapshots of one role, used together as its unary label. -/
def recPair {I : Type*} (pt : Bool → Fin 3 → I → ℂ × ℂ) (r : Fin 3) (e : I) :=
  (pt false r e, pt true r e)

open Classical in
/-- Real plane sections have been classified before this interface. `I` retains actual
marked-circle identifiers (no need to give centers any longer). The first coordinates
of the mutable roles are the old squared site coordinates. -/
structure Row (I : Type*) [Fintype I] (n κ : ℕ) where
  p : ℂ[X][X]
  irred : Irreducible p
  dY : 2 ≤ p.natDegree
  bounded : p.natDegree ≤ 4 ∧ ∀ j ≤ 4, (p.coeff j).natDegree ≤ 4-j
  top : ∃ j ≤ 4, (p.coeff j).coeff (4-j) ≠ 0
  pt : Bool → Fin 3 → I → ℂ × ℂ
  onCurve : ∀ t r e, p.eval₂ (aeval (pt t r e).1).toRingHom (pt t r e).2 = 0
  joined : ∀ t e, let a := pt t 0 e; let b := pt t 1 e; let c := pt t 2 e
    (a.2-b.2)*(c.1-b.1) = (c.2-b.2)*(a.1-b.1)
  fixed : ∀ e, pt false 0 e = pt true 0 e
  moves : ∀ e, (pt false 1 e).1 ≠ (pt true 1 e).1
  proper : ∀ t e, Function.Injective (fun r ↦ (pt t r e).1)
  size : ∀ r : Fin 3, r≠0 → (univ.image (recPair pt r)).card ≤ n
  cap : ∀ x y : ℂ, (univ.filter fun e ↦ (pt false 1 e).1=x ∧ (pt false 2 e).1=y).card ≤ κ

end Erdos104.QuarticRows
