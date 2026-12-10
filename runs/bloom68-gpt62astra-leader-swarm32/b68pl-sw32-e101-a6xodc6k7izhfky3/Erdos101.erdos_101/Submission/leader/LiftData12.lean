import Mathlib

/-! Portable interface of the original exhausting finite chart family.
All coordinates are on one permanent catalog; only finite slot/mark index
types change. The supplied count is in the unpruned original family. -/
namespace Erdos101
open Filter
open scoped Classical

structure LiftData12 {F L : Type*} [Field F] (p:L→Fin 3→F) (κ ρ:ℕ→Type*)
    [∀n,Fintype (κ n)] [∀n,Fintype (ρ n)] where
  level : ℕ→ℕ
  M : ℕ
  growth : ∀n,n+2≤level n
  order : ∀n,Fintype.card (κ n)≤M*level n
  name : ∀n,κ n→L
  occurs : ∀l,∀ᶠ n in atTop, l∈Set.range (name n)
  slot : ∀n,ρ n→Fin 4→κ n
  distinct : ∀n e,Function.Injective (slot n e)
  linear : ∀n ⦃e f l k⦄, l≠k → l∈Set.range (slot n e) → k∈Set.range (slot n e) →
    l∈Set.range (slot n f) → k∈Set.range (slot n f) → e=f
  degree : ∀n x,3*level n≤((Finset.univ:Finset (ρ n)).filter (fun e=>x∈Set.range (slot n e))).card
  affine : ∀l,p l 2=1
  zeroFree : ∀n x,p (name n x)≠0
  apart : ∀n x y,x≠y→∀c:F,p (name n x)≠c • p (name n y)
  models : ∀n (e:ρ n) (r:Equiv.Perm (Fin 4)),∃a b:F,
    p (name n (slot n e (r 0)))=a • p (name n (slot n e (r 1))) + b • p (name n (slot n e (r 2)))
  secant : ∀n e i j,i≠j→∀x (a b:F), p (name n x) = a • p (name n (slot n e i)) + b • p (name n (slot n e j)) → x∈Set.range (slot n e)
  cap : ∀n (x y:κ n),x≠y→((Finset.univ:Finset (κ n)).filter fun z=>p (name n z)∈Submodule.span F {p (name n x),p (name n y)}).card≤4

end Erdos101
