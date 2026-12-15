import Submission.Cu.Diff

/-!
Coordinate conventions for the unit-circle grid argument. After extending scalars,
we use two independent isotropic coordinates (in place of a complex number and its
conjugate). The equation for unit distance becomes `(p.1-a.1)*(p.2-a.2)=1`.
-/
noncomputable section
namespace Erdos104.Cu

variable {K : Type} [Field K] [CharZero K]

abbrev Adj (k : Subfield K) (S : Set K) : Subfield K := Subfield.closure (k ∪ S : Set K)

abbrev Alg (k : Subfield K) (x : K) : Prop := IsAlgebraic k x

abbrev Aut (k : Subfield K) := K ≃ₐ[k] K

abbrev Pt (K : Type) := K × K

def onC (a p : Pt K) : Prop := (p.1 - a.1) * (p.2 - a.2) = 1

def sheet (k : Subfield K) (p a : Pt K) : Set (Pt K) :=
  {b | ∃ σ : Aut k, σ p.1 = p.1 ∧ σ p.2 = p.2 ∧ σ a.1 = b.1 ∧ σ a.2 = b.2}

def plane (k : Subfield K) (p : Pt K) : Prop :=
  ¬ Alg k p.1 ∧ ¬ Alg (Adj k {p.1}) p.2

structure Arc (k : Subfield K) (a : Pt K) : Prop where
  fst : ¬ Alg k a.1
  snd : ¬ Alg k a.2
  dep : Alg (Adj k {a.1}) a.2
  symm : ∃ e : K ≃+* K, (∀ x, e x ∈ k ↔ x ∈ k) ∧ e a.1 = a.2 ∧ e a.2 = a.1

def vel (p a v : Pt K) : K := (p.2 - a.2)*v.1 + (p.1 - a.1)*v.2

def wt (p a v : Pt K) : Pt K := ((p.2 - a.2) / vel p a v, (p.1 - a.1) / vel p a v)

structure Label (k : Subfield K) (p : Pt K) where
  a : Pt K
  v : Pt K
  curve : Arc k a
  inc : onC a p
  vf : Alg (Adj k {a.1}) v.1
  vs : Alg (Adj k {a.1}) v.2
  nv : vel p a v ≠ 0

end Erdos104.Cu
