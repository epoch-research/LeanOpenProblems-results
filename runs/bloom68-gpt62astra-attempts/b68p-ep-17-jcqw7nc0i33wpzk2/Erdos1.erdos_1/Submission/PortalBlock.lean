import Submission.PortalPacking

/-! Matrix realization of the port operation. Coordinates have the form
`(block, old coordinate)`; the feedback reads the sum of a raw input block. -/

namespace E1.Portal

open Matrix Equiv
open scoped BigOperators Kronecker

variable {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]

section Ring
variable {R : Type*} [CommRing R]

/-- The new matrix, including both the unchanged blocks and their feedback. -/
def parent (C : Matrix ι ι R) (p : ι) (ρ : Perm κ) : Matrix (κ × ι) (κ × ι) R :=
  of fun i j => (if i.1 = j.1 then C i.2 j.2 else 0) +
    (if i.1 = ρ j.1 then (if i.2 = p then 1 else 0) else 0)

theorem parent_col (C : Matrix ι ι R) (p : ι) (ρ : Perm κ) (h : R)
    (hc : ∀ j, ∑ i, C i j = h) (j : κ × ι) : ∑ i, parent C p ρ i j = h + 1 := by
  obtain ⟨j,y⟩ := j
  rw [Fintype.sum_prod_type]
  simp [parent, Finset.sum_add_distrib, Finset.sum_ite_irrel, hc]

theorem parent_mulVec (C : Matrix ι ι R) (p : ι) (ρ : Perm κ) (z : κ × ι → R)
    (i : κ) (x : ι) :
    (parent C p ρ *ᵥ z) (i,x) = (C *ᵥ fun y => z (i,y)) x +
      if x = p then ∑ y, z (ρ.symm i, y) else 0 := by
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, parent, of_apply, add_mul,
    Finset.sum_add_distrib, ite_mul, zero_mul, ← ρ.symm_apply_eq]
  by_cases hx : x = p <;> simp [hx, Finset.sum_ite_irrel]

end Ring

/-- Strengthen cube avoidance with the one-sided estimate at the distinguished port. -/
abbrev Certified (C : Matrix ι ι ℤ) (p : ι) : Prop :=
  OnePort.Certified (fun z : ι → ℤ => ∑ i, z i) C.mulVec p

theorem parent_certified (C : Matrix ι ι ℤ) (p : ι) (ρ : Perm κ) (o : κ)
    (a : ℕ) (per : ∀ i, ((ρ.symm : κ → κ)^[a+a+1]) i = i) (hc : Certified C p) :
    Certified (parent C p ρ) (o,p) := by
  let s := fun z : ι → ℤ => ∑ i, z i
  have cert := OnePort.step s C.mulVec p ρ.symm o a per hc
  have apply_eq (z : κ × ι → ℤ) (j : κ × ι) :
      (parent C p ρ *ᵥ z) j = OnePort.feed s C.mulVec p ρ.symm (fun i x => z (i,x)) j :=
    parent_mulVec C p ρ z j.1 j.2
  constructor
  · intro z hy
    have h := cert.cube (fun i x => z (i,x)) (fun j => (apply_eq z j) ▸ hy j)
    funext j
    exact congrFun (congrFun h j.1) j.2
  · intro z e he hs hy
    rw [Fintype.sum_prod_type] at hs ⊢
    rw [apply_eq]
    exact cert.port _ e he hs (fun j hj => (apply_eq z j) ▸ hy j hj)

end E1.Portal
