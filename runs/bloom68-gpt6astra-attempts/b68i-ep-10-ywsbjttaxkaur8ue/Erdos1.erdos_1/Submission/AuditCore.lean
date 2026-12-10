import Mathlib

/-!
Third audit, stand-alone checked lemmas. No import of Submission.Spec.
This is NOT a completed formalization of the claimed Erdős disproof.
The main algebraic observation is that the telescope uses no division or cancellation.
-/

namespace Audit4c

section Semiring
variable {R : Type*} [CommSemiring R]

/-- The start-state recurrence certifies nonnegativity before specialization.
Use `R = Polynomial ℕ` or a natural group algebra. -/
theorem natural_partition_step (FL FR IL IR JL JR b l r : R)
    (hL : FL = JL + l * IL) (hR : FR = JR + r * IR)
    (hm : b * b = l * r) :
    (1 + b) * FL * FR =
      (JL * FR + l * IL * JR) + b * (FL * FR + b * IL * IR) := by
  symm
  calc
    (JL * FR + l * IL * JR) + b * (FL * FR + b * IL * IR) =
        b * (FL * FR) + (JL * FR + l * IL * JR + (b * b) * IL * IR) := by ring
    _ = b * (FL * FR) + (JL * FR + l * IL * JR + (l * r) * IL * IR) := by rw [hm]
    _ = b * (FL * FR) + (JL + l * IL) * (JR + r * IR) := by rw [hR]; ring
    _ = b * (FL * FR) + FL * FR := by rw [← hL, ← hR]
    _ = (1 + b) * FL * FR := by ring

end Semiring

section Ring
variable {R : Type*} [CommRing R]

/-- Multiplication of the child cross-identities telescopes directly.
No nonzero hypotheses, no inverses, no integral-domain assumptions. -/
theorem denominator_free_telescope (FL FR IL IR u v w : R)
    (hL : IL * (1 - u) = FL * (1 - v))
    (hR : IR * (1 - w) = FR * (1 - u)) :
    (IL * IR) * (1 - w) = (FL * FR) * (1 - v) := by
  calc
    (IL * IR) * (1 - w) = IL * (IR * (1 - w)) := by ring
    _ = IL * (FR * (1 - u)) := by rw [hR]
    _ = FR * (IL * (1 - u)) := by ring
    _ = FR * (FL * (1 - v)) := by rw [hL]
    _ = (FL * FR) * (1 - v) := by ring

/-- The whole induction step in the claimed I/F identity is a ring identity. -/
theorem telescope_parent (FL FR IL IR p u v w : R)
    (hL : IL * (1 - u) = FL * (1 - v))
    (hR : IR * (1 - w) = FR * (1 - u))
    (hw : w = p * p * v) :
    (FL * FR + p * IL * IR) * (1 - w) =
      ((1 + p) * FL * FR) * (1 - p * v) := by
  have ht := denominator_free_telescope FL FR IL IR u v w hL hR
  calc
    (FL * FR + p * IL * IR) * (1 - w) =
        FL * FR * (1 - w) + p * ((IL * IR) * (1 - w)) := by ring
    _ = FL * FR * (1 - w) + p * ((FL * FR) * (1 - v)) := by rw [ht]
    _ = ((1 + p) * FL * FR) * (1 - p * v) := by rw [hw]; ring

/-- Algebraic guarded identity for Q = b*F+J, with a=b*c. -/
theorem guarded_identity (F I J a b c : R)
    (hpart : F = J + b * I)
    (htel : I * (1 - a) = F * (1 - c))
    (ha : a = b * c) :
    (1 - a) * (b * F + J) = (1 - a * b) * F := by
  rw [ha] at htel ⊢
  linear_combination -b * htel - (1 - b * c) * hpart

end Ring

section Cyclic
variable {p : ℕ} [NeZero p]

/-- Shift invariance by a unit makes a function on ZMod p constant. -/
theorem cyclic_constant {S : Type*} (f : ZMod p → S) (a : (ZMod p)ˣ)
    (h : ∀ z, f (z + (a : ZMod p)) = f z) : ∀ z, f z = f 0 := by
  have hn : ∀ n : ℕ, f (n • (a : ZMod p)) = f 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => simpa only [succ_nsmul, h] using ih
  intro z
  have hz : ((z * (↑(a⁻¹) : ZMod p)).val : ℕ) • (a : ZMod p) = z := by
    rw [nsmul_eq_mul, ZMod.natCast_zmod_val]
    simp [mul_assoc]
  simpa only [hz] using hn (z * (↑(a⁻¹) : ZMod p)).val

/-- The coefficient argument, entirely over natural counts. -/
theorem cyclic_uniform (q : ZMod p → ℕ) (a : (ZMod p)ˣ)
    (hshift : ∀ z, q (z + (a : ZMod p)) = q z)
    (hmass : ∑ z : ZMod p, q z = p) : ∀ z, q z = 1 := by
  have hc := cyclic_constant q a hshift
  have hm : p * q 0 = p * 1 := by
    simpa only [hc, Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul,
      mul_one] using hmass
  have hq : q 0 = 1 := (mul_left_cancel₀ (NeZero.ne p)) hm
  intro z
  exact (hc z).trans hq

/-- The coprime formulation needed for A = 2^n and odd P. -/
theorem cyclic_uniform_coprime (q : ZMod p → ℕ) (a : ℕ)
    (ha : a.Coprime p)
    (hshift : ∀ z, q (z + (a : ZMod p)) = q z)
    (hmass : ∑ z : ZMod p, q z = p) : ∀ z, q z = 1 := by
  exact cyclic_uniform q (ZMod.unitOfCoprime a ha) hshift hmass

end Cyclic

section Histograms
variable {p : ℕ} [NeZero p] {X : Type*} [Fintype X]

noncomputable def fiberCount (f : X → ZMod p) (z : ZMod p) : ℕ := by
  classical
  exact (Finset.univ.filter (fun x => f x = z)).card

/-- This is the precise guarded-bijection interface; the domain can be the
canonical finite sum type `Bits t ⊕ Starts t`, not a quotient. -/
theorem bijective_of_cyclic_fiber_counts (f : X → ZMod p) (a : ℕ)
    (ha : a.Coprime p) (hcard : Fintype.card X = p)
    (hshift : ∀ z, fiberCount f (z + (a : ZMod p)) = fiberCount f z) :
    Function.Bijective f := by
  classical
  have hm : ∑ z : ZMod p, fiberCount f z = p := by
    have hc := Finset.card_eq_sum_card_fiberwise
      (f := f) (s := Finset.univ) (t := Finset.univ) (by simp)
    simpa only [fiberCount, Finset.card_univ, hcard] using hc.symm
  have h1 := cyclic_uniform_coprime (fiberCount f) a ha hshift hm
  rw [Function.bijective_iff_existsUnique]
  intro z
  simpa only [fiberCount, Finset.mem_filter, Finset.mem_univ, true_and]
    using Finset.card_eq_one_iff_existsUnique.mp (h1 z)

noncomputable def histogram (f : X → ZMod p) : AddMonoidAlgebra ℤ (ZMod p) :=
  ∑ x, AddMonoidAlgebra.single (f x) 1

omit [NeZero p] in
lemma histogram_coeff (f : X → ZMod p) (z : ZMod p) :
    (histogram f).coeff z = (fiberCount f z : ℤ) := by
  classical
  simp [histogram, fiberCount, AddMonoidAlgebra.coeff_sum, Finset.sum_apply,
    AddMonoidAlgebra.coeff_single, Finsupp.single_apply]

/-- A group-algebra equation yields the full bijection; no quotient-polynomial
ring and no symbolic intersection are needed. Natural coefficients come from
actual finite fibers, not from subtracting polynomials. -/
theorem bijective_of_group_algebra (f : X → ZMod p) (a : ℕ)
    (ha : a.Coprime p) (hcard : Fintype.card X = p)
    (hinv : (1 - AddMonoidAlgebra.single (a : ZMod p) (1 : ℤ)) * histogram f = 0) :
    Function.Bijective f := by
  apply bijective_of_cyclic_fiber_counts f a ha hcard
  intro z
  have hh := congrArg (fun q : AddMonoidAlgebra ℤ (ZMod p) => q.coeff (z + a)) hinv
  simp only [sub_mul, one_mul, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply,
    AddMonoidAlgebra.coeff_single_mul_apply, one_mul, AddMonoidAlgebra.coeff_zero,
    Finsupp.zero_apply] at hh
  have hz : -(a : ZMod p) + (z + a) = z := by abel
  rw [hz, histogram_coeff, histogram_coeff] at hh
  exact_mod_cast sub_eq_zero.mp hh

end Histograms


end Audit4c
