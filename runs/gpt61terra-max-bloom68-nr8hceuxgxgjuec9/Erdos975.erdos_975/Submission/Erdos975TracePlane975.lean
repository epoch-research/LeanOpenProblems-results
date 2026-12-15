import Submission.Erdos975FiniteFourier975

/-!
Finite trace-kernel cardinalities and reciprocal Fourier mass.  These are
algebraic identities, not an asymptotic for polynomial divisor sums.
-/

namespace Erdos975TracePlane975

open Erdos975FiniteFourier975

variable {A B : Type*} [AddGroup A] [Fintype A] [DecidableEq A]
  [AddGroup B] [Fintype B] [DecidableEq B]

/-- The nonzero part of the kernel of an additive map. -/
noncomputable def nonzeroKernel (t : A →+ B) : Finset A := by
  classical
  exact (Finset.univ.filter fun x => t x = 0).erase 0

omit [DecidableEq A] in
/-- For a surjective additive map every fiber has the size of the kernel. -/
theorem kernel_card_mul (t : A →+ B) (ht : Function.Surjective t) :
    ((Finset.univ.filter fun x => t x = 0).card) * Fintype.card B = Fintype.card A := by
  classical
  have hh := Finset.card_eq_sum_card_fiberwise
    (s := (Finset.univ : Finset A)) (t := (Finset.univ : Finset B))
    (f := t) (fun _ _ => Finset.mem_univ _)
  have heq : ∀ y : B,
      (Finset.univ.filter fun x : A => t x = y).card =
        (Finset.univ.filter fun x : A => t x = 0).card := by
    intro y
    apply AddMonoidHom.card_fiber_eq_of_mem_range t
    · exact ht y
    · exact ht 0
  calc
    ((Finset.univ.filter fun x => t x = 0).card) * Fintype.card B =
        ∑ _y : B, (Finset.univ.filter fun x : A => t x = 0).card := by simp [mul_comm]
    _ = ∑ y : B, (Finset.univ.filter fun x : A => t x = y).card := by
      apply Finset.sum_congr rfl
      intro y hy
      exact (heq y).symm
    _ = Fintype.card A := by simpa using hh.symm

/-- Removing zero turns the kernel cardinal into the nonzero plane cardinal. -/
theorem nonzeroKernel_card_add_one_mul (t : A →+ B) (ht : Function.Surjective t) :
    ((nonzeroKernel t).card + 1) * Fintype.card B = Fintype.card A := by
  classical
  have hz : (0 : A) ∈ Finset.univ.filter (fun x => t x = 0) := by simp
  have hcard : (nonzeroKernel t).card + 1 =
      (Finset.univ.filter fun x => t x = 0).card := by
    exact Finset.card_erase_add_one hz
  rw [hcard]
  exact kernel_card_mul t ht

/-- In a three-dimensional vector-space-sized domain, a surjective
    one-dimensional trace has exactly `p^2 - 1` nonzero kernel elements. -/
theorem nonzeroKernel_card_of_cubic_size (t : A →+ B) (ht : Function.Surjective t)
    (p : ℕ) (hp : 0 < p) (hA : Fintype.card A = p ^ 3)
    (hB : Fintype.card B = p) :
    (nonzeroKernel t).card = p ^ 2 - 1 := by
  have hh := nonzeroKernel_card_add_one_mul t ht
  rw [hA, hB] at hh
  have hs : (nonzeroKernel t).card + 1 = p ^ 2 := by
    apply Nat.eq_of_mul_eq_mul_right hp
    calc
      ((nonzeroKernel t).card + 1) * p = p ^ 3 := hh
      _ = p ^ 2 * p := by ring
  omega

section FiniteField

variable (F : Type*) [Field F] [Fintype F] [DecidableEq F]
  [Fact (ringChar F).Prime] [Algebra (ZMod (ringChar F)) F]

omit [DecidableEq F] in
/-- The finite-field trace onto the prime field is surjective. -/
theorem finiteField_trace_surjective :
    Function.Surjective (Algebra.trace (ZMod (ringChar F)) F) := by
  have htr : Algebra.trace (ZMod (ringChar F)) F ≠ 0 := by
    rcases FiniteField.trace_to_zmod_nondegenerate F (a := 1) one_ne_zero with ⟨b, hb⟩
    have hb' : Algebra.trace (ZMod (ringChar F)) F b ≠ 0 := by simpa using hb
    intro hzero
    apply hb'
    rw [hzero]
    rfl
  exact LinearMap.surjective_of_ne_zero htr

/-- The nonzero trace-zero plane in a cubic finite extension has `p^2 - 1`
    elements, where `p` is the field characteristic. -/
theorem cubic_nonzero_trace_card
    (hdeg : Module.finrank (ZMod (ringChar F)) F = 3) :
    (nonzeroKernel (Algebra.trace (ZMod (ringChar F)) F).toAddMonoidHom).card =
      (ringChar F) ^ 2 - 1 := by
  let p := ringChar F
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hA : Fintype.card F = p ^ 3 := by
    rw [Module.card_eq_pow_finrank (K := ZMod p) (V := F), hdeg, ZMod.card]
  have hB : Fintype.card (ZMod p) = p := ZMod.card p
  exact nonzeroKernel_card_of_cubic_size _ (finiteField_trace_surjective F) p hp hA hB

/-- Exact squared mass of the cubic trace-zero inverse kernel. -/
theorem cubic_trace_reciprocal_second_moment
    (hdeg : Module.finrank (ZMod (ringChar F)) F = 3)
    (a : F) (ψ : AddChar F ℂ) (hψ : ψ.IsPrimitive) :
    (∑ x : F, ‖reciprocalKernel
      (nonzeroKernel (Algebra.trace (ZMod (ringChar F)) F).toAddMonoidHom) a ψ x‖ ^ 2) =
      ((ringChar F) ^ 3 : ℝ) * (((ringChar F) ^ 2 - 1 : ℕ) : ℝ) := by
  rw [reciprocalKernel_second_moment_real _ _ _ hψ, cubic_nonzero_trace_card F hdeg]
  rw [Module.card_eq_pow_finrank (K := ZMod (ringChar F)) (V := F), hdeg, ZMod.card]
  push_cast
  rfl

/-- The trace-zero kernel has a nonconstant Fourier mode of unit normalized
    size; no generic strict contraction holds on the mean-zero space. -/
theorem cubic_trace_reciprocal_has_unit_mode
    (hdeg : Module.finrank (ZMod (ringChar F)) F = 3)
    (a : F) (ψ : AddChar F ℂ) (hψ : ψ.IsPrimitive) :
    ∃ l₀ : F, l₀ ≠ 0 ∧ Algebra.trace (ZMod (ringChar F)) F l₀ = 0 ∧
      ‖(Fintype.card F : ℂ)⁻¹ * (∑ x : F, reciprocalKernel
        (nonzeroKernel (Algebra.trace (ZMod (ringChar F)) F).toAddMonoidHom) a ψ x *
          ψ (x / l₀))‖ = 1 := by
  classical
  let s := nonzeroKernel (Algebra.trace (ZMod (ringChar F)) F).toAddMonoidHom
  have hp : 2 ≤ ringChar F := (Fact.out : (ringChar F).Prime).two_le
  have hs : s.Nonempty := by
    apply Finset.card_pos.mp
    change 0 < (nonzeroKernel (Algebra.trace (ZMod (ringChar F)) F).toAddMonoidHom).card
    rw [cubic_nonzero_trace_card F hdeg]
    have hpow : 4 ≤ (ringChar F)^2 := by
      simpa using Nat.pow_le_pow_left hp 2
    omega
  obtain ⟨l₀, hl₀⟩ := hs
  have hm : l₀ ≠ 0 ∧ Algebra.trace (ZMod (ringChar F)) F l₀ = 0 := by
    have ht := hl₀
    change l₀ ∈ (Finset.univ.filter (fun x : F =>
      (Algebra.trace (ZMod (ringChar F)) F).toAddMonoidHom x = 0)).erase 0 at ht
    have he := Finset.mem_erase.mp ht
    refine ⟨he.1, ?_⟩
    have hz := (Finset.mem_filter.mp he.2).2
    simpa only [LinearMap.toAddMonoidHom_coe] using hz
  exact ⟨l₀, hm.1, hm.2, reciprocalKernel_normalized_mode_norm s a ψ hψ hl₀⟩

end FiniteField

#print axioms kernel_card_mul
#print axioms nonzeroKernel_card_add_one_mul
#print axioms nonzeroKernel_card_of_cubic_size
#print axioms finiteField_trace_surjective
#print axioms cubic_nonzero_trace_card
#print axioms cubic_trace_reciprocal_second_moment
#print axioms cubic_trace_reciprocal_has_unit_mode

end Erdos975TracePlane975
