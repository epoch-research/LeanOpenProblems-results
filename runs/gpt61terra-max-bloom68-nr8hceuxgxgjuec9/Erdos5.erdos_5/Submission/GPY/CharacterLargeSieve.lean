import Submission.GPY.PrimitiveCharacter

/-!
# A primitive-character large sieve with a logarithmic loss

Combining the fixed-modulus Gauss/character-Bessel inequality with the
Farey-fraction additive large sieve proves

`∑_{q≤Q} (q/φ(q)) ∑_{χ primitive mod q} |∑ₙ aₙχ(n)|²
    ≤ (N + 4Q²(1+log Q²)) ∑ₙ |aₙ|²`.

The extra logarithm is nonoptimal but explicit.  This is a genuine large
sieve theorem, not Bombieri–Vinogradov: the Vaughan mean-value estimates and
small-modulus prime-distribution input still have to be established.
-/

open Finset
open scoped BigOperators

set_option maxHeartbeats 1000000

namespace GPY.CharacterLargeSieve

open GPY.ExponentialKernel GPY.FareyLargeSieve GPY.PrimitiveCharacter

/-- The standard character on `ZMod q` agrees with the exponential phase of
a natural representative. -/
theorem stdAddChar_mul_eq_phase {q : ℕ} [NeZero q] (r : ZMod q) (n : ℕ) :
    ZMod.stdAddChar (r * (n : ZMod q)) = phase ((r.val : ℝ) / q * n) := by
  have hcast : r * (n : ZMod q) = ((r.val * n : ℕ) : ZMod q) := by
    rw [Nat.cast_mul, ZMod.natCast_zmod_val]
  rw [hcast, ZMod.stdAddChar_apply, ZMod.toCircle_natCast]
  unfold phase
  congr 1
  push_cast
  ring

/-- A sum on `ZMod q` is the sum over the canonical representatives
`0, …, q-1`. -/
theorem sum_zmod_eq_range {q : ℕ} [NeZero q] {M : Type*} [AddCommMonoid M]
    (f : ZMod q → M) :
    (∑ r : ZMod q, f r) = ∑ b ∈ Finset.range q, f (b : ZMod q) := by
  have hfin (b : Fin q) : ZMod.finEquiv q b = (b.val : ZMod q) := by
    apply ZMod.val_injective q
    have hv : (ZMod.finEquiv q b).val = b.val := by
      cases q with
      | zero => exact (NeZero.ne 0 rfl).elim
      | succ q => rfl
    rw [hv, ZMod.val_natCast, Nat.mod_eq_of_lt b.isLt]
  calc
    _ = ∑ b : Fin q, f (b.val : ZMod q) := by
      symm
      apply Fintype.sum_equiv (ZMod.finEquiv q).toEquiv
      intro b
      change f (b.val : ZMod q) = f (ZMod.finEquiv q b)
      rw [hfin]
    _ = ∑ b ∈ Finset.range q, f (b : ZMod q) :=
      Fin.sum_univ_eq_sum_range (fun b => f (b : ZMod q)) q

/-- The reduced additive vector is precisely the collection of reduced
fractions at one denominator. -/
theorem reducedVector_energy_eq {q N : ℕ} [NeZero q] (a : Fin N → ℂ) :
    (∑ r : ZMod q, ‖reducedVector N a r‖ ^ 2) =
      ∑ b ∈ (Finset.range q).filter (fun b => b.Coprime q),
        ‖∑ n : Fin N, phase (((b : ℝ) / q) * n.val) * a n‖ ^ 2 := by
  classical
  rw [sum_zmod_eq_range, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro b hb
  have hbq : b < q := Finset.mem_range.mp hb
  by_cases hc : b.Coprime q
  · have hu : IsUnit (b : ZMod q) := (ZMod.isUnit_iff_coprime b q).2 hc
    rw [if_pos hc]
    simp only [reducedVector, if_pos hu, additiveVector]
    congr 2
    apply Finset.sum_congr rfl
    intro n hn
    rw [stdAddChar_mul_eq_phase, ZMod.val_natCast, Nat.mod_eq_of_lt hbq]
  · have hu : ¬ IsUnit (b : ZMod q) := fun h => hc ((ZMod.isUnit_iff_coprime b q).1 h)
    simp [reducedVector, hc, hu]

/-- Reorder a sum over Farey pairs as a sum over denominators and their
reduced representatives. -/
theorem sum_farey_eq (Q : ℕ) (f : ℕ × ℕ → ℝ) :
    (∑ qa ∈ farey Q, f qa) =
      ∑ q ∈ Finset.Icc 1 Q, ∑ b ∈ (Finset.range q).filter (fun b => b.Coprime q), f (q, b) := by
  classical
  unfold farey
  rw [Finset.sum_filter, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro q hq
  have hqQ : q ≤ Q := (Finset.mem_Icc.mp hq).2
  have hsubset : Finset.range q ⊆ Finset.range Q := Finset.range_mono hqQ
  calc
    _ = ∑ b ∈ Finset.range q, if b < q ∧ b.Coprime q then f (q, b) else 0 := by
      symm
      apply Finset.sum_subset hsubset
      intro b hbQ hbq
      have hn : ¬ b < q := by
        intro h
        exact hbq (Finset.mem_range.mpr h)
      simp [hn]
    _ = ∑ b ∈ (Finset.range q).filter (fun b => b.Coprime q), f (q, b) := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro b hb
      simp only [Finset.mem_range.mp hb, true_and]

/-- The primitive-character large sieve, with an explicit logarithmic loss. -/
theorem primitive_character_large_sieve (Q N : ℕ) (hQ : 0 < Q) (a : Fin N → ℂ) :
    (∑ q ∈ Finset.Icc 1 Q, ((q : ℝ) / (q.totient : ℝ)) * primitiveEnergy q N a) ≤
      ((N : ℝ) + 4 * ((Q ^ 2 : ℕ) : ℝ) * (1 + Real.log ((Q ^ 2 : ℕ) : ℝ))) *
        (∑ n : Fin N, ‖a n‖ ^ 2) := by
  classical
  let f : ℕ × ℕ → ℝ := fun qa =>
    ‖∑ n : Fin N, phase (frequency qa * n.val) * a n‖ ^ 2
  have hlocal (q : ℕ) (hq : q ∈ Finset.Icc 1 Q) :
      ((q : ℝ) / (q.totient : ℝ)) * primitiveEnergy q N a ≤
        ∑ b ∈ (Finset.range q).filter (fun b => b.Coprime q), f (q, b) := by
    have hqpos : 0 < q := by have := (Finset.mem_Icc.mp hq).1; omega
    letI : NeZero q := ⟨hqpos.ne'⟩
    have hφ : (0 : ℝ) < q.totient := by exact_mod_cast (Nat.totient_pos.mpr hqpos)
    have hp := primitive_character_local (q := q) a
    rw [reducedVector_energy_eq a] at hp
    change ((q : ℝ) / (q.totient : ℝ)) * primitiveEnergy q N a ≤ _
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ hφ).2
    simpa only [f, frequency, mul_comm] using hp
  calc
    _ ≤ ∑ q ∈ Finset.Icc 1 Q,
        ∑ b ∈ (Finset.range q).filter (fun b => b.Coprime q), f (q, b) :=
      Finset.sum_le_sum hlocal
    _ = ∑ qa ∈ farey Q, f qa := (sum_farey_eq Q f).symm
    _ ≤ _ := farey_additive_large_sieve Q N hQ a

#print axioms stdAddChar_mul_eq_phase
#print axioms sum_zmod_eq_range
#print axioms reducedVector_energy_eq
#print axioms sum_farey_eq
#print axioms primitive_character_large_sieve

end GPY.CharacterLargeSieve
