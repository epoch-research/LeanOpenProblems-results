import FormalConjecturesUtil

/-! # Bin arithmetic for the torus splitter

We use the representatives in `[0,p)` of `ZMod p`. Scaling such a representative by `T`
gives a bin number (the quotient by `p`) and a position in the bin (the remainder).
No primality assumption on `p` is needed.
-/

namespace Erdos66.Branch

/-- Index of the bin containing `x`: the quotient of `T * x.val` by `p`. -/
def coarse {p : ℕ} [NeZero p] (T : ℕ) (x : ZMod p) : ℕ := T * x.val / p

/-- Position of `x` in its bin, as the least nonnegative representative of `T * x`. -/
def resid {p : ℕ} [NeZero p] (T : ℕ) (x : ZMod p) : ℕ := ((T : ZMod p) * x).val

section Bins

variable {p : ℕ} [NeZero p]

/-- A positive scale gives bin indices strictly below that scale. -/
theorem coarse_lt {T : ℕ} (hT : 0 < T) (x : ZMod p) : coarse T x < T :=
  (Nat.div_lt_iff_lt_mul (NeZero.pos p)).2 (Nat.mul_lt_mul_of_pos_left x.val_lt hT)

/-- The bin position is always below the modulus. -/
theorem resid_lt (T : ℕ) (x : ZMod p) : resid T x < p := ZMod.val_lt _

/-- Reduction of the bin position back to `ZMod p`. -/
theorem natCast_resid (T : ℕ) (x : ZMod p) : (resid T x : ZMod p) = (T : ZMod p) * x :=
  ZMod.natCast_zmod_val _

/-- The bin position is the remainder of the scaled representative. -/
theorem resid_eq_mod (T : ℕ) (x : ZMod p) : resid T x = T * x.val % p := by
  rw [← ZMod.val_natCast p (T * x.val), Nat.cast_mul, ZMod.natCast_zmod_val]
  rfl

/-- Quotient–remainder decomposition of the scaled representative. -/
theorem resid_add_mul_coarse (T : ℕ) (x : ZMod p) :
    resid T x + p * coarse T x = T * x.val := by
  rw [resid_eq_mod]
  exact Nat.mod_add_div _ _

/-- At even scale, symmetric endpoints in one bin have an exact integer midpoint after
scaling and taking residues. This includes the case where the original endpoints wrap. -/
theorem resid_midpoint {T : ℕ} {X Y : ZMod p} (hT : Even T)
    (hbin : coarse T (X + Y) = coarse T (X - Y)) :
    (resid T (X + Y) : ℤ) + (resid T (X - Y) : ℤ) = 2 * (resid T X : ℤ) := by
  obtain ⟨k, hk⟩ := hT.two_dvd
  have hhalf : k * ((X + Y).val + (X - Y).val) ≡ resid T X [MOD p] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ p).1
    simp only [Nat.cast_mul, Nat.cast_add, ZMod.natCast_zmod_val, natCast_resid, hk, Nat.cast_ofNat]
    ring
  -- Doubling the congruence gives modulus `2*p`, and the two equal bin indices
  -- contribute a multiple of exactly this modulus.
  have hsplit : 2 * (k * ((X + Y).val + (X - Y).val)) =
      (2 * p) * coarse T (X - Y) + (resid T (X + Y) + resid T (X - Y)) := by
    rw [← mul_assoc, ← hk, mul_add, ← resid_add_mul_coarse T (X + Y),
      ← resid_add_mul_coarse T (X - Y), hbin]
    ring
  have hsum := hhalf.mul_left' 2
  rw [hsplit, Nat.modulus_mul_add_modEq_iff] at hsum
  have hu := resid_lt T (X + Y)
  have hv := resid_lt T (X - Y)
  have hx := resid_lt T X
  exact_mod_cast hsum.eq_of_lt_of_lt (by omega) (by omega)

/-- Residue differences in a common bin are scaled differences of representatives.
In particular, one can take `u = X + Y` and `v = X - Y`. -/
theorem resid_sub_of_coarse_eq {T : ℕ} {u v : ZMod p} (hbin : coarse T u = coarse T v) :
    (resid T u : ℤ) - (resid T v : ℤ) = (T : ℤ) * ((u.val : ℤ) - (v.val : ℤ)) := by
  have hu := resid_add_mul_coarse T u
  have hv := resid_add_mul_coarse T v
  rw [hbin] at hu
  have hn : resid T u + T * v.val = T * u.val + resid T v := by omega
  rw [mul_sub, sub_eq_sub_iff_add_eq_add]
  exact_mod_cast hn

/-- The difference of the representatives of any two points in the same bin is short. -/
theorem short_of_coarse_eq {T : ℕ} {u v : ZMod p} (hbin : coarse T u = coarse T v) :
    T * ((u.val : ℤ) - (v.val : ℤ)).natAbs < p := by
  have h := congrArg Int.natAbs (resid_sub_of_coarse_eq hbin)
  rw [Int.natAbs_mul, Int.natAbs_natCast] at h
  rw [← h]
  have hu := resid_lt T u
  have hv := resid_lt T v
  omega

end Bins

section Matrices

variable {b p T B : ℕ} {M N : Matrix (Fin b) (Fin b) ℤ} {δ ε : Fin b → ℤ}

/-- The scaled absolute value of a row product is bounded by the absolute row sum
multiplied by the common bound on the scaled coordinates. -/
private theorem scaled_mulVec_le (hM : ∀ i, (∑ j, (M i j).natAbs) ≤ B)
    (hδ : ∀ j, T * (δ j).natAbs < p) (i : Fin b) : T * (M.mulVec δ i).natAbs ≤ B * p := by
  rw [Matrix.mulVec_apply_eq_sum]
  calc
    T * (∑ j, M i j * δ j).natAbs ≤ T * ∑ j, (M i j * δ j).natAbs :=
      Nat.mul_le_mul_left _ (Int.natAbs_sum_le _ _)
    _ = ∑ j, (M i j).natAbs * (T * (δ j).natAbs) := by
      simp only [Finset.mul_sum, Int.natAbs_mul]
      exact Finset.sum_congr rfl fun j _ ↦ mul_left_comm ..
    _ ≤ ∑ j, (M i j).natAbs * p := Finset.sum_le_sum fun j _ ↦ Nat.mul_le_mul_left _ (hδ j).le
    _ = (∑ j, (M i j).natAbs) * p := (Finset.sum_mul ..).symm
    _ ≤ B * p := Nat.mul_le_mul_right _ (hM i)

/-- If the scale exceeds twice the row bound, each coordinate of the difference of
the two matrix products has absolute value strictly below `p`. -/
theorem mulVec_sub_natAbs_lt (hT : 2 * B < T)
    (hM : ∀ i, (∑ j, (M i j).natAbs) ≤ B) (hN : ∀ i, (∑ j, (N i j).natAbs) ≤ B)
    (hδ : ∀ j, T * (δ j).natAbs < p) (hε : ∀ j, T * (ε j).natAbs < p) (i : Fin b) :
    (M.mulVec δ i - N.mulVec ε i).natAbs < p := by
  have hp : 0 < p := (Nat.zero_le _).trans_lt (hδ i)
  apply Nat.lt_of_mul_lt_mul_left (a := T)
  calc
    T * (M.mulVec δ i - N.mulVec ε i).natAbs
        ≤ T * ((M.mulVec δ i).natAbs + (N.mulVec ε i).natAbs) :=
      Nat.mul_le_mul_left _ (Int.natAbs_sub_le ..)
    _ ≤ B * p + B * p := by
      rw [mul_add]
      exact Nat.add_le_add (scaled_mulVec_le hM hδ i) (scaled_mulVec_le hN hε i)
    _ = (2 * B) * p := by ring
    _ < T * p := Nat.mul_lt_mul_of_pos_right hT hp

/-- Coordinatewise congruence of matrix products of short vectors lifts to equality over `ℤ`. -/
theorem mulVec_eq_of_short_modEq (hT : 2 * B < T)
    (hM : ∀ i, (∑ j, (M i j).natAbs) ≤ B) (hN : ∀ i, (∑ j, (N i j).natAbs) ≤ B)
    (hδ : ∀ j, T * (δ j).natAbs < p) (hε : ∀ j, T * (ε j).natAbs < p)
    (hmod : ∀ i, M.mulVec δ i ≡ N.mulVec ε i [ZMOD (p : ℤ)]) : M.mulVec δ = N.mulVec ε := by
  funext i
  apply sub_eq_zero.mp
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (hmod i).symm.dvd
  simpa only [Int.natAbs_natCast] using mulVec_sub_natAbs_lt hT hM hN hδ hε i

/-- Version of `mulVec_eq_of_short_modEq` using equality of casts in `ZMod p`.
`RingHom.map_mulVec` rewrites those casts as products of the reduced matrix and vector. -/
theorem mulVec_eq_of_short_zmod_eq (hT : 2 * B < T)
    (hM : ∀ i, (∑ j, (M i j).natAbs) ≤ B) (hN : ∀ i, (∑ j, (N i j).natAbs) ≤ B)
    (hδ : ∀ j, T * (δ j).natAbs < p) (hε : ∀ j, T * (ε j).natAbs < p)
    (hmod : ∀ i, (M.mulVec δ i : ZMod p) = (N.mulVec ε i : ZMod p)) : M.mulVec δ = N.mulVec ε :=
  mulVec_eq_of_short_modEq hT hM hN hδ hε fun i ↦ (ZMod.intCast_eq_intCast_iff _ _ p).1 (hmod i)

end Matrices

end Erdos66.Branch
