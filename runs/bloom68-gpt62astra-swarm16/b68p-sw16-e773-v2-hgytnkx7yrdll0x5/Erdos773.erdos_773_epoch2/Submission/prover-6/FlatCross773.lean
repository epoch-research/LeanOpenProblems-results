import Submission.FlatDegenerate773
import Submission.FrameMultiplicity773

/-!
# Crossed marginals of the canonical finite frame law

The divisor estimate counts *rows*, not probabilities. Casting the short
coordinates to integers embeds the actual support into its frame type without
identifying any samples. On the matching scales each of the two closed long
intervals contains at least `L` points, giving a uniform upper bound on the
original row weights. There is no conditioning, even on the genuine mask.
-/

namespace Erdos773.FlatCross

open FlatLaw Finset

private def intFrame : Row ↪ FrameMultiplicity.Frame where
  toFun u := ((u.1.1, u.1.2), u.2)
  inj' := by
    rintro ⟨⟨m, n⟩, v⟩ ⟨⟨m', n'⟩, v'⟩ h
    simpa only [Prod.mk.injEq, Nat.cast_inj] using h

/-- The two crossed pairs, in physical slot order (zero-based indices). -/
abbrev Crossed (p q : Fin 4) : Prop :=
  (p = 0 ∧ q = 3) ∨ (p = 2 ∧ q = 1)

/-- On any finite set of actual rows, a pointwise atom cap suffices. In
particular there is no product-support or independence assumption here. -/
theorem raw_le_of_atom (s : Finset Row) (w : Row → ℝ) {A : ℝ} (hA : 0 ≤ A)
    (hw : ∀ u ∈ s, w u ≤ A) {p q : Fin 4} (hpq : Crossed p q)
    {X Y N : ℕ} (hX : X ≤ N) (hY : Y ≤ N) (hXY : X ≠ Y) :
    (∑ u ∈ s with (z u p).natAbs = X ∧ (z u q).natAbs = Y, w u) ≤
      16 * (FrameMultiplicity.divisorMax (2 * N) : ℝ)^2 * A := by
  let F := s.filter fun u => (z u p).natAbs = X ∧ (z u q).natAbs = Y
  have hc : F.card ≤ 16 * FrameMultiplicity.divisorMax (2 * N)^2 := by
    dsimp only [F]
    rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have h := FrameMultiplicity.card_natAbs_p1_p4_le (s.map intFrame) hX hY hXY
      rw [filter_map, card_map] at h
      exact h
    · have h := FrameMultiplicity.card_natAbs_p3_p2_le (s.map intFrame) hX hY hXY
      rw [filter_map, card_map] at h
      exact h
  calc
    _ ≤ ∑ _u ∈ F, A := sum_le_sum fun u hu => hw u (mem_filter.mp hu).1
    _ = (F.card : ℝ) * A := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hA

/-- Each canonical atom is at most `1/(J² L²)`, where `J = P.card`.
The first width is row-dependent and includes the integer rounding. -/
theorem atom_le {P : Finset ℕ} {M L : ℕ} (hL : 0 < L) (hP : P.Nonempty)
    (hp : ∀ p ∈ P, 0 < p ∧ p ≤ 2*M) {u : Row} (hu : u ∈ support P (2*M*(M*L)) L) :
    weight P (2*M*(M*L)) L u ≤ 1 / ((P.card : ℝ)^2 * (L : ℝ)^2) := by
  obtain ⟨hm, hn, _, _⟩ := mem_support.mp hu
  have ht := FlatDegenerate.width_ge (L := L) (hp _ hm).1 (hp _ hn).1 (hp _ hm).2 (hp _ hn).2
  have hl : 0 < (L : ℝ) := Nat.cast_pos.mpr hL
  have hj : 0 < (P.card : ℝ) := Nat.cast_pos.mpr hP.card_pos
  unfold weight
  apply one_div_le_one_div_of_le (mul_pos (sq_pos_of_pos hj) (sq_pos_of_pos hl))
  rw [pow_two (L : ℝ), ← mul_assoc]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (by exact_mod_cast ht) (sq_nonneg _))
    (by linarith only [hl]) hl.le (by positivity)

/-- Coefficient over `N²` for `N = M*L`. -/
noncomputable abbrev capCoeff (P : Finset ℕ) (M L : ℕ) : ℝ :=
  16 * (FrameMultiplicity.divisorMax (2*(M*L)) : ℝ)^2 * ((M : ℝ) / P.card)^2

/-- Unmasked crossed probability, in the normalization used by `FrameForm.PairCap`.
Zero is allowed for either output; only equality of the two outputs is excluded. -/
theorem raw_le {P : Finset ℕ} {M L : ℕ} (hM : 0 < M) (hL : 0 < L) (hP : P.Nonempty)
    (hp : ∀ p ∈ P, 0 < p ∧ p ≤ 2*M) {p q : Fin 4} (hpq : Crossed p q)
    {X Y : ℕ} (hX : X ≤ M*L) (hY : Y ≤ M*L) (hXY : X ≠ Y) :
    (∑ u ∈ support P (2*M*(M*L)) L with (z u p).natAbs = X ∧ (z u q).natAbs = Y,
        weight P (2*M*(M*L)) L u) ≤ capCoeff P M L / ((M*L : ℕ) : ℝ)^2 := by
  refine (raw_le_of_atom _ _ (by positivity) (fun _ hu => atom_le hL hP hp hu) hpq hX hY hXY).trans_eq ?_
  unfold capCoeff
  rw [Nat.cast_mul]
  have hm : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hl : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
  have hj : (P.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hP.card_pos.ne'
  field_simp

/-- Physical slots `(P₁,P₄)`. -/
theorem raw03_le {P : Finset ℕ} {M L X Y : ℕ} (hM : 0 < M) (hL : 0 < L) (hP : P.Nonempty)
    (hp : ∀ p ∈ P, 0 < p ∧ p ≤ 2*M) (hX : X ≤ M*L) (hY : Y ≤ M*L) (hXY : X ≠ Y) :
    (∑ u ∈ support P (2*M*(M*L)) L with (z u 0).natAbs = X ∧ (z u 3).natAbs = Y,
        weight P (2*M*(M*L)) L u) ≤
      (16 * (FrameMultiplicity.divisorMax (2*(M*L)) : ℝ)^2 * ((M : ℝ) / P.card)^2) /
        ((M*L : ℕ) : ℝ)^2 :=
  raw_le hM hL hP hp (Or.inl ⟨rfl, rfl⟩) hX hY hXY

/-- Physical slots `(P₃,P₂)` (not `(P₂,P₃)`). -/
theorem raw21_le {P : Finset ℕ} {M L X Y : ℕ} (hM : 0 < M) (hL : 0 < L) (hP : P.Nonempty)
    (hp : ∀ p ∈ P, 0 < p ∧ p ≤ 2*M) (hX : X ≤ M*L) (hY : Y ≤ M*L) (hXY : X ≠ Y) :
    (∑ u ∈ support P (2*M*(M*L)) L with (z u 2).natAbs = X ∧ (z u 1).natAbs = Y,
        weight P (2*M*(M*L)) L u) ≤
      (16 * (FrameMultiplicity.divisorMax (2*(M*L)) : ℝ)^2 * ((M : ℝ) / P.card)^2) /
        ((M*L : ℕ) : ℝ)^2 :=
  raw_le hM hL hP hp (Or.inr ⟨rfl, rfl⟩) hX hY hXY

end Erdos773.FlatCross
