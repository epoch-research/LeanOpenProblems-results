import Mathlib

/-! # Finite off/fit averaging (f185 §3)

`S` and `T` are full axes of one box. No division by their cardinalities is used.
The artificial estimate is over **all** `p ∈ S` at each fixed `g ∈ T`; only
on `S \\ off` do we compare it with the physical multiplicity.
-/

namespace Erdos970.F185

open Finset
open scoped BigOperators

/-- Fixed rates, independent of the box, dyad and number of cells. -/
structure Rates where
  c₁ : ℝ
  c₂ : ℝ
  C : ℝ
  c₁_pos : 0 < c₁
  c₂_pos : 0 < c₂
  C_pos : 0 < C

namespace Rates
variable (K : Rates)

noncomputable def weight : ℝ := min 1 (K.c₁ / K.C)
/-- Certified fraction of `U` in the physical mean. -/
noncomputable def gain : ℝ := min K.c₁ (K.weight * K.c₂) / 2
/-- Certified pointwise level, in units of `U`, on the extracted parents. -/
noncomputable def level : ℝ := K.gain / 2
/-- Certified reciprocal share of the clean family (dyadic endpoints). -/
noncomputable def share : ℝ := K.level / (2 * K.C)

theorem weight_pos : 0 < K.weight := lt_min one_pos (div_pos K.c₁_pos K.C_pos)
theorem weight_le_one : K.weight ≤ 1 := min_le_left ..
theorem weight_cost : K.weight * K.C ≤ K.c₁ :=
  (le_div_iff₀ K.C_pos).mp (min_le_right ..)
theorem gain_pos : 0 < K.gain := div_pos (lt_min K.c₁_pos (mul_pos K.weight_pos K.c₂_pos)) (by norm_num)
theorem level_pos : 0 < K.level := half_pos K.gain_pos
theorem share_pos : 0 < K.share := div_pos K.level_pos (mul_pos (by norm_num) K.C_pos)
theorem two_gain_off : 2 * K.gain ≤ K.c₁ := by
  unfold gain
  linarith only [min_le_left K.c₁ (K.weight * K.c₂)]
theorem two_gain_source : 2 * K.gain ≤ K.weight * K.c₂ := by
  unfold gain
  linarith only [min_le_right K.c₁ (K.weight * K.c₂)]

/-- User-supplied exceptional fraction `e`. -/
theorem exceptions_of_fraction {S E : ℕ} {e : ℝ}
    (hcount : (E : ℝ) ≤ e * S) (he : e ≤ K.gain / K.c₁) :
    K.c₁ * E ≤ K.gain * S := calc
  _ ≤ K.c₁ * (e * S) := mul_le_mul_of_nonneg_left hcount K.c₁_pos.le
  _ = (e * K.c₁) * S := by ring
  _ ≤ _ := mul_le_mul_of_nonneg_right ((le_div_iff₀ K.c₁_pos).mp he) (Nat.cast_nonneg S)
end Rates

variable {P G : Type*}

/-- A source certificate, not a probability/independence hypothesis. -/
structure SourceOn (K : Rates) (U : ℝ) (S : Finset P) (T : Finset G) (off : Finset P)
    (N A : P → G → ℝ) : Prop where
  allP : ∀ g ∈ T, K.c₂ * U * S.card ≤ ∑ p ∈ S, A p g
  cap : ∀ p ∈ S, ∀ g ∈ T, A p g ≤ K.C * U
  fit : ∀ p ∈ S, p ∉ off → ∀ g ∈ T, A p g ≤ N p g

/-- A single clean-box certificate. `exc` may meet either the fit or off set.
`source.inl` means all off (in particular, no source needs to be constructed).
The real pointwise cap is NOT needed for this certificate or its mean theorem. -/
structure Columns (K : Rates) (U : ℝ) (S : Finset P) (T : Finset G) (N : P → G → ℝ) where
  off : Finset P
  exc : Finset P
  off_sub : off ⊆ S
  small : K.c₁ * exc.card ≤ K.gain * S.card
  nonneg : ∀ p ∈ S, ∀ g ∈ T, 0 ≤ N p g
  off_lower : ∀ p ∈ off, p ∉ exc → K.c₁ * U * T.card ≤ ∑ g ∈ T, N p g
  source : off = S ∨ ∃ A, SourceOn K U S T off N A

variable {K : Rates} {U : ℝ} {S : Finset P} {T : Finset G} {N : P → G → ℝ}

/-- Off columns alone. The cost of possible bad columns is explicit. -/
theorem Columns.off_sum (D : Columns K U S T N) (hU : 0 ≤ U) :
    (K.c₁ * ((D.off.card : ℝ) - D.exc.card)) * (U * T.card) ≤
      ∑ p ∈ D.off, ∑ g ∈ T, N p g := by
  classical
  have hNat := (card_le_card (subset_union_left : D.off ⊆ D.off ∪ D.exc)).trans_eq
    (card_sdiff_add_card D.off D.exc).symm
  have hc : (D.off.card : ℝ) - D.exc.card ≤ (D.off \ D.exc).card := by
    have h' : (D.off.card : ℝ) ≤ (D.off \ D.exc).card + (D.exc.card : ℝ) := by exact_mod_cast hNat
    linarith
  calc
    _ = ((D.off.card : ℝ) - D.exc.card) * (K.c₁ * U * T.card) := by ring
    _ ≤ ((D.off \ D.exc).card : ℝ) * (K.c₁ * U * T.card) :=
      mul_le_mul_of_nonneg_right hc (by have := K.c₁_pos; positivity)
    _ = ∑ _p ∈ D.off \ D.exc, (K.c₁ * U * T.card) := by simp
    _ ≤ ∑ p ∈ D.off \ D.exc, ∑ g ∈ T, N p g := sum_le_sum fun p hp =>
      D.off_lower p (mem_sdiff.mp hp).1 (mem_sdiff.mp hp).2
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg sdiff_subset fun p hp _ =>
      sum_nonneg (D.nonneg p (D.off_sub hp))

/-- Fitted columns: Fubini over the full rectangle, then remove **all** off
columns at the pointwise artificial price. No comparison on an off column. -/
theorem SourceOn.fit_sum {O : Finset P} {A : P → G → ℝ} (H : SourceOn K U S T O N A)
    (hO : O ⊆ S) [DecidableEq P] :
    (K.c₂ * S.card - K.C * O.card) * (U * T.card) ≤ ∑ p ∈ S \ O, ∑ g ∈ T, N p g := by
  have htotal : (K.c₂ * S.card) * (U * T.card) ≤ ∑ p ∈ S, ∑ g ∈ T, A p g := calc
    _ = ∑ _g ∈ T, K.c₂ * U * S.card := by simp; ring
    _ ≤ ∑ g ∈ T, ∑ p ∈ S, A p g := sum_le_sum H.allP
    _ = _ := sum_comm
  have hoff : ∑ p ∈ O, ∑ g ∈ T, A p g ≤ (K.C * O.card) * (U * T.card) := calc
    _ ≤ ∑ _p ∈ O, ∑ _g ∈ T, K.C * U := sum_le_sum fun p hp => sum_le_sum (H.cap p (hO hp))
    _ = _ := by simp; ring
  have hfit : ∑ p ∈ S \ O, ∑ g ∈ T, A p g ≤ ∑ p ∈ S \ O, ∑ g ∈ T, N p g :=
    sum_le_sum fun p hp => sum_le_sum (H.fit p (mem_sdiff.mp hp).1 (mem_sdiff.mp hp).2)
  rw [← sum_sdiff (f := fun p => ∑ g ∈ T, A p g) hO] at htotal
  linarith only [htotal, hoff, hfit]

/-- Unnormalized physical mean; meaningful also for empty axes. -/
theorem Columns.mean (D : Columns K U S T N) (hU : 0 ≤ U) :
    K.gain * U * S.card * T.card ≤ ∑ p ∈ S, ∑ g ∈ T, N p g := by
  classical
  let v := U * (T.card : ℝ)
  have hv : 0 ≤ v := mul_nonneg hU (Nat.cast_nonneg _)
  have hs : 0 ≤ (S.card : ℝ) := Nat.cast_nonneg _
  have ho : 0 ≤ (D.off.card : ℝ) := Nat.cast_nonneg _
  have off := D.off_sum hU
  have pay : K.gain * S.card ≤ 2 * K.gain * S.card - K.c₁ * D.exc.card := by
    linarith only [D.small]
  calc
    _ = K.gain * S.card * v := by dsimp [v]; ring
    _ ≤ (2 * K.gain * S.card - K.c₁ * D.exc.card) * v := mul_le_mul_of_nonneg_right pay hv
    _ ≤ _ := by
      rcases D.source with hh | ⟨A, H⟩
      · rw [hh] at off
        exact (mul_le_mul_of_nonneg_right (by
          linarith only [mul_le_mul_of_nonneg_right K.two_gain_off hs]) hv).trans off
      · have cost := mul_le_mul_of_nonneg_right K.weight_cost ho
        have start := mul_le_mul_of_nonneg_right K.two_gain_source hs
        have scalar : 2 * K.gain * S.card - K.c₁ * D.exc.card ≤
            K.c₁ * ((D.off.card : ℝ) - D.exc.card) +
            K.weight * (K.c₂ * S.card - K.C * D.off.card) := by linarith only [cost, start]
        have fit0 : 0 ≤ ∑ p ∈ S \ D.off, ∑ g ∈ T, N p g :=
          sum_nonneg fun p hp => sum_nonneg (D.nonneg p (mem_sdiff.mp hp).1)
        have takeFit := (mul_le_mul_of_nonneg_left (H.fit_sum D.off_sub) K.weight_pos.le).trans
          (mul_le_of_le_one_left fit0 K.weight_le_one)
        rw [← sum_sdiff (f := fun p => ∑ g ∈ T, N p g) D.off_sub]
        calc
          _ ≤ _ := mul_le_mul_of_nonneg_right scalar hv
          _ = K.weight * ((K.c₂ * S.card - K.C * D.off.card) * v) +
              (K.c₁ * ((D.off.card : ℝ) - D.exc.card)) * v := by ring
          _ ≤ _ := add_le_add takeFit off

end Erdos970.F185
