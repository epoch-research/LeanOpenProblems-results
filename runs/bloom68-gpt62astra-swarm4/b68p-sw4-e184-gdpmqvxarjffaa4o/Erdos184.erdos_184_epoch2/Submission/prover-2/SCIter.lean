import Submission.SCBase
import Submission.SCBounds

/-! # Iterating the cover exponent bound -/

namespace EG.SC

variable {V : Type*} [DecidableEq V]

private theorem budget_six : Budget V 6 := by
  refine ⟨16, by norm_num, ?_⟩
  intro E Y _ hc
  rw [show (1 + 6 : ℝ) = ((7 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  exact_mod_cast cover_polynomial E Y hc

private theorem budget_mono {e f : ℝ} (hef : e ≤ f) (hb : Budget V e) : Budget V f := by
  obtain ⟨A, hA, hbound⟩ := hb
  refine ⟨A, hA, ?_⟩
  intro E Y hs hc
  by_cases hY : Y.card = 0
  · -- An empty cover forces `E = ∅`, so its cost is zero.
    have hE : E = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro p hp
      obtain ⟨y, hy, _⟩ := hc p hp
      simp [Finset.card_eq_zero.mp hY] at hy
    have hz : cost E = 0 := Nat.le_zero.mp ((cost_le_card E).trans_eq (by simp [hE]))
    rw [hz, Nat.cast_zero]
    positivity
  · have ht : (1 : ℝ) ≤ Y.card := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hY
    exact (hbound E Y hs hc).trans (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (Real.rpow_le_rpow_of_exponent_le ht (add_le_add le_rfl hef))) hA)

/-- A fixed multiplicative improvement of the excess cover exponent gives a budget
for every positive excess. -/
theorem iterate_budget {a : ℝ} (ha : 0 < a) (ha1 : a < 1)
    (hstep : ∀ e : ℝ, 0 ≤ e → Budget V e → Budget V (a * e))
    (δ : ℝ) (hδ : 0 < δ) : Budget V δ := by
  have hiter (k : ℕ) : Budget V (6 * a ^ k) := by
    induction k with
    | zero => simpa using (budget_six (V := V))
    | succ k ih =>
      simpa only [pow_succ, mul_comm, mul_left_comm, mul_assoc] using
        hstep (6 * a ^ k) (by positivity) ih
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (show 0 < δ / 6 by positivity) ha1
  exact budget_mono (by linarith : 6 * a ^ k ≤ δ) (hiter k)

/-- If both the support and the cover-power term fit in `n`, a single natural
coefficient bounds the cost by a multiple of `n`, even when `n = 0`. -/
theorem small_cover_nat {δ : ℝ} (hb : Budget V δ) :
    ∃ D : ℕ, ∀ (E : Finset (Sym2 V)) (Y : Finset V) (n : ℕ), simple E → cover E Y →
      (verts E).card ≤ n → (Y.card : ℝ) ^ (1 + δ) ≤ n → cost E ≤ D * n := by
  obtain ⟨A, hA, hbound⟩ := hb
  refine ⟨⌈2 * A⌉₊, ?_⟩
  intro E Y n hs hc hv hY
  have h : (cost E : ℝ) ≤ (⌈2 * A⌉₊ : ℝ) * n := calc
    _ ≤ _ := hbound E Y hs hc
    _ ≤ A * ((n : ℝ) + n) :=
      mul_le_mul_of_nonneg_left (add_le_add (by exact_mod_cast hv) hY) hA
    _ = (2 * A) * n := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.le_ceil (2 * A)) (Nat.cast_nonneg n)
  exact_mod_cast h

end EG.SC
