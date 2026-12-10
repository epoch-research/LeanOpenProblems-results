import Submission.ReserveSampling

/-! Counting the bad events by the cardinality of their indexing vertex set. -/

namespace EG.ReserveSampling
open Finset

/-- If the bad probability for a nonempty `u`-set is at most `(n q)⁻ᵘ`,
there are at most `nᵘ` terms in that grade. Each of the at most `n` nonzero
grades therefore contributes at most `q⁻¹`. -/
theorem graded_union {α β : Type*} {E : Finset α} {p : ℝ} (hp : 0 ≤ p) (h1 : p ≤ 1)
    (T : Finset β) {n : ℕ} (hT : T.card ≤ n) (hn : 0 < n) {q : ℝ} (hq : 1 ≤ q)
    (B : Finset β → Finset α → Prop) (hzero : mass E p (B ∅) = 0)
    (hbad : ∀ X ⊆ T, 0 < X.card → mass E p (B X) ≤ (((n:ℝ)*q)⁻¹)^X.card) :
    mass E p (fun J => ∃ X ∈ T.powerset, B X J) ≤ n * q⁻¹ := by
  classical
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hq' := zero_lt_one.trans_le hq
  apply (mass_exists_le hp h1 T.powerset B).trans
  rw [sum_powerset, sum_range_succ', powersetCard_zero, sum_singleton, hzero, add_zero]
  have grade (k : ℕ) : ∑ X ∈ powersetCard (k+1) T, mass E p (B X) ≤ q⁻¹ := by
    have count : (T.card.choose (k+1) : ℝ) ≤ (n:ℝ)^(k+1) := by
      exact_mod_cast (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left hT _)
    calc
      _ ≤ ∑ _X ∈ powersetCard (k+1) T, (((n:ℝ)*q)⁻¹)^(k+1) := by
        refine sum_le_sum fun X hX => ?_
        obtain ⟨hs, hc⟩ := mem_powersetCard.mp hX
        simpa only [hc] using hbad X hs (by omega)
      _ = (T.card.choose (k+1) : ℝ) * (((n:ℝ)*q)⁻¹)^(k+1) := by simp
      _ ≤ (n:ℝ)^(k+1) * (((n:ℝ)*q)⁻¹)^(k+1) :=
        mul_le_mul_of_nonneg_right count (by positivity)
      _ = (q⁻¹)^(k+1) := by rw [← mul_pow]; congr 1; field_simp
      _ ≤ q⁻¹ := by
        simpa only [pow_one] using pow_le_pow_of_le_one (inv_nonneg.mpr hq'.le)
          (inv_le_one_of_one_le₀ hq) (by omega : 1 ≤ k+1)
  calc
    _ ≤ ∑ _k ∈ range T.card, q⁻¹ := sum_le_sum fun k _ => grade k
    _ = (T.card:ℝ)*q⁻¹ := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hT) (inv_nonneg.mpr hq'.le)

end EG.ReserveSampling
