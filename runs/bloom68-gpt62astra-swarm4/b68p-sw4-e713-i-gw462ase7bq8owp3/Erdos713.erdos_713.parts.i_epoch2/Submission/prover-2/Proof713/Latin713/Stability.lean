import Submission.Proof713.Latin713.Rows
import Submission.Proof713.Latin713.Closure
import Submission.Proof713.Latin713.Group

/-! A fixed quantitative partial Latin order-rigidity theorem. -/
open Finset
namespace Erdos713.Latin
open scoped Classical

variable {X : Type*} [Fintype X]

def Table.holes (T : Table X) : ℕ := ∑ i, (Fintype.card X - (T.dom i).card)

lemma Table.card_sub_holes (T : Table X) :
    T.holes + ∑ i, (T.dom i).card = (Fintype.card X)^2 := by
  rw [Table.holes, ← sum_add_distrib]; simp [Nat.sub_add_cancel (card_le_univ _), sq]

/-- A Latin intercalate partial square with at most 10^-40 of its cells missing
has side length within 10/9 (multiplicatively) of a power of two. -/
theorem table_order_near_power [Nonempty X] (T : Table X)
    (hholes : 10^40 * T.holes ≤ (Fintype.card X)^2) :
    ∃ k : ℕ, 9 * Fintype.card X ≤ 10 * 2^k ∧ 9 * 2^k ≤ 10 * Fintype.card X := by
  classical
  let θ : ℝ := 1 / 10^16
  have hh : (∑ i, ((Fintype.card X - (T.dom i).card : ℕ) : ℝ)) ≤
      (θ/100)^2 * (Fintype.card X : ℝ)^2 := by
    rw [← Nat.cast_sum]
    change (T.holes : ℝ) ≤ _
    have hr : (10:ℝ)^40 * T.holes ≤ (Fintype.card X : ℝ)^2 := by exact_mod_cast hholes
    norm_num [θ] at hr ⊢
    linarith [show (0 : ℝ) ≤ T.holes by positivity]
  obtain ⟨R⟩ := table_to_rows T (show 0<θ by norm_num [θ]) (show θ≤1/1000 by norm_num [θ]) hh
  have hn : 0 < (Fintype.card X : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hs := R.size_lo; dsimp [θ] at hs
  have hsp : (0:ℝ)<R.S.card := lt_of_lt_of_le (mul_pos (by norm_num) hn) hs
  obtain ⟨k, hL, hU⟩ := row_group_order R.S (Finset.card_pos.mp (Nat.cast_pos.mp hsp))
    (fun p hp q hq h => le_trans (by norm_num [θ]) (row_sep R p hp q hq h))
    (fun p hp => (R.invol p hp).trans (by norm_num [θ]))
    (fun p hp q hq => (R.commute p hp q hq).trans (by norm_num [θ]))
    (row_matching_full R (by norm_num [θ]) (by norm_num [θ]))
  refine ⟨k, ?_, hU.trans (Nat.mul_le_mul_left _ R.size_hi)⟩
  have hL' : (R.S.card : ℝ) ≤ (2:ℝ)^k := by exact_mod_cast hL
  exact_mod_cast (show (9:ℝ) * Fintype.card X ≤ 10 * (2:ℝ)^k by linarith)

/-- This multiplicative interval avoids every side length allowed by the theorem. -/
theorem no_table_at_midpoint [Nonempty X] {b : ℕ} (T : Table X)
    (hholes : 10^40 * T.holes ≤ (Fintype.card X)^2)
    (hlo : 6*2^b ≤ 5*Fintype.card X) (hhi : 5*Fintype.card X ≤ 8*2^b) : False := by
  obtain ⟨k, h1, h2⟩ := table_order_near_power T hholes
  have hb : 0 < (2:ℕ)^b := by positivity
  by_cases hk : k ≤ b
  · have hkb : (2:ℕ)^k ≤ 2^b := Nat.pow_le_pow_right (by decide) hk
    omega
  · have hbk : (2:ℕ)^(b+1) ≤ 2^k := Nat.pow_le_pow_right (by decide) (by omega)
    rw [pow_succ] at hbk
    omega

end Erdos713.Latin
