import Submission.Rigidity713.Dense
import Submission.Rigidity713.Rows
import Submission.Rigidity713.Latin
import Submission.Rigidity713.Round
import Submission.Rigidity713.Binary

/-! # Dyadic rigidity and the off-peak deficit -/

open SimpleGraph Finset Fintype
open scoped Classical

namespace Rigidity713

theorem close_power_of_dense {n : ℕ} {G : SimpleGraph (Fin n)}
    (hf : B.Free G) (hl : Linear G) (hn : 10^120 ≤ n)
    (he : ((10:ℝ)^120 - 1) * n * Real.sqrt n ≤ (10:ℝ)^120 * 2 * G.edgeFinset.card) :
    ∃ j : ℕ, 9 * Real.sqrt n ≤ 10 * (2:ℝ)^j ∧ 9 * (2:ℝ)^j ≤ 10 * Real.sqrt n := by
  obtain ⟨q, D, hq, hqr, hrq, hT⟩ := dense_chart G hl hn he
  obtain ⟨f, p, hfP, hh⟩ := chart_nearLatin D hl hf
  obtain ⟨g, S, e, hRound, hsmall⟩ := nearLatin_round hfP
    (by simpa only [Fintype.card_fin, hh] using (Nat.le_div_iff_mul_le (by decide)).2
          (by simpa only [Nat.mul_comm (q^2 - D.T.card)] using hT : (q^2 - D.T.card)*10^18 ≤ q^2))
    (by simpa only [Fintype.card_fin] using hq)
  obtain ⟨j, h1, h2⟩ := round_power hRound hsmall
  simp only [Fintype.card_fin] at hsmall h1 h2
  have he' : (1000:ℝ)*e ≤ q := by exact_mod_cast hsmall.le
  have h1' : (q : ℝ) ≤ 2^j + e := by exact_mod_cast h1
  have h2' : (2:ℝ)^j ≤ q + 10*e := by exact_mod_cast h2
  exact ⟨j, by linarith only [he', h1', hrq, Nat.cast_nonneg (α := ℝ) q],
    by linarith only [he', h2', hqr, Nat.cast_nonneg (α := ℝ) q]⟩

theorem dip_graph {k n : ℕ} (hnk : n = 2*(2^k)^2) (hn : 10^120 ≤ n)
    (G : SimpleGraph (Fin n)) (hf : B.Free G) (hl : Linear G) :
    (10:ℝ)^120 * 2 * G.edgeFinset.card < ((10:ℝ)^120 - 1) * n * Real.sqrt n := by
  by_contra! h
  obtain ⟨j,hlo,hhi⟩ := close_power_of_dense hf hl hn h
  have hn' : (n : ℝ) = 2 * ((2:ℝ)^k)^2 := by exact_mod_cast hnk
  rw [hn', Real.sqrt_mul (by norm_num), Real.sqrt_sq (by positivity)] at hlo hhi
  have sqlo : (1.4 : ℝ) ≤ √2 := Real.le_sqrt_of_sq_le (by norm_num)
  have sqhi : √(2:ℝ) ≤ 1.5 := Real.sqrt_le_iff.mpr (by norm_num)
  have hh₁ := mul_le_mul_of_nonneg_right sqlo (show 0 ≤ (2:ℝ)^k by positivity)
  have hh₂ := mul_le_mul_of_nonneg_right sqhi (show 0 ≤ (2:ℝ)^k by positivity)
  have hpos : 0 < (2:ℝ)^k := by positivity
  rcases le_or_gt j k with hj | hj
  · have hle : (2:ℝ)^j ≤ 2^k := pow_le_pow_right₀ (by norm_num) hj
    linarith only [hlo, hh₁, hpos, hle]
  · have hge : (2:ℝ)^(k+1) ≤ 2^j := pow_le_pow_right₀ (by norm_num) hj
    rw [pow_succ] at hge
    linarith only [hhi, hh₂, hpos, hge]

theorem dip_linEx (k : ℕ) (hn : 10^120 ≤ 2*(2^k)^2) :
    (10:ℝ)^120 * 2 * (linEx (2*(2^k)^2) : ℝ) <
      ((10:ℝ)^120 - 1) * (2*(2^k)^2:ℕ) * Real.sqrt (2*(2^k)^2:ℕ) := by
  let n := 2*(2^k)^2
  let SS := univ.filter (fun G : SimpleGraph (Fin n) => B.Free G ∧ Linear G)
  by_cases h : SS.Nonempty
  · obtain ⟨G,hm,he⟩ := exists_mem_eq_sup SS h (fun G => G.edgeFinset.card)
    have hG : B.Free G ∧ Linear G := (mem_filter.mp hm).2
    change linEx n = _ at he
    change _ * 2 * (linEx n : ℝ) < _ * n * Real.sqrt n
    rw [he]
    exact dip_graph rfl hn G hG.1 hG.2
  · have he : linEx n = 0 := by
      change SS.sup _ = _
      simp [not_nonempty_iff_eq_empty.mp h]
    have hn' : 0 < (n : ℝ) := by dsimp [n]; positivity
    change _ * 2 * (linEx n : ℝ) < _ * n * Real.sqrt n
    rw [he, Nat.cast_zero, mul_zero]
    exact mul_pos (mul_pos (by norm_num) hn') (Real.sqrt_pos.2 hn')
end Rigidity713
