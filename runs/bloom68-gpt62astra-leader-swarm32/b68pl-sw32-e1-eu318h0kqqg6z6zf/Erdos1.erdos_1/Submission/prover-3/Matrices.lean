import Submission.GateBlock
import Submission.BlockCalc
import Submission.BlockDet
import Submission.Asymptotic
import Submission.MatrixReindex

/-! # Iterated cycles with bounded determinant and unbounded column sum -/

namespace Erdos1Construction

open scoped BigOperators
open Matrix

/-- The output of `k` levels of the construction, with determinant at most `1+ε`. -/
private structure Stage (k : ℕ) (ε : ℚ) where
  I : Type
  [fi : Fintype I]
  [de : DecidableEq I]
  h : I
  B : Matrix I I ℚ
  gate : Gate B h
  col : ColSum B (1 + (k : ℚ)/2)
  lower : 0 < B.det
  upper : B.det ≤ 1 + ε
  dimension : 0 < k → 2 ≤ Fintype.card I

/-- At fixed depth the determinant can be kept arbitrarily close to one: pick
an outer cycle length, and only then request the inner determinant tolerance. -/
private theorem build_stage (k : ℕ) (ε : ℚ) (hε : 0 < ε) : Nonempty (Stage k ε) := by
  induction k generalizing ε with
  | zero =>
    exact ⟨{ I := Fin 1, h := 0, B := 1, gate := baseGate,
             col := by intro j; fin_cases j; norm_num [Matrix.one_apply],
             lower := by simp,
             upper := by simpa using hε.le,
             dimension := by omega }⟩
  | succ k ih =>
    have hs : 1 ≤ 1 + (k : ℚ)/2 := by
      have hk : 0 ≤ (k : ℚ) := by positivity
      linarith
    obtain ⟨p, η, hp, hη, hctrl⟩ := block_control (1+(k:ℚ)/2) ε hs hε
    obtain ⟨w⟩ := ih η hη
    let instF := w.fi
    let instD := w.de
    have hnew := hctrl w.B.det w.lower w.upper
    have hdet := det_block (h := w.h) hp w.col w.lower.ne' (lt_of_lt_of_le zero_lt_one hs).ne'
    rw [← hdet] at hnew
    refine ⟨{ I := Cycle p × w.I, h := (Fin.last (2*p),w.h), B := block p w.B w.h,
              gate := gate_block hp w.gate,
              col := ?_, lower := hnew.1, upper := hnew.2, dimension := ?_ }⟩
    · convert colSum_block (p := p) (h := w.h) w.col using 1; push_cast; ring
    · intro _
      simp only [Fintype.card_prod, Fintype.card_fin]
      have hdim : 0 < Fintype.card w.I := Fintype.card_pos_iff.mpr ⟨w.h⟩
      change 2 ≤ (2*p+1) * Fintype.card w.I
      nlinarith

/-- Square matrices with the short-vector avoidance property, arbitrarily large
common column sum, and determinant in `(0,2]`. The dimension can be taken ≥ 2. -/
theorem exists_matrix_pos (K : ℕ) :
    ∃ (d : ℕ) (B : Matrix (Fin (d+1)) (Fin (d+1)) ℚ) (s : ℚ),
      0 < d ∧ Safe B ∧ ColSum B s ∧ K < s ∧ 0 < B.det ∧ B.det ≤ 2 := by
  obtain ⟨w⟩ := build_stage (2*K+2) 1 zero_lt_one
  let instF := w.fi
  let instD := w.de
  have hdim := w.dimension (by omega)
  let d := Fintype.card w.I - 1
  have hd : 0 < d := by dsimp [d]; omega
  let e : w.I ≃ Fin (d+1) := Fintype.equivFinOfCardEq (by dsimp [d]; omega)
  refine ⟨d, w.B.reindex e e, _, hd, safe_reindex e w.gate.1, colSum_reindex e w.col, ?_, ?_, ?_⟩
  · push_cast
    linarith
  · simpa only [Matrix.det_reindex_self] using w.lower
  · rw [Matrix.det_reindex_self]
    simpa only [one_add_one_eq_two] using w.upper

/-- The large-column-sum matrix existence theorem. -/
theorem exists_matrix (K : ℕ) :
    ∃ (d : ℕ) (B : Matrix (Fin (d+1)) (Fin (d+1)) ℚ) (s : ℚ),
      Safe B ∧ ColSum B s ∧ K < s ∧ 0 < B.det ∧ B.det ≤ 2 := by
  obtain ⟨d, B, s, _, h⟩ := exists_matrix_pos K
  exact ⟨d, B, s, h⟩

end Erdos1Construction
