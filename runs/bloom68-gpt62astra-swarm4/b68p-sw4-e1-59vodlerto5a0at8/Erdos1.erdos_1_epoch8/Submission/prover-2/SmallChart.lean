import Submission.OddFilter
import Submission.FilterLattice

/-! # Arbitrarily small admissible lattices in the all-ones cube section

Iterate odd-cycle replacements and delete the distinguished column. All bounds on
minors use the coordinate-deletion determinant, not Euclidean surface covolume.
-/

namespace Erdos1

open Matrix Filter
open scoped Topology

/-- State before removing the distinguished column. -/
private structure ChartStage (r : ℚ) where
  ι : Type
  [fin : Fintype ι]
  [de : DecidableEq ι]
  B : Matrix ι ι ℚ
  d : ι
  H : ℚ
  adm : CubeAdmissible B
  col : LatticeColumnSums B d H
  hH : 0 < H
  pos : 0 < |B.det|
  bound : |B.det| ≤ r * H

attribute [local instance] ChartStage.fin ChartStage.de

private theorem chart_base : Nonempty (ChartStage 1) := by
  refine ⟨{ ι := Fin 1, B := 1, d := 0, H := 1, adm := ?_, col := ?_,
            hH := by norm_num, pos := by simp, bound := by simp }⟩
  · intro z hz; funext i
    have hi : |(z i : ℚ)| < 1 := by simpa using hz i
    have hl : -1 < z i := by exact_mod_cast (abs_lt.mp hi).1
    have hr : z i < 1 := by exact_mod_cast (abs_lt.mp hi).2
    change z i = 0; omega
  · intro j; fin_cases j; simp [Matrix.one_apply]

private theorem filter_pow_small (N : ℕ) :
    ∃ k : ℕ, (1 + (1/2 : ℚ) ^ (2*k+1)) ^ N < 9/8 := by
  have hq : Tendsto (fun k : ℕ => (((1/2 : ℚ)^2)^k)) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hlim : Tendsto (fun k : ℕ => (1 + (1/2 : ℚ)^(2*k+1))^N) atTop (𝓝 1) := by
    simpa only [pow_succ (1/2 : ℚ) (2*_ ), pow_mul, zero_mul, add_zero, one_pow]
      using ((hq.mul_const (1/2 : ℚ)).const_add 1).pow N
  exact ((tendsto_order.mp hlim).2 (9/8) (by norm_num)).exists

private theorem chart_step {r : ℚ} (S : ChartStage r) : Nonempty (ChartStage (r*(3/4))) := by
  obtain ⟨k, hk⟩ := filter_pow_small (Fintype.card S.ι)
  obtain ⟨ha, hc, hH, hd⟩ :=
    filterLattice_compose S.B (oddCyc k) S.d S.adm S.col S.hH (oddCyc_col_sum k)
      (by norm_num) (oddCyc_det k) (by positivity) (oddCyc_filter k)
  refine ⟨{ ι := S.ι × Fin (2*k+1), B := _, d := _, H := _, adm := ha, col := hc,
            hH := hH, pos := ?_, bound := ?_ }⟩
  · rw [hd]; exact mul_pos S.pos (by positivity)
  · rw [hd]
    calc
      _ ≤ |S.B.det| * (9/8) := mul_le_mul_of_nonneg_left hk.le (abs_nonneg _)
      _ ≤ (r*S.H)*(9/8) := mul_le_mul_of_nonneg_right S.bound (by norm_num)
      _ = _ := by ring

private theorem chart_stages (k : ℕ) : Nonempty (ChartStage ((3/4 : ℚ)^k)) := by
  induction k with
  | zero => simpa using chart_base
  | succ k ih => obtain ⟨S⟩ := ih; simpa only [pow_succ] using chart_step S

private theorem chart_reindex {ι κ : Type} [Fintype ι] [Fintype κ]
    (B : Matrix ι ι ℚ) (e : ι ≃ κ) (h : CubeAdmissible B) :
    CubeAdmissible (Matrix.reindex e e B) := by
  intro z hz
  have h0 := h (fun j => z (e j)) (fun i => by
    have hh := hz (e i)
    unfold Matrix.mulVec dotProduct at *
    rw [← e.sum_comp] at hh
    simpa only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply] using hh)
  funext j; simpa using congrFun h0 (e.symm j)

private theorem chart_drop_cube {d : ℕ} (M : Matrix (Fin (d+1)) (Fin (d+1)) ℚ)
    (h : CubeAdmissible M) : CubeAdmissible (M.submatrix id Fin.castSucc) := by
  intro z hz
  let w : Fin (d+1) → ℤ := Fin.snoc (α := fun _ => ℤ) z 0
  have hw := h w (fun i => by
    change |∑ j, M i j * (w j : ℚ)| < 1
    rw [Fin.sum_univ_castSucc]
    simpa [w, Fin.snoc_castSucc, Fin.snoc_last, Matrix.mulVec, dotProduct] using hz i)
  funext j; simpa [w, Fin.snoc_castSucc] using congrFun hw j.castSucc

/-- For every positive target there is a rational cube-admissible lattice basis in
an all-ones hyperplane with strictly positive, arbitrarily small chart determinant. -/
theorem small_chart {e : ℚ} (he : 0 < e) :
    ∃ (d : ℕ) (F : Matrix (Fin (d+1)) (Fin d) ℚ),
      (∀ z : Fin d → ℤ, (∀ i, |(F *ᵥ (fun j => (z j : ℚ))) i| < 1) → z = 0) ∧
      (∀ j, ∑ i, F i j = 0) ∧ (F.submatrix Fin.castSucc id).det ≠ 0 ∧
      |(F.submatrix Fin.castSucc id).det| < e := by
  classical
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one he (by norm_num : (3/4 : ℚ) < 1)
  obtain ⟨S⟩ := chart_stages k
  let d := Fintype.card S.ι - 1
  have hp : 0 < Fintype.card S.ι := Fintype.card_pos_iff.mpr ⟨S.d⟩
  have hn : Fintype.card S.ι = d+1 := by dsimp [d]; omega
  let e₀ : S.ι ≃ Fin (d+1) := Fintype.equivFinOfCardEq hn
  let p := e₀.trans (Equiv.swap (e₀ S.d) (Fin.last d))
  have hp' : p S.d = Fin.last d := by simp [p]
  let M := (Matrix.reindex p p) S.B
  have hcol (j) : ∑ i, M i j = if j = Fin.last d then S.H else 0 := by
    have h1 := p.symm.sum_comp (fun i => S.B i (p.symm j))
    simpa [M, Matrix.reindex_apply, Equiv.symm_apply_eq, hp'] using h1.trans (S.col (p.symm j))
  let F := M.submatrix id Fin.castSucc
  have hdet := Matrix.det_eq_sum_column_mul_submatrix_succAbove_succAbove_det
    M (Fin.last d) (Fin.last d) (fun j hj => by simp [hcol, hj])
  rw [hcol, if_pos rfl] at hdet
  have hv : |S.B.det| = S.H * |(F.submatrix Fin.castSucc id).det| := by
    simpa [M, F, Matrix.det_reindex_self, abs_mul, abs_of_pos S.hH, abs_pow,
      Matrix.submatrix_submatrix] using congrArg abs hdet
  refine ⟨d, F, chart_drop_cube M (chart_reindex _ p S.adm), ?_, ?_, ?_⟩
  · intro j; change ∑ i, M i j.castSucc = 0; simp [hcol]
  · intro h; have hb := S.pos; rw [hv, h] at hb; simp at hb
  · have hb := S.bound; rw [hv] at hb
    calc
      _ ≤ (3/4 : ℚ)^k := by
        apply (le_of_mul_le_mul_left (a := S.H) _ S.hH); simpa [mul_comm] using hb
      _ < _ := hk

/-- The maximal minors are all small simultaneously. Strictness at the lower boundary
is as in cube packing: a vector with one coordinate exactly one is allowed. -/
theorem small_all_minors {e : ℚ} (he : 0 < e) :
    ∃ (d : ℕ) (F : Matrix (Fin (d+1)) (Fin d) ℚ),
      (∀ z : Fin d → ℤ, z ≠ 0 → ∃ i, 1 ≤ |(F *ᵥ (fun j => (z j : ℚ))) i|) ∧
      (∀ j, ∑ i, F i j = 0) ∧
      ∀ i : Fin (d+1), 0 < |(F.submatrix i.succAbove id).det| ∧ |(F.submatrix i.succAbove id).det| < e := by
  obtain ⟨d,F,had,hcol,hn,hh⟩ := small_chart he
  refine ⟨d,F,?_,hcol,?_⟩
  · intro z hz; by_contra! hs; exact hz (had z hs)
  · intro i
    have hz : ∑ k, F k = 0 := by
      funext j
      change (∑ k : Fin (d+1), fun t : Fin d => F k t) j = 0
      rw [Finset.sum_apply]; exact hcol j
    have h := congrArg abs (Matrix.submatrix_succAbove_det_eq_negOnePow_submatrix_succAbove_det
      F hz i (Fin.last d))
    have hc : |(F.submatrix i.succAbove id).det| = |(F.submatrix Fin.castSucc id).det| := by
      rcases Int.units_eq_one_or (Int.negOnePow ((i.val : ℤ) - d)) with hu | hu <;>
        simpa [hu] using h
    rw [hc]; exact ⟨abs_pos.mpr hn,hh⟩

end Erdos1
