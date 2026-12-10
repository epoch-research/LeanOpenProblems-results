import Submission.OddCompose
import Submission.OddGadget

/-! Iteration of the odd-cycle construction with diminishing determinant-to-tag ratio. -/
namespace OddAmp
open Matrix Finset Filter
open scoped Topology

private lemma free_reindex {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (e : ι ≃ κ) {M : Matrix ι ι ℚ} {b : ι} (h : Free M b) :
    Free (reindex e e M) (e b) := by
  intro z hb hs
  have he : z ∘ e = 0 := by
    apply h _ hb
    intro i
    have hh := hs (e i)
    rw [reindex_apply, submatrix_mulVec_equiv] at hh
    simpa [Function.comp_def] using hh
  ext j
  simpa [Function.comp_def] using congrFun he (e.symm j)

private lemma cols_reindex {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (e : ι ≃ κ) {M : Matrix ι ι ℚ} {b : ι} {W : ℚ} (h : Cols M b W) :
    Cols (reindex e e M) (e b) W := by
  intro j
  change (∑ i, M (e.symm i) (e.symm j)) = _
  rw [e.symm.sum_comp (fun i => M i (e.symm j)), h]
  simp [Equiv.symm_apply_eq]

private lemma arity (m : ℕ) : ∃ h, (1+(1/2:ℚ)^(2*h+1))^m ≤ 4/3 := by
  have u := (tendsto_pow_atTop_nhds_zero_of_lt_one (show 0 ≤ (1/4:ℚ) by norm_num) (by norm_num)).mul_const (1/2:ℚ)
  have v := (u.const_add 1).pow m
  have v' : Tendsto (fun h : ℕ => (1+(1/2:ℚ)^(2*h+1))^m) atTop (𝓝 1) := by
    simpa only [pow_succ, pow_mul, show (1/2:ℚ)^2=1/4 by norm_num, zero_mul, add_zero, one_pow] using v
  obtain ⟨h, hh⟩ := (v'.eventually_lt_const (show (1:ℚ) < 4/3 by norm_num)).exists
  exact ⟨h,le_of_lt hh⟩

private lemma iterate (k : ℕ) :
    ∃ (d : ℕ) (M : Matrix (Fin (d+1)) (Fin (d+1)) ℚ) (b : Fin (d+1)) (W : ℚ),
      Free M b ∧ Cols M b W ∧ 0<W ∧ M.det ≠ 0 ∧ |M.det| / W ≤ (8/9:ℚ)^k := by
  classical
  induction k with
  | zero =>
    refine ⟨0, 1, 0, 1, ?_, ?_, by norm_num, by simp, by simp⟩
    · intro z hz _
      ext i
      simpa [Fin.eq_zero i] using hz
    · intro j
      rw [Fin.eq_zero j]
      simp [one_apply]
  | succ k ih =>
    obtain ⟨d,C,b,W,hF,hC,hW,hD,hsmall⟩ := ih
    obtain ⟨h,har⟩ := arity (d+1)
    obtain ⟨D,hdec,hcols,hdet⟩ := blockExists h
    obtain ⟨M,hf,hcol,hm⟩ := compose C b W hF hC D 0 (3/2) hdec hcols
    let n := (d+1)*(2*h+1)
    have hn : 0 < n := Nat.mul_pos (by omega) (by omega)
    let e : Fin (d+1) × Fin (2*h+1) ≃ Fin ((n-1)+1) :=
      Fintype.equivFinOfCardEq (by rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]; change n = _; omega)
    rw [hdet, Fintype.card_fin] at hm
    have hpos : 0 < |M.det| := by rw [hm]; exact mul_pos (abs_pos.mpr hD) (by positivity)
    refine ⟨n-1,reindex e e M,e (b,0),W*(3/2),free_reindex e hf,cols_reindex e hcol, by positivity, ?_, ?_⟩
    · rw [det_reindex_self]; exact abs_pos.mp hpos
    rw [det_reindex_self, hm, mul_div_mul_comm, pow_succ (8/9:ℚ) k]
    have hfac : (1 + (1/2:ℚ)^(2*h+1))^(d+1) / (3/2) ≤ 8/9 :=
      (div_le_iff₀ (by norm_num)).mpr (by linarith)
    exact mul_le_mul hsmall hfac
      (by positivity) (by positivity)

theorem small_square (C₀ : ℝ) (hC : 0 < C₀) :
    ∃ (d : ℕ) (C : Matrix (Fin (d+1)) (Fin (d+1)) ℚ) (b : Fin (d+1)) (W : ℚ),
      Free C b ∧ Cols C b W ∧ 0<W ∧ C.det ≠ 0 ∧ |(C.det:ℝ)| / (W:ℝ) < C₀ := by
  obtain ⟨k,hk⟩ : ∃ k : ℕ, (8/9:ℝ)^k < C₀ := exists_pow_lt_of_lt_one hC (by norm_num)
  obtain ⟨d,C,b,W,hF,hcols,hW,hD,hs⟩ := iterate k
  refine ⟨d,C,b,W,hF,hcols,hW,hD, lt_of_le_of_lt ?_ hk⟩
  have ht := (Rat.cast_le (K:=ℝ)).mpr hs
  push_cast at ht
  push_cast
  exact ht

end OddAmp
