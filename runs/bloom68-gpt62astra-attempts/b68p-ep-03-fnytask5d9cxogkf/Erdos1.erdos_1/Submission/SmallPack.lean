import Submission.OddMatrix
import Submission.Substitute

/-! Iteration of the odd-block substitution. The dimension at each step can
be chosen after fixing that of the previous pack. -/
namespace DSS

open Matrix Filter Topology

private def relabel {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (P : Pack ι) (e : ι ≃ κ) : Pack κ where
  M := P.M.submatrix e.symm e.symm
  p := e P.p
  mass := P.mass
  mass_pos := P.mass_pos
  det_ne := by rw [det_submatrix_equiv_self]; exact P.det_ne
  charge := by
    intro x
    simp only [submatrix_mulVec_equiv, Equiv.symm_symm, Function.comp_apply, e.symm.sum_comp]
    exact P.charge (x ∘ e)
  guard := by
    intro z hz hs
    have h := P.guard (z ∘ e) hz (fun i => by
      simpa only [submatrix_mulVec_equiv, Equiv.symm_symm, Function.comp_def,
        Equiv.symm_apply_apply] using hs (e i))
    funext i
    simpa using congrFun h (e.symm i)

private theorem normalizePack {ι : Type} [Fintype ι] [DecidableEq ι] (P : Pack ι) :
    ∃ (n : ℕ) (Q : Pack (Fin (n+1))), Q.p = Fin.last n ∧ Q.cost = P.cost := by
  have hpos : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨P.p⟩
  let n := Fintype.card ι - 1
  let e : ι ≃ Fin (n+1) := Fintype.equivFinOfCardEq (by dsimp [n]; omega)
  let f := e.trans (Equiv.swap (e P.p) (Fin.last n))
  refine ⟨n, relabel P f, Equiv.swap_apply_left .., ?_⟩
  simp only [Pack.cost, relabel, det_submatrix_equiv_self]

/-- While mass grows by `3/2`, the determinant inflation can be made less
than `9/8` by choosing the length of the odd cycle after the dimension. -/
private theorem shrink {ι : Type} [Fintype ι] [DecidableEq ι] (P : Pack ι) :
    ∃ (n : ℕ) (Q : Pack (Fin (n+1))), Q.p = Fin.last n ∧ Q.cost ≤ (3/4 : ℚ) * P.cost := by
  have hdec : Tendsto (fun k : ℕ => ((1/2 : ℚ)^2)^k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hlim : Tendsto (fun k : ℕ => (1 + (1/2 : ℚ)^(2*k+1))^Fintype.card ι) atTop (𝓝 1) := by
    simpa only [pow_succ, pow_mul, zero_mul, add_zero, one_pow] using
      (((hdec.mul_const (1/2 : ℚ)).const_add 1).pow (Fintype.card ι))
  obtain ⟨k, hk, hk'⟩ := ((eventually_gt_atTop (0 : ℕ)).and
    (hlim.eventually_lt_const (show (1 : ℚ) < 9/8 by norm_num))).exists
  obtain ⟨T, hd, ht, hg⟩ := odd_matrix k hk
  have hp : 0 < T.det := by rw [hd]; positivity
  obtain ⟨S, hS⟩ := substitute P (2*k) T hp ht hg
  obtain ⟨n, Q, hQp, hQ⟩ := normalizePack S
  refine ⟨n, Q, hQp, ?_⟩
  rw [hQ, hS, hd]
  exact mul_le_mul_of_nonneg_right (by linarith only [hk']) P.cost_pos.le

private def seed : Pack (Fin 1) where
  M := 1
  p := 0
  mass := 1
  mass_pos := zero_lt_one
  det_ne := by simp
  charge := by simp
  guard := by intro z h _; funext i; fin_cases i; exact h

private theorem iterate (l : ℕ) : ∃ (n : ℕ) (P : Pack (Fin (n+1))),
    P.p = Fin.last n ∧ P.cost ≤ (3/4 : ℚ)^l := by
  induction l with
  | zero => exact ⟨0, seed, rfl, by simp [Pack.cost, seed]⟩
  | succ l ih =>
    obtain ⟨_, P, _, hP⟩ := ih
    obtain ⟨n, Q, hp, hQ⟩ := shrink P
    refine ⟨n, Q, hp, hQ.trans ?_⟩
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_left hP (by norm_num)

/-- Augmented bases of arbitrarily small cost. -/
theorem small_pack (ε : ℝ) (hε : 0 < ε) : ∃ (n : ℕ) (P : Pack (Fin (n+1))),
    P.p = Fin.last n ∧ (P.cost : ℝ) < ε := by
  obtain ⟨l, hl⟩ : ∃ l : ℕ, (3/4 : ℝ)^l < ε := exists_pow_lt_of_lt_one hε (by norm_num)
  obtain ⟨n, P, hp, hP⟩ := iterate l
  have hR : (P.cost : ℝ) ≤ (((3/4 : ℚ)^l : ℚ) : ℝ) := Rat.cast_le.mpr hP
  exact ⟨n, P, hp, (by push_cast at hR; exact hR : (P.cost : ℝ) ≤ (3/4 : ℝ)^l).trans_lt hl⟩

end DSS
