import Submission.GridDiag4

/-! # Width-dependent diagonal test

Precision may be chosen freely with the probabilistic testing budget. No explicit
comparison between powers of the stage width and an inverse tolerance is needed.
-/
namespace Erdos66.Roll.Diag4
open Filter Finset

def precisionTest (eps : ℕ → ℝ) : Test := fun d j ell ↦ (rawMax d j:ℝ) ≤ eps d * ell

theorem precisionTest_admissible {eps : ℕ→ℝ} (h : ∀ᶠ d in atTop, 0<eps d) : (precisionTest eps).admissible := by
  filter_upwards [h] with d hd
  refine Eventually.of_forall fun j ↦ ?_
  filter_upwards [eventually_ge_atTop ((rawMax d j:ℝ) / eps d)] with ell he
  exact (div_le_iff₀' hd).mp he

private theorem prefix_le (M : Model) (i j : ℕ) (hij : i ≤ j) : Real.log (M.U i) ≤ Real.log (M.N j) := by
  have hpos (t : ℕ) := pow_pos (Nat.mul_pos (M.b_pos t) (M.prime_p t).pos) 2
  have hu (t : ℕ) : 0 < M.U t := by
    induction t with
    | zero => exact M.seed_pos
    | succ t ht => exact Nat.mul_pos ht (hpos t)
  have hm : Monotone M.U := monotone_nat_of_le_succ (fun t ↦ Nat.le_mul_of_pos_right (M.U t) (hpos t))
  apply Real.log_le_log (by exact_mod_cast hu i)
  exact_mod_cast (hm hij).trans (Nat.le_mul_of_pos_right (M.U j) (hu (M.left j)))

/-- Adapt the unconditional integer cap to the actual precision chosen by the
macro and far tests. In particular take `eps = Budget7.precision`. -/
theorem grid_eventual_diag_prec {M : Model} (G : Grid9) (hl : M.left=G.left) (hk : M.k=G.k) (hb : M.b=G.buffer)
    (hp : ∀ c, (2 : ZMod (M.p c)) ≠ 0) (hu : ∀ c i, i<G.capacity c → (M.slope c i : ZMod (M.p c)) ≠ 0)
    (eps : ℕ→ℝ) (hm : M.meets G.width G.round (precisionTest eps)) :
    ∀ᶠ t in atTop, ∀ n r s : ℕ, r ≤ t →
      (#(M.pairs n r s (M.diag r s)):ℝ) ≤ eps (G.width t) * Real.log (M.N t) := by
  have hlo : ∀ᶠ t in atTop, Real.log (M.U (t-6*G.width t-10)) ≤ Real.log (M.N t) :=
    Eventually.of_forall fun t ↦ prefix_le _ _ _ (by omega)
  filter_upwards [M.meets_self hm _ hlo] with t ht
  intro n r s hrs
  have hmax : #(M.pairs n r s (M.diag r s)) ≤ rawMax (G.width t) (G.round t) := by
    rcases eq_or_ne r s with rfl|hne
    · exact (grid_nearStruct G hl hk hb hp hu hrs).diag_le n
    · simp [mixed_diag_empty _ _ _ _ hne]
  exact (Nat.cast_le.mpr hmax).trans ht

end Erdos66.Roll.Diag4
