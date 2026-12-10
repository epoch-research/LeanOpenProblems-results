import Submission.ColoredLift.Cycles
import Submission.ColoredLift.SearchCleanup
import Submission.ColoredLift.Assembly

/-!
# Dyadic chosen-color recursion

At a fixed scale, peel all sufficiently long rainbow cycles by strong induction
on the original edge count. When none remain, clean up all selected colors on
at most twice as many vertices, and apply the previous scale to the short
fresh-edge remainder. This proves a bound independent of the color type.
-/

namespace ColoredLift

open SimpleGraph LongRainbow

variable {A B : Type*} [Fintype A] [Fintype B]

/-- One dyadic level pays for chosen-color cleanup and at most `4*k` further pieces. -/
def phaseBudget (k : ℕ) : ℕ := cleanupBudget k + 4 * k

private lemma div_pow_le_two_mul {m k j : ℕ} (h : m ≤ k * 2 ^ (j + 1)) :
    m / 2 ^ j ≤ 2 * k := by
  calc
    m / 2 ^ j ≤ ((2 * k) * 2 ^ j) / 2 ^ j :=
      Nat.div_le_div_right (by simpa [pow_succ, mul_assoc, mul_left_comm, mul_comm] using h)
    _ = 2 * k := Nat.mul_div_cancel _ (pow_pos (by decide) _)

open scoped Classical in
/-- A dyadic potential for the exact cycle-and-edge decomposition of the lift. -/
theorem decomposition_potential (H : SimpleGraph A) (c : Sym2 A → B)
    (hp : Proper H c) (j : ℕ) :
    HasDecomposition (graph H c)
      (phaseBudget (Fintype.card A) * j +
        2 * (H.edgeFinset.card / 2 ^ j) + 2 * Fintype.card A) := by
  classical
  induction j generalizing H with
  | zero =>
    apply (hasDecomposition_singleEdges (graph H c)).mono
    rw [card_graph_edges hp]
    simp only [Nat.mul_zero, pow_zero, Nat.div_one, Nat.zero_add]
    omega
  | succ j outer =>
    generalize hcard : H.edgeFinset.card = m
    induction m using Nat.strong_induction_on generalizing H with
    | h m inner =>
      let ell := max 3 (2 ^ (j + 1))
      by_cases hcycle : ∃ n, ell ≤ n ∧ RainbowCycle H c n
      · obtain ⟨n, hn, hr⟩ := hcycle
        obtain ⟨K, hK, hKn, C, hC, hCeq⟩ := rainbowCycle_lifts hr
        let R := H \ K
        have hsum : R.edgeFinset.card + n = m := by
          rw [← hcard, ← hKn]
          change (H \ K).edgeFinset.card + K.edgeFinset.card = H.edgeFinset.card
          rw [edgeFinset_sdiff]
          exact Finset.card_sdiff_add_card_eq_card (edgeFinset_mono hK)
        have hnpos : 0 < n := by dsimp [ell] at hn; omega
        have hRlt : R.edgeFinset.card < m := by omega
        have dR := inner R.edgeFinset.card hRlt R (hp.mono sdiff_le)
          (by simp only [edgeFinset_card, ← Nat.card_eq_fintype_card])
        have dR' : HasDecomposition ((graph H c) \ C.spanningCoe)
            (phaseBudget (Fintype.card A) * (j + 1) +
              2 * (R.edgeFinset.card / 2 ^ (j + 1)) + 2 * Fintype.card A) := by
          rw [hCeq, ← graph_sdiff hp hK]
          exact dR
        apply (dR'.insert_cycle hC).mono
        have hpow : 0 < 2 ^ (j + 1) := pow_pos (by decide) _
        have hdiv : R.edgeFinset.card / 2 ^ (j + 1) + 1 ≤ m / 2 ^ (j + 1) := by
          calc
            R.edgeFinset.card / 2 ^ (j + 1) + 1 =
                (R.edgeFinset.card + 2 ^ (j + 1)) / 2 ^ (j + 1) :=
              (Nat.add_div_right _ hpow).symm
            _ ≤ m / 2 ^ (j + 1) :=
              Nat.div_le_div_right (by dsimp [ell] at hn; omega)
        omega
      · have hno : ∀ n, ell ≤ n → ¬ RainbowCycle H c n := by
          intro n hn hc
          exact hcycle ⟨n, hn, hc⟩
        obtain ⟨S, hS, hshort⟩ := exists_selectedColors_residual_le H c hno
        let K := restrictColors H c S
        let R := H \ K
        have dK := chosenColors_decomposition_le H c S (hS.trans (Nat.sub_le _ _))
        have dR := outer R (hp.mono sdiff_le)
        have hell : ell - 3 ≤ 2 ^ (j + 1) := by
          change max 3 (2 ^ (j + 1)) - 3 ≤ 2 ^ (j + 1)
          by_cases h : 3 ≤ 2 ^ (j + 1)
          · rw [max_eq_right h]
            exact Nat.sub_le _ _
          · rw [max_eq_left (Nat.le_of_not_ge h)]
            simp
        have hRbound : R.edgeFinset.card ≤ Fintype.card A * 2 ^ (j + 1) := by
          calc
            R.edgeFinset.card ≤ (ell - 3) * (Fintype.card A - 1) := hshort
            _ ≤ 2 ^ (j + 1) * Fintype.card A :=
              Nat.mul_le_mul hell (Nat.sub_le _ _)
            _ = Fintype.card A * 2 ^ (j + 1) := Nat.mul_comm _ _
        have hdiv := div_pow_le_two_mul hRbound
        apply (HasDecomposition.lift_split hp (restrictColors_le H c S) dK dR).mono
        dsimp only [phaseBudget]
        simp only [Nat.mul_add, Nat.mul_one]
        simp only [edgeFinset_card, ← Nat.card_eq_fintype_card] at hdiv ⊢
        omega

/-- The two-logarithm bound before simplifying the absolute constant. -/
theorem decomposition_two_logs (H : SimpleGraph A) (c : Sym2 A → B)
    (hp : Proper H c) :
    HasDecomposition (graph H c)
      (phaseBudget (Fintype.card A) * Nat.log 2 (Fintype.card A) + 6 * Fintype.card A) := by
  classical
  apply (decomposition_potential H c hp (Nat.log 2 (Fintype.card A))).mono
  have hm : H.edgeFinset.card ≤ Fintype.card A *
      2 ^ (Nat.log 2 (Fintype.card A) + 1) := by
    calc
      H.edgeFinset.card ≤ (Fintype.card A) ^ 2 :=
        H.card_edgeFinset_le_card_choose_two.trans (Nat.choose_le_pow _ _)
      _ ≤ Fintype.card A * 2 ^ (Nat.log 2 (Fintype.card A) + 1) := by
        rw [pow_two]
        exact Nat.mul_le_mul_left _ (Nat.lt_pow_succ_log_self (by decide) _).le
  have hdiv := div_pow_le_two_mul hm
  omega

end ColoredLift
