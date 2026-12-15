import Submission.Apex.TransferInterfaces
import Submission.Regularization

/-!
# Conditional upper transfer for the short-apex transform

Clean-path mass and localization give a bound on the degree scale of
almost-regular hosts. Bipartite regularization then gives the extremal bound.
-/

namespace Apex

open SimpleGraph Erdos571Rooted
open scoped BigOperators

set_option autoImplicit false

/-- Clean mass in every degree window and the local estimate for every positive
fibre cap suffice for the sharp upper-bound transfer. -/
theorem balanceUpper_enlarged_of_estimates {V : Type*} [Fintype V]
    (F : SimpleGraph V) (χ : ProperColoring F) (k : ℕ) (x : ℚ)
    (hx₀ : 0 ≤ x) (hx₁ : x < 1) (hF : BalanceUpper F x)
    (hmass : ∀ K : ℝ, 1 ≤ K → CleanMass (BalanceEnlarged F χ k) (k + 1) K)
    (hlocal : ∀ B : ℕ, 0 < B → LocalEstimate F χ k B) :
    BalanceUpper (BalanceEnlarged F χ k) (1 / ((k : ℚ) + 2 - x)) := by
  classical
  let α : ℝ := 1 + (x : ℝ)
  let γ : ℝ := (k : ℝ) + 2 - (x : ℝ)
  let β : ℝ := 1 / γ
  have hx₀' : 0 ≤ (x : ℝ) := by exact_mod_cast hx₀
  have hx₁' : (x : ℝ) < 1 := by exact_mod_cast hx₁
  have hα : 0 ≤ α := by dsimp [α]; linarith
  have hγ : 0 < γ := by
    dsimp [γ]
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hβ : 0 < β := one_div_pos.mpr hγ
  let Kreg := Erdos571Regularization.regularizationK β
  let K : ℝ := 4 * Kreg
  have hKreg : 4 ≤ Kreg := Erdos571Regularization.four_le_regularizationK hβ
  have hK : 1 ≤ K := by dsimp [K]; linarith
  have hKpos : 0 < K := zero_lt_one.trans_le hK
  obtain ⟨C_F, hC_F, hup⟩ := hF
  have hup' (m : ℕ) : (extremalNumber m F : ℝ) ≤ C_F * (m : ℝ) ^ α := by
    simpa only [Rat.cast_add, Rat.cast_one, α] using hup m
  obtain ⟨B, d₀, c, hB, hd₀, hc, hclean⟩ := hmass K hK
  obtain ⟨C, hC, hloc⟩ := hlocal B hB
  let A : ℝ := (C : ℝ) * C_F * (2 * K) ^ α / c
  have hA : 0 < A := by
    have : (0 : ℝ) < (C : ℝ) := Nat.cast_pos.mpr hC
    dsimp only [A]
    positivity
  let M : ℝ := max d₀ (A ^ β)
  have hM : 0 < M := hd₀.trans_le (le_max_left _ _)
  have hwindow {W : Type} [Fintype W] [Nonempty W] (G : SimpleGraph W)
      (hfree : (BalanceEnlarged F χ k).Free G) (d : ℝ) (hd : 0 < d)
      (hdeg : ∀ v, d ≤ (G.degree v : ℝ) ∧ (G.degree v : ℝ) ≤ K * d) :
      Erdos571Regularization.normalizedEdgeCount G β ≤ K * M := by
    let n : ℝ := Fintype.card W
    have hn₁ : 1 ≤ n := by
      dsimp only [n]
      exact_mod_cast (show 1 ≤ Fintype.card W from Fintype.card_pos)
    have hn₀ : 0 < n := zero_lt_one.trans_le hn₁
    have hdscale : d ≤ M * n ^ β := by
      by_cases hlarge : d₀ ≤ d
      · obtain ⟨Good, hcap, hlower⟩ := hclean G hfree d hlarge hdeg
        let Δ : ℕ := ⌊K * d⌋₊
        have hdegΔ (v : W) : G.degree v ≤ Δ := Nat.le_floor (hdeg v).2
        have hΔ : (Δ : ℝ) ≤ K * d := Nat.floor_le (mul_nonneg hKpos.le hd.le)
        have hupper := hloc G Δ hdegΔ hfree Good hcap
        have hbound : (extremalNumber (2 * Δ) F : ℝ) ≤ C_F * (2 * K * d) ^ α := by
          have hbase : ((2 * Δ : ℕ) : ℝ) ≤ 2 * K * d := by
            push_cast
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left hΔ (by norm_num)
          exact (hup' _).trans (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (Nat.cast_nonneg _) hbase hα) hC_F.le)
        have hcounts : c * n * d ^ (k + 3) ≤ (C : ℝ) * n ^ 2 *
            (C_F * (2 * K * d) ^ α) := calc
          _ ≤ ((cleanPaths G Good (k + 1)).card : ℝ) := hlower
          _ ≤ (C : ℝ) * n ^ 2 * (extremalNumber (2 * Δ) F : ℝ) := by
            dsimp only [n]
            exact_mod_cast hupper
          _ ≤ _ := mul_le_mul_of_nonneg_left hbound (by positivity)
        -- Cancel the positive factor `c * n * d ^ α` before taking the β-th power.
        have hpow : d ^ (k + 3) = d ^ γ * d ^ α := by
          rw [← Real.rpow_add hd, ← Real.rpow_natCast d (k + 3)]
          congr 1
          push_cast
          dsimp only [γ, α]
          ring
        rw [hpow, Real.mul_rpow (by positivity : 0 ≤ (2 : ℝ) * K) hd.le] at hcounts
        have hpower : d ^ γ ≤ A * n := by
          have hfactor : 0 < c * n * d ^ α := by positivity
          apply (mul_le_mul_iff_right₀ hfactor).mp
          calc
            _ = c * n * (d ^ γ * d ^ α) := by ring
            _ ≤ (C : ℝ) * n ^ 2 * (C_F * ((2 * K) ^ α * d ^ α)) := hcounts
            _ = (A * c) * (n ^ 2 * d ^ α) := by
              rw [show A * c = (C : ℝ) * C_F * (2 * K) ^ α from div_mul_cancel₀ _ hc.ne']
              ring
            _ = _ := by ring
        have hroot := Real.rpow_le_rpow (Real.rpow_nonneg hd.le γ) hpower hβ.le
        have hdroot : (d ^ γ) ^ β = d := by
          simpa only [β, one_div] using Real.rpow_rpow_inv hd.le hγ.ne'
        rw [hdroot, Real.mul_rpow hA.le hn₀.le] at hroot
        exact hroot.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
      · calc
          d ≤ d₀ := (lt_of_not_ge hlarge).le
          _ ≤ M := le_max_left _ _
          _ ≤ M * n ^ β := le_mul_of_one_le_right hM.le (Real.one_le_rpow hn₁ hβ.le)
    have hsum : (∑ v : W, (G.degree v : ℝ)) ≤ n * (K * d) := calc
      _ ≤ ∑ _v : W, K * d := Finset.sum_le_sum (fun v _ ↦ (hdeg v).2)
      _ = _ := by simp [n, nsmul_eq_mul]
    have hhandshake : (∑ v : W, (G.degree v : ℝ)) = 2 * (G.edgeFinset.card : ℝ) := by
      exact_mod_cast G.sum_degrees_eq_twice_card_edges
    have hedges : (G.edgeFinset.card : ℝ) ≤ n * (K * d) := by
      rw [hhandshake] at hsum
      linarith only [hsum, Nat.cast_nonneg (α := ℝ) G.edgeFinset.card]
    rw [Erdos571Regularization.normalizedEdgeCount_eq]
    change (G.edgeFinset.card : ℝ) / n ^ (1 + β) ≤ K * M
    apply (div_le_iff₀ (Real.rpow_pos_of_pos hn₀ _)).mpr
    calc
      _ ≤ n * (K * d) := hedges
      _ ≤ n * (K * (M * n ^ β)) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hdscale hKpos.le) hn₀.le
      _ = (K * M) * n ^ (1 + β) := by rw [Real.rpow_add hn₀, Real.rpow_one]; ring
  refine ⟨8 * (K * M), by positivity, fun n ↦ ?_⟩
  have hexp : ((1 + 1 / ((k : ℚ) + 2 - x) : ℚ) : ℝ) = 1 + β := by
    simp only [Rat.cast_add, Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat, Rat.cast_sub,
      Rat.cast_one, β, γ]
  rw [hexp]
  exact Erdos571Regularization.extremalNumber_le_of_bipartite_almost_regular (BalanceEnlarged F χ k)
    hβ hKreg (Erdos571Regularization.regularizationK_pow hβ) (by positivity)
    (fun G _ hfree ⟨d, hd, hdeg⟩ ↦ hwindow G hfree d hd hdeg) n

end Apex
