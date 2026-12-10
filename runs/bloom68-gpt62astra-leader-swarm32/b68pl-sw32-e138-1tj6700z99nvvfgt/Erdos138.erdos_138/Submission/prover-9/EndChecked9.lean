import Submission.QFixed15
import Submission.QParams
import Submission.QTemplate
import Submission.PrimeParam
import Submission.Dyadic29

/-! Combining the quantized construction and the geometric parameter estimates. -/
open Filter
namespace Erdos138.Checked9
open QParam

lemma power_two_ge_two (a : ℕ) (ha : 0 < a) : 2 ≤ 2^a := by
  calc 2 = 2^1 := by norm_num
       _ ≤ _ := Nat.pow_le_pow_right (by decide) ha

noncomputable section
set_option maxHeartbeats 4000000 in
theorem geom_exists (C : ℕ) (hC : 0 < C) : ∀ᶠ j : ℕ in atTop,
    let u := 2^j; AvoidsZero (nBound C u) (k u) := by
  classical
  filter_upwards [eventually_param_large 100, Q.prime_assignment C, entropy_budget C,
    local_integer_budget C, local_modular_budget C, sparse_budgets C] with j h100 hprime hb he hg hj
  let u := 2^j
  have hu : 100 ≤ u := h100
  have hupos : 0 < u := by omega
  have hus : 1 ≤ u := by omega
  have hk : 100 ≤ k u := hu.trans <| Nat.le_self_pow (by decide) u
  have hB : 2 ≤ B u := power_two_ge_two _ (by positivity)
  have hH : 2 ≤ H C := power_two_ge_two _ (by positivity)
  have hE : 2 ≤ E C := power_two_ge_two _ (Nat.mul_pos (Nat.mul_pos (by decide) (Nat.succ_pos C)) (by omega : 0 < H C))
  have hm : 0 < m C u := mul_pos hC (pow_pos hupos _)
  have hN : nBound C u ≤ B u ^ m C u := by
    unfold nBound B m k
    rw [← pow_mul 2 (u^4) (C*u^4)]
    apply Nat.pow_le_pow_right (by decide)
    nlinarith only [show C*u^8 = u^4*(C*u^4) by ring]
  have hJ : 2 ≤ J u := (by omega : 2 ≤ u).trans <| Nat.le_self_pow (by decide) u
  have hL : 3 ≤ L u := (by omega : 3 ≤ u).trans <| Nat.le_self_pow (by decide) u
  have hJL : J u ≤ L u := Nat.pow_le_pow_right hupos (by decide)
  have hLk : L u ≤ k u := Nat.pow_le_pow_right hupos (by decide)
  have hSk : 2*(k u) < 4*(k u) := by omega
  have hs : 0 < 4 * k u := by omega
  obtain ⟨W, hw, hW⟩ := Q.quantized_templates (k u) (m C u) (by omega) hs
  obtain ⟨q, hq, hqbad⟩ := hprime W hw
  have hBase : 2*(W.card:ℝ) < Real.exp ((k u:ℝ)/(50 * (J u:ℝ))) := by
    apply lt_of_le_of_lt _ hb
    have h : W.card ≤ tBound C u := hw
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h) (by norm_num)
  obtain ⟨f, hf⟩ := Q.fixed_avoids76 (B u) (m C u) (k u) (4*k u) (nBound C u)
    (J u) (L u) (16*u^2) (H C) (E C) ((QParam.Q u)^3) hB hm hk hSk hN hJ hJL hL hLk
    (by positivity) hH hE W (hW (B u)) q hq
    (fun w hW z hz hzle hlen => hqbad w hW z hz hzle (fun r => (hlen r).le))
    hBase hg.2 hg.1 he hj.1 hj.2
  exact avoidsZero_of_bool hf

lemma eventually_avoids (b : ℕ) : ∀ᶠ k : ℕ in atTop, AvoidsZero (b^k) k := by
  apply eventually_avoidsZero_of_geometric (s:=8) (by decide) _ b
  intro C
  filter_upwards [geom_exists (C+1) (by omega)] with j hj
  apply hj.mono _ le_rfl
  apply Nat.pow_le_pow_right (by decide)
  exact Nat.mul_le_mul_right _ (by omega)

end
end Erdos138.Checked9
