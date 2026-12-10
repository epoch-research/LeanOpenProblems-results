import Submission.Proof713.Rich713.Directions
import Submission.Proof713.Rich713.Cleanup
import Submission.Proof713.Rich713.Pools
import Submission.Proof713.Rich713.Embed

/-! Uniform control of ordered codegree excess above two for capped alias-free graphs. -/

open SimpleGraph Finset Filter Function Erdos713.Seq
open scoped Classical
noncomputable section
namespace Erdos713.Rich

/-- Contribution from pairs outside the tail is bounded by the number of rich pairs
in the truncated matrix times its entrywise bound. -/
theorem exc_two_bound {V : Type*} [Fintype V] (G : SimpleGraph V) (K : ℕ) :
    exc G 2 ≤ tail G K + (K+1) * mass G K := by
  unfold exc tail mass
  rw [mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  unfold row
  rw [card_filter, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun y _ => ?_
  by_cases hxy : x = y
  · simp [hxy]
  · rcases le_or_gt (cd G x y) K with hk | hk
    · by_cases h : 3 ≤ cd G x y
      · simp [hxy, h, hk, not_lt_of_ge hk]; omega
      · simp [hxy, h, not_lt_of_ge hk]; omega
    · simp [hxy, hk, not_le_of_gt hk]

/-- Under uniform codegree-tail control, positive excess above two permits a
seven-direction rich net and hence a forbidden ordinary copy. -/
theorem high
    (ui : ∀ ε : ℝ, 0 < ε → ∃ K N : ℕ, ∀ n ≥ N, ∀ G : SimpleGraph (Fin n),
      Alias.H.Free G → (tail G K : ℝ) ≤ ε * (n : ℝ)^2)
    {M β : ℝ} (hM : 0 < M) (hβ : 0 < β) :
    ∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Fin n), Alias.H.Free G →
      (∀ x, ((nbr G x).card : ℝ) ≤ M * Real.sqrt n) →
      (exc G 2 : ℝ) ≤ β * (n : ℝ)^2 := by
  obtain ⟨K, N, htail⟩ := ui (β/2) (by positivity)
  let ρ := β / 2 / (K+1 : ℝ)
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  obtain ⟨α, hα, dirs⟩ := directions hM hρ
  obtain ⟨K0, ε, hε, hdir⟩ := dirs (α / 200) (by positivity)
  obtain ⟨T, N', htail'⟩ := ui ε hε
  obtain ⟨τ, hτ, hpool⟩ := pools hM (show 0 < α / 2 by positivity)
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop N', hdir,
    cleanup hM hα K0, hpool, embedding hM hτ T] with n hn hn' hd hc hp he
  intro G hf hcap
  by_contra! hex
  have hb : (exc G 2 : ℝ) ≤ (tail G K : ℝ) + (K + 1 : ℝ) * mass G K := by
    exact_mod_cast exc_two_bound G K
  have hm : ρ * (n : ℝ)^2 ≤ (mass G K : ℝ) := by
    dsimp [ρ]; rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < (K+1 : ℝ))]
    linarith only [hex, htail n hn G hf, hb]
  obtain ⟨a, ha, hcros⟩ := hd G K T hcap hm (htail' n hn' G hf)
  obtain ⟨A, hA⟩ := hc G K T a hcap ha hcros
  obtain ⟨B, hB, hfib⟩ := hp G T A hcap hA
  exact hf (he G B hcap hB hfib)

/-- Sequence version, for any eventually fixed degree cap. -/
theorem rare_exc_two
    (ui : ∀ ε : ℝ, 0 < ε → ∃ K N : ℕ, ∀ n ≥ N, ∀ G : SimpleGraph (Fin n),
      Alias.H.Free G → (tail G K : ℝ) ≤ ε * (n : ℝ)^2)
    {M : ℝ} (hM : 0 < M) {n : ℕ → ℕ} (G : (k : ℕ) → SimpleGraph (Fin (n k)))
    (hn : Tendsto n atTop atTop) (hf : ∀ᶠ k in atTop, Alias.H.Free (G k))
    (hcap : ∀ᶠ k in atTop, ∀ x, ((nbr (G k) x).card : ℝ) ≤ M * Real.sqrt (n k)) :
    Rare (n := n) (fun k => exc (G k) 2) 2 := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hn.eventually (high ui hM (show 0 < ε / 2 by positivity)), hf, hcap,
      hn.eventually (eventually_gt_atTop (0 : ℕ))] with k he hfree hdeg hpos
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  apply (div_le_iff₀ (pow_pos (Nat.cast_pos.mpr hpos) _)).2 (he _ hfree hdeg) |>.trans_lt
  linarith

end Erdos713.Rich
