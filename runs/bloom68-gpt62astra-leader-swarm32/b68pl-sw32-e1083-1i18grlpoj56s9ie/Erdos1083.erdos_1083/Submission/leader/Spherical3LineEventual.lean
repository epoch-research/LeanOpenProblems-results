import Submission.GnomonicLineCap
import Submission.Spherical3HeavyLines

/-! # Power-gap version of spherical projective-line pruning -/
namespace Erdos1083.Spherical3HeavyLines

open Filter Hopf4

/-- Any fixed multiplicative cutoff and fixed `+2` in the palette can be absorbed at
an arbitrarily small but fixed deficit below the `n^(2/3)` palette scale. -/
theorem eventual_gap (C : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ s : ℕ, (s:ℝ) < (n:ℝ)^((2:ℝ)/3-δ) → C*(s+2)^3 < n^2 := by
  have hh := ((tendsto_rpow_atTop (show 0<3*δ by linarith)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_gt_atTop (27*(C:ℝ))
  filter_upwards [hh,eventually_ge_atTop (8*C+1)] with n hn hn' s hs
  have h1 : 0 < n := by omega
  have hR : (0:ℝ)<n := by exact_mod_cast h1
  change 27*(C:ℝ) < (n:ℝ)^(3*δ) at hn
  by_cases hz : s = 0
  · subst s; norm_num; nlinarith
  have hS : (s:ℝ)+2 ≤ 3*(n:ℝ)^((2:ℝ)/3-δ) := by
    have h0 : (1:ℝ) ≤ s := by exact_mod_cast (show 1 ≤ s by omega)
    linarith
  have e := calc (C:ℝ)*((s:ℝ)+2)^3 ≤ (C:ℝ)*(3*(n:ℝ)^((2:ℝ)/3-δ))^3 := by gcongr
                 _ = (27*(C:ℝ))*(n:ℝ)^(((2:ℝ)/3-δ)*3) := by
                     rw [Real.rpow_mul hR.le,Real.rpow_ofNat]; ring
                 _ < (n:ℝ)^(3*δ)*(n:ℝ)^(((2:ℝ)/3-δ)*3) := by gcongr
                 _ = (n:ℝ)^2 := by
                     rw [←Real.rpow_add hR,show 3*δ+((2:ℝ)/3-δ)*3=2 by ring,Real.rpow_two]
  exact_mod_cast e

open Classical in
theorem eventual_prune_half {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ P : Finset (E 4), P.card = n → (∀ p ∈ P, ‖p‖ = 1) →
      (distinctDistances P : ℝ) < (n:ℝ)^((2:ℝ)/3-δ) →
      ∃ Q ⊆ P, n ≤ 2*Q.card ∧ ∀ U : Submodule ℝ (E 4), Module.finrank ℝ U ≤ 2 →
        (Q.filter (· ∈ U)).card ≤ n.sqrt := by
  filter_upwards [eventual_gap cutoff hδ] with n hn P hc hu hgap
  subst n
  obtain ⟨Q,hQ,hq,_,hh⟩ := prune P hu (hn _ hgap)
  exact ⟨Q,hQ,hq,hh⟩

open Classical in
/-- A single half-sized retained cloud works in *all* nonsingular real gnomonic charts,
with a bound on the number of original points (not just the number of chart values). -/
theorem eventual_chart_lines {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ P : Finset (E 4), P.card = n → (∀ p ∈ P, ‖p‖ = 1) →
      (distinctDistances P : ℝ) < (n:ℝ)^((2:ℝ)/3-δ) →
      ∃ Q ⊆ P, n ≤ 2*Q.card ∧ ∀ R : E 4 ≃ₗᵢ[ℝ] E 4, (∀ p ∈ Q, (R p) 0 ≠ 0) → ∀ a b : V 3,
        (Q.filter fun p ↦ ∃ t : ℝ, GnomonicLineCap.site R p = b + t • a).card ≤ n.sqrt := by
  filter_upwards [eventual_prune_half hδ] with n hn P hc hu hgap
  obtain ⟨Q,hQ,hq,hU⟩ := hn P hc hu hgap
  exact ⟨Q,hQ,hq,fun R hR ↦ GnomonicLineCap.incidence_le R Q hR hU⟩

end Erdos1083.Spherical3HeavyLines
