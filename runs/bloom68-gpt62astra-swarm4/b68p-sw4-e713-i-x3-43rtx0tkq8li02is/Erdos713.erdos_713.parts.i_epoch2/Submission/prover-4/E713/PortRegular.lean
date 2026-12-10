import Submission.E713.PortPanelScale
import Submission.E713.PortPanels
import Submission.E713.PortProbeScale
import Submission.E713.PortProbeWedge
import Submission.E713.PortLive

/-! # Panels in regular, uniformly near-bounded graphs

The finite matching estimate controls the wedge tails via a second moment whose
natural scale is the square of the order.  The resulting UI bound supplies the
live-pair estimate before choosing the positive panel threshold fraction.
-/

open Filter Finset
open scoped Topology

namespace E713.Port
noncomputable section

private theorem regular_darts_le {n : ℕ} (G : SimpleGraph (Fin n)) {c C₀ : ℝ}
    (hreg : SemiRegular G (c * Real.sqrt n) (C₀ * Real.sqrt n)) :
    (Darts G : ℝ) ≤ C₀ * (n : ℝ) * Real.sqrt n := by
  classical
  rw [Darts, Nat.cast_sum]
  calc
    _ ≤ ∑ _ : Fin n, C₀ * Real.sqrt n := sum_le_sum (fun x _ => hreg.2 x)
    _ = _ := by simp [mul_left_comm, mul_assoc]

private theorem regular_darts_mul_cap_le {n Δ : ℕ} (G : SimpleGraph (Fin n))
    {C₀ : ℝ} (hC : 0 ≤ C₀) (hd : (Darts G : ℝ) ≤ C₀ * (n : ℝ) * Real.sqrt n)
    (hΔ : (Δ : ℝ) ≤ C₀ * Real.sqrt n) :
    (Darts G : ℝ) * Δ ≤ C₀ ^ 2 * (n : ℝ) ^ 2 := by
  calc
    _ ≤ (C₀ * (n : ℝ) * Real.sqrt n) * (C₀ * Real.sqrt n) :=
      mul_le_mul hd hΔ (Nat.cast_nonneg _) (by positivity)
    _ = C₀^2 * n * (Real.sqrt n)^2 := by ring
    _ = _ := by rw [Real.sq_sqrt (Nat.cast_nonneg _)]; ring

/-- The constant in the uniform square-order bound for the probe moment. -/
private abbrev regular_moment_coeff (u : ℝ) : ℝ :=
  1 + 2 * ((4*(bigK : ℝ)+4)^2 + 4*(bigK : ℝ)*u^2)

private theorem regular_moment_le {n Δ : ℕ} (G : SimpleGraph (Fin n)) {C₀ : ℝ}
    (hC : 0 ≤ C₀) (hd : (Darts G : ℝ) ≤ C₀ * (n : ℝ) * Real.sqrt n)
    (hΔ : (Δ : ℝ) ≤ C₀ * Real.sqrt n) :
    (probeMomentBound G Δ : ℝ) ≤ regular_moment_coeff C₀ * (n : ℝ)^2 := by
  have h := regular_darts_mul_cap_le G hC hd hΔ
  simp only [probeMomentBound, Fintype.card_fin, Nat.cast_add, Nat.cast_pow,
    Nat.cast_mul, Nat.cast_ofNat, regular_moment_coeff]
  norm_num [bigK]
  linarith only [h]

/-- A nonnegative tail bounded after multiplying by `t` by `4*moment+4*t*mass`
is uniformly integrable at square-order scale if the moment is bounded on
that scale and the matching mass is negligible. -/
private theorem regular_tail_of_moment {I : Type*} {l : Filter I} {n : I → ℕ}
    (H : (i : I) → SimpleGraph (Fin (n i))) (M m : I → ℕ) {K : ℝ}
    (hn : Tendsto n l atTop) (hK : 0 ≤ K)
    (hM : ∀ᶠ i in l, (M i : ℝ) ≤ K * (n i : ℝ)^2)
    (hm : Tendsto (fun i => (m i : ℝ) / (n i : ℝ)^2) l (𝓝 0))
    (hsplit : ∀ t : ℕ, ∀ᶠ i in l, t * tailW (H i) t ≤ 4*M i + 4*t*m i) :
    ∀ ε : ℝ, 0 < ε → ∃ t : ℕ, ∀ᶠ i in l, (tailW (H i) t : ℝ) ≤ ε * (n i : ℝ)^2 := by
  intro ε hε
  obtain ⟨t, ht⟩ := exists_nat_gt (8*K/ε)
  have ht0 : 0 < (t : ℝ) := lt_of_le_of_lt (by positivity) ht
  have hKt := ((div_lt_iff₀ hε).1 ht).le
  refine ⟨t, ?_⟩
  filter_upwards [hM, hm.eventually_le_const (show 0 < ε/8 by positivity), hsplit t,
    hn.eventually_gt_atTop 0] with i hMi hmi hi hni
  have hn' : 0 < (n i : ℝ) := by exact_mod_cast hni
  have hmi' := (div_le_iff₀ (sq_pos_of_pos hn')).1 hmi
  have hi' := (Nat.cast_le (α := ℝ)).2 hi
  push_cast at hi'
  apply le_of_mul_le_mul_left (a := (t : ℝ)) _ ht0
  calc
    _ ≤ 4 * (M i : ℝ) + 4 * t * (m i : ℝ) := hi'
    _ ≤ 4 * (K * (n i : ℝ)^2) + 4 * t * (ε/8 * (n i : ℝ)^2) := by gcongr
    _ = (4*K + (t:ℝ)*ε/2) * (n i : ℝ)^2 := by ring
    _ ≤ ((t:ℝ)*ε) * (n i : ℝ)^2 := by gcongr; linarith
    _ = _ := by ring

/-- Every fixed tolerance is attained eventually by panels in the original regular
sequence. The bound on near partners may depend on the threshold, but not on the
vertex or the index on the eventual tail. -/
theorem regular_panels_eventually_within {I : Type*} {l : Filter I} {n : I → ℕ}
    (H : (i : I) → SimpleGraph (Fin (n i))) {L c C₀ R : ℝ}
    (hn : Tendsto n l atTop) (hL : 0 < L) (hc : 0 < c) (hC : 0 < C₀)
    (hher : ∀ᶠ i in l, HereditaryBound (H i) L)
    (hreg : ∀ᶠ i in l, SemiRegular (H i) (c * Real.sqrt (n i)) (C₀ * Real.sqrt (n i)))
    (hArc : ∀ᶠ i in l, (arcCount (H i) : ℝ) ≤ R * (n i : ℝ)^(5/3 : ℝ))
    (hnear : ∀ η : ℝ, 0 < η → ∃ B : ℕ, ∀ᶠ i in l, ∀ v,
      (nearF (H i) v ⌈η * Real.sqrt (n i)⌉₊).card ≤ B)
    (hedge : ∀ η : ℝ, 0 < η → ∀ᶠ i in l, ∀ a b, (H i).Adj a b →
      C (H i) a b < ⌈η * Real.sqrt (n i)⌉₊) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, ∃ d : Panels (H i), d.Within ε := by
  classical
  -- A floor gives an integer cap for every degree without a rounding error.
  let Δ i := ⌊C₀ * Real.sqrt (n i)⌋₊
  have hΔ i : (Δ i : ℝ) ≤ C₀ * Real.sqrt (n i) := Nat.floor_le (by positivity)
  have hdΔ : ∀ᶠ i in l, ∀ v, (H i).degree v ≤ Δ i :=
    hreg.mono fun _ hi v => Nat.le_floor (hi.2 v)
  have hdarts := hreg.mono fun i hi => regular_darts_le (H i) hi
  have hM := hdarts.mono fun i hi => regular_moment_le (H i) hC.le hi (hΔ i)
  have hm := probe_mass_tendsto_zero H (fun i => probeMatching (H i)) hn hL.le hc hC.le
    hher hreg hArc hnear
  have hUI := regular_tail_of_moment H (fun i => probeMomentBound (H i) (Δ i))
    (fun i => (probeMatching (H i)).mass) hn (by unfold regular_moment_coeff; positivity) hM hm
    (fun t => hdΔ.mono fun i hi => tailW_probe_le (H i) t (Δ i) hi)
  have hlow := panel_low_mass_tendsto_zero H (4*bigK+4) hn hc (hreg.mono fun _ hi => hi.1) hnear
  let P i γ := panelData (H i) (panelScaleT γ (n i)) (panelScaleK (n i))
  have hP : ∀ ε : ℝ, 0 < ε → ∃ γ : ℝ, 0 < γ ∧ γ ≤ 1 ∧ ∀ᶠ i in l, (P i γ).Within ε := by
    apply panels_eventually_within H P (fun i => (probeMatching (H i)).mass)
      (fun i => panelLowMass (H i) (4*bigK+4)) Δ hn hC hC.le
      (.of_forall fun i => (hΔ i).trans (by gcongr; linarith)) hdarts hUI hm hlow
      (fun _ hg => live_tendsto_zero H hn hL.le hc hC.le hher hreg hArc hnear hUI hg)
    · intro g hg _
      obtain ⟨B,hB⟩ := hnear g hg
      refine ⟨B, hB.mono fun i hi => ?_⟩
      simpa [P] using panel_A_card_le (H i) _ (panelScaleK (n i)) B hi
    · intro g _ _ t
      exact hdΔ.mono fun i hi => panel_badW_le (H i) _ _ t (Δ i) hi
    · intro g hg _
      have hs : Tendsto (fun i => g * Real.sqrt (n i)) l atTop :=
        Tendsto.const_mul_atTop hg (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hn))
      filter_upwards [hs.eventually_ge_atTop 16, hedge g hg] with i hi he
      apply panel_mass_le (H i) _ _ _ he
      exact_mod_cast hi.trans (Nat.le_ceil _)
    · intro g _ h1
      apply Eventually.of_forall
      intro i
      apply panel_missing_le_of_le_ceil
      rw [Fintype.card_fin]
      exact Nat.ceil_le_ceil (by simpa using mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg (n i)))
  intro ε hε
  obtain ⟨γ, _, _, hw⟩ := hP ε hε
  exact hw.mono fun i hi => ⟨P i γ, hi⟩

end
end E713.Port
