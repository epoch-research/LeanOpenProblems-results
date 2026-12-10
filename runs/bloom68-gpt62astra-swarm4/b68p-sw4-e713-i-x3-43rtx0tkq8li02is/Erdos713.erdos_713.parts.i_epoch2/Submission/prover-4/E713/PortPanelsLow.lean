import Submission.E713.PortPanelsBad

/-! # Negligible ordered square mass for tiny blocked secondaries

Only a lower bound on nonzero degrees and per-threshold bounds on `nearF` are used.
The constant `B` may depend arbitrarily on the threshold fraction. This consequence
of `sum_lowBlocked_le` does not assume a rate for any of the other panel estimates. -/

open Filter SimpleGraph Finset
open scoped Classical BigOperators Topology
noncomputable section
namespace E713.Port

variable {V : Type*} [Fintype V]

abbrev panelLowMass (G : SimpleGraph V) (L : ℕ) : ℕ := ∑ p ∈ lowBlocked G L, C G p.1 p.2

/-- Finite square-root-order bound after absorbing both additive cutoff errors. -/
theorem panel_low_mass_sqrt_order (G : SimpleGraph V) (L B : ℕ) {c η : ℝ}
    (hn : 0 < Fintype.card V) (hη : 0 ≤ η)
    (hdegree : ∀ v, G.degree v = 0 ∨ c*Real.sqrt (Fintype.card V) ≤ (G.degree v : ℝ))
    (hnear : ∀ v, (nearF G v ⌈η*Real.sqrt (Fintype.card V)⌉₊).card ≤ B)
    (hcut : 2*((B+bigK+2 : ℕ) : ℝ) ≤ c*Real.sqrt (Fintype.card V))
    (hL : (L : ℝ)+1 ≤ η*Real.sqrt (Fintype.card V)) :
    (c/2)*((panelLowMass G L : ℝ)/(Fintype.card V : ℝ)^2) ≤ 4*bigK*η := by
  let n : ℝ := Fintype.card V
  let D := Real.sqrt n
  let S := B+bigK+2
  let t := ⌈η*D⌉₊
  let d := ⌈c*D⌉₊
  have hn' : 0 < n := by change 0 < (Fintype.card V : ℝ); exact_mod_cast hn
  have hD : 0 < D := Real.sqrt_pos.2 hn'
  have hdc : c*D ≤ (d : ℝ) := Nat.le_ceil _
  change 2*(S : ℝ) ≤ c*D at hcut
  have hSd : S ≤ d := by exact_mod_cast (by linarith [(Nat.cast_nonneg S : (0 : ℝ) ≤ S)] : (S : ℝ) ≤ d)
  have hden : c*D/2 ≤ ((d-S : ℕ) : ℝ) := by rw [Nat.cast_sub hSd]; linarith
  have hdeg (v : V) : G.degree v = 0 ∨ d ≤ G.degree v :=
    (hdegree v).imp_right (fun h => Nat.ceil_le.mpr h)
  have hnat := sum_lowBlocked_le G L t B d hdeg hnear
  have hreal : ((d-S : ℕ) : ℝ)*(panelLowMass G L : ℝ) ≤ 2*bigK*((t : ℝ)+L)*n^2 := by
    dsimp only [n]
    exact_mod_cast hnat
  have ht : (t : ℝ) ≤ η*D+1 := (Nat.ceil_lt_add_one (mul_nonneg hη hD.le)).le
  change (L : ℝ)+1 ≤ η*D at hL
  have ht' : (t : ℝ)+L ≤ 2*η*D := by linarith
  have hfin : (c/2*(panelLowMass G L : ℝ))*D ≤ (4*bigK*η*n^2)*D := by
    calc
      _ = (c*D/2)*(panelLowMass G L : ℝ) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right hden (Nat.cast_nonneg _)).trans hreal
      _ ≤ 2*bigK*(2*η*D)*n^2 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left ht' (by positivity)) (sq_nonneg _)
      _ = _ := by ring
  rw [← mul_div_assoc]
  exact (div_le_iff₀ (sq_pos_of_pos hn')).mpr (le_of_mul_le_mul_right hfin hD)

/-- Bounded-codegree blocked wedge mass is `o(n²)`. This variant matches the raw
sum on the right of `panel_badW_le` by definitional equality. -/
theorem panel_low_mass_tendsto_zero {I : Type*} {l : Filter I} {n : I → ℕ}
    (H : (i : I) → SimpleGraph (Fin (n i))) (L : ℕ) {c : ℝ} (hn : Tendsto n l atTop) (hc : 0 < c)
    (hdegree : ∀ᶠ i in l, ∀ v, (H i).degree v = 0 ∨ c*Real.sqrt (n i) ≤ ((H i).degree v : ℝ))
    (hnear : ∀ η : ℝ, 0 < η → ∃ B : ℕ, ∀ᶠ i in l, ∀ v, (nearF (H i) v ⌈η*Real.sqrt (n i)⌉₊).card ≤ B) :
    Tendsto (fun i => (panelLowMass (H i) L : ℝ)/(n i : ℝ)^2) l (𝓝 0) := by
  have hn' : Tendsto (fun i => (n i : ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hn
  have hD : Tendsto (fun i => Real.sqrt (n i)) l atTop := Real.tendsto_sqrt_atTop.comp hn'
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let η := c*ε/(16*bigK)
  have hη : 0 < η := by dsimp only [η]; positivity
  have hcoeff : 4*bigK*η = c*ε/4 := by dsimp only [η,bigK]; ring
  obtain ⟨B,hB⟩ := hnear η hη
  have hcut := (hD.const_mul_atTop hc).eventually_ge_atTop (2*((B+bigK+2 : ℕ) : ℝ))
  have hL := (hD.const_mul_atTop hη).eventually_ge_atTop ((L : ℝ)+1)
  filter_upwards [hn.eventually_gt_atTop 0,hdegree,hB,hcut,hL] with i hi hdeg hnear' hcut' hL'
  have h := panel_low_mass_sqrt_order (H i) L B (c := c) (η := η) (by simpa only [Fintype.card_fin] using hi)
    hη.le (by simpa only [Fintype.card_fin] using hdeg) (by simpa only [Fintype.card_fin] using hnear')
    (by simpa only [Fintype.card_fin] using hcut') (by simpa only [Fintype.card_fin] using hL')
  rw [Fintype.card_fin,hcoeff] at h
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)]
  apply lt_of_mul_lt_mul_left (h.trans_lt ?_) (half_pos hc).le
  linarith only [mul_pos hc hε]

/-- The actual ordered square count for every fixed low-codegree cutoff is `o(n²)`. -/
theorem panel_low_squares_tendsto_zero {I : Type*} {l : Filter I} {n : I → ℕ}
    (H : (i : I) → SimpleGraph (Fin (n i))) (L : ℕ) {c : ℝ} (hn : Tendsto n l atTop) (hc : 0 < c)
    (hdegree : ∀ᶠ i in l, ∀ v, (H i).degree v = 0 ∨ c*Real.sqrt (n i) ≤ ((H i).degree v : ℝ))
    (hnear : ∀ η : ℝ, 0 < η → ∃ B : ℕ, ∀ᶠ i in l, ∀ v, (nearF (H i) v ⌈η*Real.sqrt (n i)⌉₊).card ≤ B) :
    Tendsto (fun i => (panelSquares (H i) (lowBlocked (H i) L) : ℝ)/(n i : ℝ)^2) l (𝓝 0) := by
  have hw := (panel_low_mass_tendsto_zero H L hn hc hdegree hnear).const_mul (L : ℝ)
  simp only [mul_zero] at hw
  apply squeeze_zero' (Eventually.of_forall fun i => by positivity) (Eventually.of_forall fun i => ?_) hw
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by exact_mod_cast panel_low_squares_le (H i) L) (sq_nonneg _)

end E713.Port
