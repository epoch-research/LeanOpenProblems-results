import Submission.QuotOrder26
import Submission.WPeak
import Submission.CapBallsFE

/-! # Closing the contradiction from the finite and eventual graph/order conclusions -/
open Finset Filter SimpleGraph
open scoped Classical

namespace Erdos713.Endpoint

/-- The precise part of the graph-stage output used along the off-dyadic sequence.
The graph and all thresholds except the host order are fixed in advance of the eventual claim. -/
abbrev QuotGraphRule := ∀ {ξ η K : ℝ}, 0 < ξ → ξ ≤ 1/1000 → 4000*ξ ≤ η → 0 < K →
  ∀ {m : ℕ} (_hm : 25 ≤ m) (hm3 : 3 ≤ m), 50 ≤ CapBallsFE.densityTol ξ * ((4*m:ℕ):ℝ) →
  ∀ N₀ : ℕ, ∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Fin n),
    (WPeak.F m hm3).Free G ∧ (∀ v, (G.degree v : ℝ) ≤ K*Real.sqrt n) →
    (1-CapBallsFE.densityTol ξ)*n*Real.sqrt (((4*m : ℕ) : ℝ)*n) ≤ 2*(#G.edgeFinset : ℝ) →
    ∃ (C : Finset (Fin n)) (Q : C → C → Prop), N₀ ≤ C.card ∧ 0 < C.card ∧
      (9/10:ℝ)*n ≤ (4*m:ℕ)*(C.card:ℝ) ∧ ((4*m:ℕ):ℝ)*C.card ≤ (11/10:ℝ)*n ∧
      (1-η)*C.card*Real.sqrt C.card ≤ QuotTail.edgeMass Q univ univ ∧
      (QuotTail.tailMass Q 1 : ℝ) ≤ η*C.card^2 ∧ (QuotTail.tailMass (Function.swap Q) 1 : ℝ) ≤ η*C.card^2 ∧
      ¬ClanLift.Hosted (@WPattern.Inc m) Q

/-- Finitary parameter selection: order tolerance `η` first, then ball accuracy `ξ`, then
pattern size `m` with `50 ≤ densityTol ξ * (4m)`. The dyadic construction uses one fewer
clone, `4m-1`, and gives strict slack in the bounded degree argument. -/
theorem not_universal_of_rules (hq : QuotOrderRule) (hg : QuotGraphRule) : ¬ UniversalLaw := by
  classical
  obtain ⟨η,hη,orde⟩ := hq
  let ξ : ℝ := min (1/1000) (η/4000)
  have hξ : 0 < ξ := lt_min (by norm_num) (by positivity)
  have hξ' : ξ ≤ 1/1000 := min_le_left ..
  have hξη : 4000*ξ ≤ η := by have : ξ ≤ η/4000 := min_le_right ..; linarith
  let ε := CapBallsFE.densityTol ξ
  have hε : 0 < ε := CapBallsFE.tol_pos hξ
  have hε' : ε < 1 := (CapBallsFE.tol_le hξ.le (by linarith)).trans_lt (by linarith)
  obtain ⟨m',hm'⟩ := exists_nat_ge (50 / ε)
  let m := max 25 m'
  have hm : 25 ≤ m := le_max_left ..
  have hm3 : 3 ≤ m := by omega
  have ht : 50 ≤ ε * ((4*m:ℕ):ℝ) := by
    apply (div_le_iff₀' hε).mp
    apply hm'.trans
    exact_mod_cast (show m' ≤ 4*m from (le_max_right 25 m').trans (by change m ≤ 4*m; omega))
  obtain ⟨N₀,cert⟩ := orde m
  have hpos : 0 < 4*m-1 := by omega
  have hpeak := PowerBridge.peak_of_dyadic_count (g:=fun n => extremalNumber n (WPeak.F m hm3)) hpos (WPeak.F_peak hm3)
  apply not_all_of_certificates (F := WPeak.F m hm3) (t := 4*m)
    (PortGraph.bipartite (@WPattern.Inc m) (WPattern.slot hm3)) (PortGraph.two_edges (@WPattern.Inc m) (WPattern.slot hm3) (by omega)) (by omega) hpeak
    (show 1 ≤ ε*((4*m:ℕ):ℝ) by linarith) hε'
  intro K hK
  filter_upwards [hg hξ hξ' hξη hK hm hm3 ht N₀] with n h G hFree hDeg hFlags
  obtain ⟨C,Q,hC0,hC1,hlo,hhi,hE,hT,hT',hno⟩ := h G ⟨hFree,hDeg⟩ hFlags
  obtain ⟨d,hd₁,hd₂,b,j,hb,h₁,h₂⟩ := cert Q C.card (Fintype.card_coe _) hC0 hC1 hE hT hT' hno
  exact ⟨⟨C.card,d,b,j,hC1,hlo,hhi,hd₁,hd₂,hb,h₁,h₂⟩⟩

end Erdos713.Endpoint

#print axioms Erdos713.Endpoint.not_universal_of_rules
