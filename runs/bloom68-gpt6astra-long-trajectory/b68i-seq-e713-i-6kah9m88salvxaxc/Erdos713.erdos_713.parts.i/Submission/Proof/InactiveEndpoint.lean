import Submission.Proof.InactiveCanonical
import Submission.Proof.InactiveInput

/-! Canonical active/inactive paid decomposition, from the ACTUAL fixed-input
CoreBridge theorem. No mixed criterion or positive-core oracle is a premise.
Parameter order: D, sigma, original M, then k (and external u), then ONE
uniform order cutoff, then any host on its original finite carrier. -/
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
namespace InactiveGrid
open Finset SimpleGraph Balance713
open scoped Classical
universe u
noncomputable section

/-- The original-carrier square cap is nonnegative even at order zero.
The asymptotic theorems below explicitly ensure positive order. -/
lemma cap_nonneg (k : ℝ) (hk : 0 ≤ k) (n : ℕ) : 0 ≤ k/Real.sqrt n :=
  div_nonneg hk (Real.sqrt_nonneg _)

/-- The actual greedy pack on the CANONICAL inactive graph. -/
def canonicalPack {V : Type u} [Fintype V] (G B : SimpleGraph V) (k : ℝ) (hk : 0 ≤ k) :
    SquareWeight (inactive G) :=
  greedyPack (inactive G) B (k/Real.sqrt (Fintype.card V)) (cap_nonneg k hk _)

/-- The actual paid physical cut; no selection of a different active graph. -/
def paidCut {V : Type u} [Fintype V] (G B : SimpleGraph V) (k : ℝ) (hk : 0 ≤ k) :
    Finset (Sym2 V) :=
  saturatedCut (inactive G) B (k/Real.sqrt (Fintype.card V)) (cap_nonneg k hk _)

/-- Strong uniform version: N is even independent of the admissible external
u. The core call is at sigma0=sigma/2, accuracy 1/2, original M, and then k. -/
theorem uniform_greedy_mass_bound (D σ : ℝ) (hD : 0 < D) (hσ : 0 < σ)
    (M : ℝ) (hM : 0 < M) (k : ℝ) (hk : 0 < k) :
    ∃ N : ℕ, 1 ≤ N ∧ (∀ n : ℕ, N ≤ n → k/Real.sqrt n ≤ 1/4) ∧
      ∀ (u : ℝ), 0 ≤ u → u ≤ σ/(2240*D*k) → u ≤ 2/(k*M) →
        ∀ (V : Type u) [Fintype V] (G B : SimpleGraph V), N ≤ Fintype.card V →
          F160.graph.Free G →
          (∀ x, (G.degree x:ℝ) ≤ D*Real.sqrt (Fintype.card V)) →
          SingleWeak.OffBMesocap G (B.edgeFinset : Set (Sym2 V))
            (u*Real.sqrt (Fintype.card V)) →
          (canonicalPack G B k hk.le).mass < σ*Retune713.scale (Fintype.card V) := by
  obtain ⟨T,hT⟩ := CoreBridge.uniform_near_full_core.{u} D (σ/2) hD (by positivity) M hM k hk
  obtain ⟨Ncore,_,hcore⟩ := hT (1/2) (by norm_num)
  obtain ⟨Nsqrt,hNsqrt,hsqrt⟩ := Subdivision.exists_order_sqrt_gt (4*k)
  refine ⟨max Ncore Nsqrt,hNsqrt.trans (le_max_right _ _),?_,?_⟩
  · intro n hn
    have hs := hsqrt n ((le_max_right _ _).trans hn)
    have hp : 0 < Real.sqrt n := lt_trans (by positivity : 0 < 4*k) hs
    apply (div_le_iff₀ hp).mpr
    linarith
  · intro u hu huβ huM V _ G B hn hf hd hmeso
    apply lt_of_not_ge
    intro hmass
    have hnp : 0 < Fintype.card V :=
      lt_of_lt_of_le (by omega : 0 < Nsqrt) ((le_max_right _ _).trans hn)
    obtain ⟨I⟩ := exists_greedy_entry (inactive_le G) hD hσ hk hu hM hnp hf hd hmeso huβ huM
      (cap_nonneg k hk.le _) hmass
    obtain ⟨E⟩ := hcore V (inactive G) I.funds.pack (fun _ => 1)
      ((le_max_left _ _).trans hn) I.input
    exact endpoint_impossible_on_inactive E

lemma scale_div_square_cap {σ k : ℝ} (hk : 0 < k) {n : ℕ} (hn : 0 < n) :
    (σ*Retune713.scale n)/(k/Real.sqrt n) = σ*(n:ℝ)^2/k := by
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  calc
    _ = σ*(n:ℝ)*(Real.sqrt n*Real.sqrt n)/k := by
      dsimp [Retune713.scale]
      field_simp
    _ = _ := by rw [← sq,Real.sq_sqrt (Nat.cast_nonneg n)]; ring

/-- The conclusion keeps one ambient G, one canonical T, and all original
vertices, including isolates. Only C is paid. `grids` is in the unchanged G,
not an unsupported claim about witnesses in G minus the cut. -/
structure PaidInactiveCut {V : Type u} [Fintype V] (G B : SimpleGraph V)
    (σ k : ℝ) (C : Finset (Sym2 V)) : Prop where
  cut_subset : C ⊆ (inactive G).edgeFinset
  cut_bill : (C.card:ℝ) ≤ 16*σ*Retune713.scale (Fintype.card V)
  inactive_count : (L ((inactive G).deleteEdges C) B:ℝ) ≤ σ*(Fintype.card V:ℝ)^2/k
  active_preserved : active G ≤ G.deleteEdges C
  grids : Coverage.Grids (active G) G
  residual_eq : (G.deleteEdges C) \ active G = (inactive G).deleteEdges C

/-- MAIN: D,sigma, original M, THEN k and admissible external u, THEN a
host-uniform N. No assumptions about clustering, a positive core, an incoming
optimizer, mixed coverage, or R114 are present. The cut is the specified
saturated cut of the once-square greedy pack on G minus its canonical T. -/
theorem canonical_inactive_paid_cut (D σ : ℝ) (hD : 0 < D) (hσ : 0 < σ)
    (M : ℝ) (hM : 0 < M) (k : ℝ) (hk : 0 < k)
    (u : ℝ) (hu : 0 ≤ u) (huβ : u ≤ σ/(2240*D*k)) (huM : u ≤ 2/(k*M)) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ (V : Type u) [Fintype V] (G B : SimpleGraph V),
      N ≤ Fintype.card V → F160.graph.Free G →
      (∀ x, (G.degree x:ℝ) ≤ D*Real.sqrt (Fintype.card V)) →
      SingleWeak.OffBMesocap G (B.edgeFinset : Set (Sym2 V))
        (u*Real.sqrt (Fintype.card V)) →
      PaidInactiveCut G B σ k (paidCut G B k hk.le) := by
  obtain ⟨N,hN,hcap,hmass⟩ := uniform_greedy_mass_bound.{u} D σ hD hσ M hM k hk
  refine ⟨N,hN,?_⟩
  intro V _ G B hn hf hd hmeso
  have hnpos : 0 < Fintype.card V := lt_of_lt_of_le (by omega : 0 < N) hn
  have hb : 0 < k/Real.sqrt (Fintype.card V) :=
    div_pos hk (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hnpos))
  have hm := hmass u hu huβ huM V G B hn hf hd hmeso
  have hc : paidCut G B k hk.le ⊆ (inactive G).edgeFinset := saturatedCut_subset _ _ _ _
  refine {
    cut_subset := hc
    cut_bill := ?_
    inactive_count := ?_
    active_preserved := active_le_delete hc
    grids := active_grids G
    residual_eq := inactive_after_cut G _ }
  · calc
      _ ≤ 16*(canonicalPack G B k hk.le).mass := saturated_bill _ _ _ _ (hcap _ hn)
      _ ≤ 16*σ*Retune713.scale (Fintype.card V) := by linarith
  · calc
      _ ≤ (canonicalPack G B k hk.le).mass/(k/Real.sqrt (Fintype.card V)) :=
        residual_count (inactive G) B _ hb
      _ ≤ (σ*Retune713.scale (Fintype.card V))/(k/Real.sqrt (Fintype.card V)) :=
        div_le_div_of_nonneg_right hm.le hb.le
      _ = _ := scale_div_square_cap hk hnpos

/-- Expanded public statement, with the actual C exhibited and the exact
canonical T unchanged. The entire result is an ordinary kernel theorem. -/
theorem canonical_active_inactive (D σ : ℝ) (hD : 0 < D) (hσ : 0 < σ)
    (M : ℝ) (hM : 0 < M) (k : ℝ) (hk : 0 < k)
    (u : ℝ) (hu : 0 ≤ u) (huβ : u ≤ σ/(2240*D*k)) (huM : u ≤ 2/(k*M)) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ (V : Type u) [Fintype V] (G B : SimpleGraph V),
      N ≤ Fintype.card V → F160.graph.Free G →
      (∀ x, (G.degree x:ℝ) ≤ D*Real.sqrt (Fintype.card V)) →
      SingleWeak.OffBMesocap G (B.edgeFinset : Set (Sym2 V))
        (u*Real.sqrt (Fintype.card V)) →
      ∃ C : Finset (Sym2 V), C = paidCut G B k hk.le ∧
        C ⊆ (G \ active G).edgeFinset ∧
        (C.card:ℝ) ≤ 16*σ*(Fintype.card V:ℝ)*Real.sqrt (Fintype.card V) ∧
        (L ((G.deleteEdges C) \ active G) B:ℝ) ≤ σ*(Fintype.card V:ℝ)^2/k ∧
        active G ≤ G.deleteEdges C ∧ Coverage.Grids (active G) G := by
  obtain ⟨N,hN,h⟩ := canonical_inactive_paid_cut.{u} D σ hD hσ M hM k hk u hu huβ huM
  refine ⟨N,hN,?_⟩
  intro V _ G B hn hf hd hmeso
  have H := h V G B hn hf hd hmeso
  refine ⟨paidCut G B k hk.le,rfl,?_,?_,?_,H.active_preserved,H.grids⟩
  · intro e he
    simpa only [mem_edgeFinset,inactive] using H.cut_subset he
  · simpa only [Retune713.scale,mul_assoc] using H.cut_bill
  · rw [H.residual_eq]
    exact H.inactive_count

end
end InactiveGrid
