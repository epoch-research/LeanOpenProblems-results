import Submission.Proof.CoreBridgeSchedule

/-! ONE clean kernel endpoint: actual input → NEW star-before-Gibbs retuning
→ actual whole-square chronology → near-full ClosedPhysicalCore.
Original Erdős713 and joint F160 selection remain unresolved. -/
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
namespace CoreBridge
open Finset SimpleGraph Balance713 Filter
open scoped Classical Topology
universe u
variable {V : Type u} [Fintype V]
attribute [local instance] Classical.propDecidable
noncomputable section

/-- Every constituent shares V (including isolates), original n, one frozen B,
one activity and original M. The reference S is retuning.normalization.pack.mass.
The current pack is literally that reference restricted by core.physical.mask. -/
structure Endpoint (J : SimpleGraph V) (v : SquareWeight J)
    (D σ₀ k M : ℝ) (a0 : Sym2 V → ℝ) (T : Retune713.Schedule.{u} D σ₀ k) (ε : ℝ) where
  retuning : Retune713.Endpoint J v D σ₀ k M a0 T
  reference_input : SquareCore.Input retuning.normalization.host
    (Retune713.frozen J (T.cap (T.index (Fintype.card V))))
    retuning.normalization.pack retuning.normalization.residual.factor
    D k (Retune713.sigma σ₀) (Retune713.theta D σ₀) (Retune713.vertexFloor σ₀) a0
  core : SquareCore.ChronologicalCore retuning.normalization.host
    (Retune713.frozen J (T.cap (T.index (Fintype.card V))))
    retuning.normalization.pack retuning.normalization.residual.factor
    D k (Retune713.sigma σ₀) (Retune713.theta D σ₀) (Retune713.vertexFloor σ₀)
    (T.index (Fintype.card V)) a0
  near_full : (1-ε)*retuning.normalization.pack.mass ≤
    (retuning.normalization.pack.restrict core.physical.mask).mass
  beta_small : retuning.normalization.pack.beta ≤ ε
  funds : FundedPack retuning.normalization.host (k/Real.sqrt (Fintype.card V)) M
  pack_eq : funds.pack = retuning.normalization.pack.restrict core.physical.mask
  balanced : ∀ p y, funds.mu (p,y) = (retuning.normalization.pack.restrict core.physical.mask).q p y/2
  tight : funds.Tight
  one_activity : ∀ e, activity funds.pack funds.mu e =
    2*(retuning.normalization.pack.restrict core.physical.mask).edgeLoad e
  original_activity : ∀ e, activity funds.pack funds.mu e ≤ a0 e

/-- Pointwise construction on the actual retuning output, with only the
explicit numeric finite guards. All square-core entry fields are derived. -/
theorem endpoint_of_retuning {J : SimpleGraph V} {v : SquareWeight J}
    {D σ₀ k M ε : ℝ} {a0 : Sym2 V → ℝ} {T : Retune713.Schedule.{u} D σ₀ k}
    (E : Retune713.Endpoint J v D σ₀ k M a0 T)
    (hD : 0 < D) (hσ : 0 < σ₀) (hk : 0 < k) (hM : 0 < M)
    (hn : 0 < Fintype.card V) (hg : Schedule.Guards T ε (Fintype.card V)) :
    Nonempty (Endpoint J v D σ₀ k M a0 T ε) := by
  let O := E.normalization
  have I := Normalization.squareInput O E.input_provenance hD hσ hk hn
  have hmid : SquareCore.midError O.pack
      (Retune713.frozen J (T.cap (T.index (Fintype.card V)))) O.residual.factor
      (T.index (Fintype.card V)) (SquareCore.high (Fintype.card V)) ≤
        T.coverageEnvelope (Fintype.card V)*O.pack.mass := by
    rw [Normalization.midError_eq,high_eq]
    exact (div_le_iff₀ I.mass_pos).mp E.coverage
  have hm8 : SquareCore.midError O.pack
      (Retune713.frozen J (T.cap (T.index (Fintype.card V)))) O.residual.factor
      (T.index (Fintype.card V)) (SquareCore.high (Fintype.card V)) ≤ O.pack.mass/8 := by
    have hh := mul_le_mul_of_nonneg_right hg.coverage_small O.pack.mass_nonneg
    linarith only [hmid,hh]
  obtain ⟨K⟩ := SquareCore.exists_chronological_core I
    (Nat.cast_le.mpr E.index_guard) E.width_lt_high hm8 hg.geometry_small hg.wide hg.large
  have hloss : O.pack.mass-(O.pack.restrict K.physical.mask).mass ≤ ε*O.pack.mass := by
    calc
      _ ≤ (9/7:ℝ)*(SquareCore.midError O.pack
          (Retune713.frozen J (T.cap (T.index (Fintype.card V)))) O.residual.factor
          (T.index (Fintype.card V)) (SquareCore.high (Fintype.card V)) +
            Schedule.geometryEnvelope T (Fintype.card V)*O.pack.mass) := K.loss_estimate
      _ ≤ (9/7:ℝ)*(T.coverageEnvelope (Fintype.card V)*O.pack.mass +
            Schedule.geometryEnvelope T (Fintype.card V)*O.pack.mass) := by
        gcongr
      _ = Schedule.lossEnvelope T (Fintype.card V)*O.pack.mass := by
        unfold Schedule.lossEnvelope
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hg.loss_small O.pack.mass_nonneg
  let F := Retuned.maskedFunds E K.physical.mask hk hM
  refine ⟨{
    retuning := E
    reference_input := I
    core := K
    near_full := by linarith only [hloss]
    beta_small := E.beta_bound.trans hg.beta_small
    funds := F
    pack_eq := rfl
    balanced := fun _ _ => rfl
    tight := Retuned.maskedFunds_tight E K.physical.mask hk hM
    one_activity := (O.pack.restrict K.physical.mask).balanced_activity
    original_activity := K.physical.activity }⟩

/-- MAIN: D, sigma0, original M, then k; one REAL schedule T; then any
accuracy ε>0 and one cutoff N for ALL physical hosts and ACTUAL fixed-balanced
inputs. Neither a ledger nor a geometry/core oracle occurs among the premises. -/
theorem uniform_near_full_core (D σ₀ : ℝ) (hD : 0 < D) (hσ : 0 < σ₀)
    (M : ℝ) (hM : 0 < M) (k : ℝ) (hk : 0 < k) :
    ∃ T : Retune713.Schedule.{u} D σ₀ k, ∀ ε : ℝ, 0 < ε →
      ∃ N : ℕ, T.N 320 ≤ N ∧
        ∀ (V : Type u) [Fintype V] (J : SimpleGraph V) (v : SquareWeight J)
          (a0 : Sym2 V → ℝ), N ≤ Fintype.card V → Retune713.Input J v D σ₀ k a0 →
          Nonempty (Endpoint J v D σ₀ k M a0 T ε) := by
  obtain ⟨T,N₀,hN₀,hconstruct⟩ := Retune713.star_retuning_both_mid_endpoint.{u}
    D σ₀ hD hσ M hM k hk
  refine ⟨T,?_⟩
  intro ε hε
  obtain ⟨Nε,hNε⟩ := eventually_atTop.mp (Schedule.eventual_guards T hD hσ hk ε hε)
  refine ⟨max N₀ Nε,hN₀.trans (le_max_left _ _),?_⟩
  intro V _ J v a0 hn I
  have hn₀ := (le_max_left N₀ Nε).trans hn
  have hnp : 0 < Fintype.card V := lt_of_lt_of_le
    (by have := T.le_N 320; omega : 0 < T.N 320) (hN₀.trans hn₀)
  obtain ⟨E⟩ := hconstruct V J v a0 hn₀ I
  exact endpoint_of_retuning E hD hσ hk hM hnp (hNε _ ((le_max_right N₀ Nε).trans hn))

/-- ACTUAL R114-funded branch. The iteration r is fixed BEFORE original M,
then k. All funded-mass, edge-density, source-free, physical degree and
post-r density premises remain explicit. Intermediate balancing M is NOT
silently identified with the original M used by the final current funds. -/
theorem uniform_near_full_core_from_R114
    (D σ₀ : ℝ) (hD : 0 < D) (hσ : 0 < σ₀)
    (R η : ℝ) (hR : 8 ≤ R) (hη : 0 < η) (hηsmall : η ≤ 1/2240)
    (r : ℕ) (hr : 1 ≤ r) (hchoice : 8*R/η ≤ (2:ℝ)^r)
    (M : ℝ) (hM : 0 < M) (hMlarge : (2:ℝ)^(3*r*2^r) ≤ M)
    (k : ℝ) (hk : 0 < k) :
    ∃ T : Retune713.Schedule.{u} D σ₀ k, ∀ ε : ℝ, 0 < ε →
      ∃ N : ℕ, T.N 320 ≤ N ∧
        ∀ (V : Type u) [Fintype V] (J : SimpleGraph V)
          (F : FundedPack J (2*(k/Real.sqrt (Fintype.card V))) M),
          N ≤ Fintype.card V → F.Tight → 0 < F.pack.mass →
          (J.edgeFinset.card:ℝ) ≤ R*F.pack.mass → F160.graph.Free J →
          (∀ x, (J.degree x:ℝ) ≤ D*Real.sqrt (Fintype.card V)) →
          σ₀*Retune713.scale (Fintype.card V) ≤ Balance713.lambda^r*F.pack.mass/8 →
        ∃ Q : FundedPack J ((2*(k/Real.sqrt (Fintype.card V)))/2)
            (2/(η*Balance713.theta r R)),
          Q.Tight ∧ (∀ p y, Q.mu (p,y) = Q.pack.q p y/2) ∧
          Retune713.Input J Q.pack D σ₀ k (activity F.pack F.mu) ∧
          (∀ e, activity Q.pack Q.mu e = 2*Q.pack.edgeLoad e) ∧
          Balance713.lambda^r*F.pack.mass/8 ≤ Q.pack.mass ∧
          Nonempty (Endpoint J Q.pack D σ₀ k M (activity F.pack F.mu) T ε) := by
  obtain ⟨T,hconstruct⟩ := uniform_near_full_core.{u} D σ₀ hD hσ M hM k hk
  refine ⟨T,?_⟩
  intro ε hε
  obtain ⟨N,hN,hcore⟩ := hconstruct ε hε
  refine ⟨N,hN,?_⟩
  intro V _ J F hn ht hS he hf hdeg hdensity
  have hnp : 0 < Fintype.card V := lt_of_lt_of_le
    (by have := T.le_N 320; omega : 0 < T.N 320) (hN.trans hn)
  obtain ⟨Q,hQt,hbal,I,hact,hm⟩ := Retune713.exists_input_from_R114
    R η hR hη hηsmall r hr hchoice M hMlarge k D σ₀ hk hσ J hnp F ht hS he hf hdeg hdensity
  exact ⟨Q,hQt,hbal,I,hact,hm,hcore V J Q.pack (activity F.pack F.mu) hn I⟩

end
end CoreBridge
