import Submission.Proof.RetuneTail

/-! Unconditional R134 §§1–7 normalization FROM THE ACTUAL INPUT, and actual
fixed-iteration R114 composition (§10). Original Erdős713 remains unresolved.
No chronological-cycle, robust both-current-core, or joint-source theorem is assumed. -/
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
namespace Retune713
open Finset SimpleGraph Filter
open scoped Classical Topology
universe u
variable {V : Type u} [Fintype V]
attribute [local instance] Classical.propDecidable
noncomputable section

/-- Domination is ONLY for the computed PRE-GIBBS old pack. -/
theorem oldPack_root_mono {J : SimpleGraph V} (v : Balance713.SquareWeight J) (u₀ : ℝ)
    (C : Finset (Sym2 V)) (p : Sym2 V) (y : V) :
    (toBalance (oldPack v u₀ C)).q p y ≤ v.q p y :=
  (toSector v).q_host_mono (toSector (toBalance (oldPack v u₀ C))) (J0_le v u₀ C)
    (fun q _ => oldPack_weight_le v u₀ C q) p y

namespace Normalization
variable {J : SimpleGraph V} {v : Balance713.SquareWeight J} {D σ₀ k u₀ : ℝ}
    (O : Normalization J v D σ₀ k u₀)

include O in
theorem frozen_maxDegree : (frozen J u₀).maxDegree ≤ K D u₀ :=
  SimpleGraph.maxDegree_le_of_forall_degree_le _ _ O.frozen_degree

theorem edge_interval {a : Sym2 V → ℝ} (I : Input J v D σ₀ k a)
    (x y : V) (he : O.host.Adj x y) :
    theta D σ₀ ≤ O.pack.edgeLoad s(x,y) ∧ O.pack.edgeLoad s(x,y) ≤ 1/2 := by
  have hp : 0 < O.pack.edgeLoad s(x,y) := by
    rw [O.pack.edgeLoad_mk (x,y)]
    exact (O.residual.host_support x y).mp he
  exact ⟨O.residual.edge_floor _ hp,(O.budget _).trans (I.load_cap _)⟩

theorem active_vertex_floor (x : V) (hx : ∃ y, O.host.Adj x y) :
    vertexFloor σ₀*Real.sqrt (Fintype.card V) ≤ O.residual.pack.vertexLoad x := by
  obtain ⟨y,hy⟩ := hx
  have hp : 0 < O.residual.pack.load (x,y) := (O.residual.host_support x y).mp hy
  have hv : O.residual.pack.load (x,y) ≤ O.residual.pack.vertexLoad x :=
    single_le_sum (fun z _ => O.residual.pack.load_nonneg (x,z)) (mem_univ y)
  exact O.residual.vertex_floor x (hp.trans_le hv)

theorem off_B_codegree (x z : V) (hne : x ≠ z) (hB : s(x,z) ∉ (frozen J u₀).edgeFinset) :
    (Gibbs713.codegree O.host x z:ℝ) < u₀*Real.sqrt (Fintype.card V) :=
  off_frozen_codegree_real O.host_le u₀ x z hne hB

theorem final_family_closed :
    Gibbs713.allowedSquares O.host (frozen J u₀).edgeFinset = O.trace.family := by
  change Gibbs713.allowedSquares O.residual.host (frozen J u₀).edgeFinset = O.trace.family
  rw [O.trace.host_eq]
  exact O.trace.closed

/-- Complementarity is ONLY against the post-star old budgets, BEFORE pruning. -/
theorem intermediate_complementarity (e : Sym2 V) :
    O.product.multiplier e*((oldPack v u₀ O.cut).edgeLoad e-O.product.pack.edgeLoad e) = 0 :=
  O.product.complementary e

theorem cut_packing_cost : (vB v u₀).mass - (oldPack v u₀ O.cut).mass ≤
    σ₀*scale (Fintype.card V)/16 := by linarith [O.cut_mass_bill,O.cut_cost]

theorem full_root_formula (x z y : V) (hxz : x ≠ z) (hp : ¬(frozen J u₀).Adj x z) :
    O.pack.q s(x,z) y = (k/Real.sqrt (Fintype.card V))*rootAtom O.host O.residual.factor x z y *
      (WeakSector.pairZ O.host O.residual.factor x z -
        ∑ t ∈ holes (frozen J u₀) y, rootAtom O.host O.residual.factor x z t) :=
  Product.root_formula O.residual x z y hxz hp

theorem full_hole_cap (x z y : V) :
    (∑ t ∈ holes (frozen J u₀) y, rootAtom O.host O.residual.factor x z t) ≤ 10 :=
  hole_sum_le _ _ _ (fun e => (O.residual.factor_pos e).le) O.residual.factor_le_one O.ball_cap x z y

theorem physical_B_bill : StarRetune134.physicalBCharge O.host (frozen J u₀) ≤
    9*(O.host.edgeFinset.card:ℝ) := StarRetune134.physical_charge_bound O.local_degree

theorem external_used_ball_cost (x : V) (U F : Finset V) (hU : U ⊆ O.host.neighborFinset x) :
    (U ∩ F.biUnion (MaskCleanup.closedHBall (frozen J u₀) 2)).card ≤ 10*F.card :=
  StarRetune134.external_used_ball_cost O.ball_cap x U F hU

end Normalization

/-- Constructed output. Its normalization retains the original input, frozen B,
the actual star cut, computed old support, Gibbs multipliers and complete product,
and the actual closed-pruning family and fired triggers, all on the original V. -/
structure Endpoint (J : SimpleGraph V) (v : Balance713.SquareWeight J)
    (D σ₀ k M : ℝ) (a : Sym2 V → ℝ) (T : Schedule.{u} D σ₀ k) where
  input_provenance : Input J v D σ₀ k a
  normalization : Normalization J v D σ₀ k (T.cap (T.index (Fintype.card V)))
  funds : Balance713.FundedPack normalization.host (k/Real.sqrt (Fintype.card V)) M
  pack_eq : funds.pack = normalization.pack
  balanced : ∀ p y, funds.mu (p,y) = normalization.pack.q p y/2
  tight : funds.Tight
  one_activity : ∀ e, Balance713.activity funds.pack funds.mu e = 2*normalization.pack.edgeLoad e
  original_activity : ∀ e, Balance713.activity funds.pack funds.mu e ≤ a e
  index_guard : 320 ≤ T.index (Fintype.card V)
  cap_positive : 0 < T.cap (T.index (Fintype.card V))
  high_guard : 20 ≤ highThreshold (Fintype.card V)
  width_lt_high : (T.index (Fintype.card V):ℝ) < highThreshold (Fintype.card V)
  single_bound : normalization.singleMass (T.index (Fintype.card V))/normalization.pack.mass ≤
    1/(T.index (Fintype.card V):ℝ)
  root_bound : ∀ p y, normalization.pack.q p y ≤ k*T.cap (T.index (Fintype.card V))
  beta_cap : normalization.pack.beta ≤ k*T.cap (T.index (Fintype.card V))/theta D σ₀
  beta_bound : normalization.pack.beta ≤ T.betaEnvelope (Fintype.card V)
  high_degree : ∀ x, ((normalization.high (highThreshold (Fintype.card V))).degree x:ℝ) ≤
    (D/k)*(Fintype.card V:ℝ)^(2/568:ℝ)
  high_payment : normalization.highDemand (highThreshold (Fintype.card V)) ≤
    280*normalization.pack.beta*normalization.pack.mass +
    (87/4:ℝ)*(Fintype.card V:ℝ)*((highCap D k (Fintype.card V)).choose 71:ℝ)
  high_relative_beta : normalization.highDemand (highThreshold (Fintype.card V))/normalization.pack.mass ≤
    280*normalization.pack.beta + highError D σ₀ k (Fintype.card V)
  high_relative_cap : normalization.highDemand (highThreshold (Fintype.card V))/normalization.pack.mass ≤
    280*(k*T.cap (T.index (Fintype.card V))/theta D σ₀) + highError D σ₀ k (Fintype.card V)
  high_relative : normalization.highDemand (highThreshold (Fintype.card V))/normalization.pack.mass ≤
    T.highEnvelope (Fintype.card V)
  coverage : normalization.bothBadMass (T.index (Fintype.card V))
      (highThreshold (Fintype.card V))/normalization.pack.mass ≤ T.coverageEnvelope (Fintype.card V)

/-- MAIN. D,σ₀ fixed, THEN original M, THEN k, THEN the uniform schedule/cutoff,
THEN the actual balanced host input. No normalization output is a premise. -/
theorem star_retuning_both_mid_endpoint (D σ₀ : ℝ) (hD : 0 < D) (hσ : 0 < σ₀)
    (M : ℝ) (hM : 0 < M) (k : ℝ) (hk : 0 < k) :
    ∃ T : Schedule.{u} D σ₀ k, ∃ N : ℕ, T.N 320 ≤ N ∧
      ∀ (V : Type u) [Fintype V] (J : SimpleGraph V) (v : Balance713.SquareWeight J)
        (a : Sym2 V → ℝ), N ≤ Fintype.card V → Input J v D σ₀ k a →
        Nonempty (Endpoint J v D σ₀ k M a T) := by
  obtain ⟨T,N,hN,hconstruct⟩ := uniform_retuning.{u} D σ₀ hD hσ M hM k hk
  refine ⟨T,N,hN,?_⟩
  intro V _ J v a hn I
  have hn1 := hN.trans hn
  have hnp : 0 < Fintype.card V := lt_of_lt_of_le (by have := T.le_N 320; omega) hn1
  have hm := T.index_positive hn1
  have hu := (T.choice _).cap_pos hm
  obtain ⟨hhigh,hwidth⟩ := T.high_guards hn1
  obtain ⟨O,F,hpack,hbal,ht,hact,hdom,hw,hβ⟩ := hconstruct V J v a hn I
  exact ⟨⟨I,O,F,hpack,hbal,ht,hact,hdom,hm,hu,hhigh,hwidth,hw,
    O.q_bound hk hnp hu,O.beta_bound hD hσ hk hnp hu,hβ,
    O.high_endpoint_degree I hk hnp hhigh,O.high_endpoint_payment I hk hnp hhigh,
    O.high_relative_beta I hD hσ hk hnp hhigh,O.high_relative_cap I hD hσ hk hnp hu hhigh,
    scheduled_high_bound T I hD hσ hk hn1 O,scheduled_coverage_bound T I hD hσ hk hn1 O⟩⟩

/-- ACTUAL R114 composition. r is fixed BEFORE original M,k. The explicit
funded-mass and edge-density branch is RETAINED, not claimed universally.
The intermediate balanced fund parameter need not equal original M. -/
theorem star_retuning_from_R114
    (D σ₀ : ℝ) (hD : 0 < D) (hσ : 0 < σ₀)
    (R ε : ℝ) (hR : 8 ≤ R) (hε : 0 < ε) (hεsmall : ε ≤ 1/2240)
    (r : ℕ) (hr : 1 ≤ r) (hchoice : 8*R/ε ≤ (2:ℝ)^r)
    (M : ℝ) (hM : 0 < M) (hMlarge : (2:ℝ)^(3*r*2^r) ≤ M)
    (k : ℝ) (hk : 0 < k) :
    ∃ T : Schedule.{u} D σ₀ k, ∃ N : ℕ, T.N 320 ≤ N ∧
      ∀ (V : Type u) [Fintype V] (J : SimpleGraph V)
        (F : Balance713.FundedPack J (2*(k/Real.sqrt (Fintype.card V))) M),
        N ≤ Fintype.card V → F.Tight → 0 < F.pack.mass →
        (J.edgeFinset.card:ℝ) ≤ R*F.pack.mass → F160.graph.Free J →
        (∀ x, (J.degree x:ℝ) ≤ D*Real.sqrt (Fintype.card V)) →
        σ₀*scale (Fintype.card V) ≤ Balance713.lambda^r*F.pack.mass/8 →
      ∃ B : Balance713.FundedPack J ((2*(k/Real.sqrt (Fintype.card V)))/2)
          (2/(ε*Balance713.theta r R)),
        B.Tight ∧ (∀ p y, B.mu (p,y) = B.pack.q p y/2) ∧
        Input J B.pack D σ₀ k (Balance713.activity F.pack F.mu) ∧
        (∀ e, Balance713.activity B.pack B.mu e = 2*B.pack.edgeLoad e) ∧
        Balance713.lambda^r*F.pack.mass/8 ≤ B.pack.mass ∧
        Nonempty (Endpoint J B.pack D σ₀ k M (Balance713.activity F.pack F.mu) T) := by
  obtain ⟨T,N,hN,hconstruct⟩ := star_retuning_both_mid_endpoint.{u} D σ₀ hD hσ M hM k hk
  refine ⟨T,N,hN,?_⟩
  intro V _ J F hn ht hS he hf hdeg hdensity
  have hnp : 0 < Fintype.card V := lt_of_lt_of_le
    (by have := T.le_N 320; omega : 0 < N) hn
  obtain ⟨B,hBt,hbal,I,hact,hm⟩ := exists_input_from_R114 R ε hR hε hεsmall r hr hchoice
    M hMlarge k D σ₀ hk hσ J hnp F ht hS he hf hdeg hdensity
  exact ⟨B,hBt,hbal,I,hact,hm,hconstruct V J B.pack (Balance713.activity F.pack F.mu) hn I⟩

/-- Uniform little-o, with one cutoff for ALL hosts and their actual inputs,
and with newly constructed same-M balanced funds retained in each endpoint. -/
theorem star_retuning_uniform_small_error (D σ₀ : ℝ) (hD : 0 < D) (hσ : 0 < σ₀)
    (M : ℝ) (hM : 0 < M) (k : ℝ) (hk : 0 < k) :
    ∃ T : Schedule.{u} D σ₀ k, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, T.N 320 ≤ N ∧
      ∀ (V : Type u) [Fintype V] (J : SimpleGraph V) (v : Balance713.SquareWeight J)
        (a : Sym2 V → ℝ), N ≤ Fintype.card V → Input J v D σ₀ k a →
      ∃ E : Endpoint J v D σ₀ k M a T,
        E.normalization.pack.beta ≤ ε ∧
        (E.normalization.singleMass (T.index (Fintype.card V))+
          E.normalization.highDemand (highThreshold (Fintype.card V)))/E.normalization.pack.mass ≤ ε ∧
        E.normalization.bothBadMass (T.index (Fintype.card V))
          (highThreshold (Fintype.card V))/E.normalization.pack.mass ≤ ε ∧
        (1-ε)*E.normalization.pack.mass ≤ E.normalization.bothMidMass
          (T.index (Fintype.card V)) (highThreshold (Fintype.card V)) := by
  obtain ⟨T,N₀,hN₀,hconstruct⟩ := star_retuning_both_mid_endpoint.{u} D σ₀ hD hσ M hM k hk
  refine ⟨T,?_⟩
  intro ε hε
  have hb := T.betaEnvelope_tendsto.eventually (eventually_lt_nhds hε)
  have hc := T.coverageEnvelope_tendsto.eventually (eventually_lt_nhds hε)
  obtain ⟨Nε,hNε⟩ := eventually_atTop.1 (hb.and hc)
  refine ⟨max N₀ Nε,hN₀.trans (le_max_left _ _),?_⟩
  intro V _ J v a hn I
  obtain ⟨E⟩ := hconstruct V J v a ((le_max_left N₀ Nε).trans hn) I
  obtain ⟨hβ,hc⟩ := hNε _ ((le_max_right N₀ Nε).trans hn)
  have hbad := E.coverage.trans hc.le
  refine ⟨E,E.beta_bound.trans hβ.le,?_,hbad,?_⟩
  · rw [add_div]
    exact (add_le_add E.single_bound E.high_relative).trans hc.le
  · have hnp : 0 < Fintype.card V := lt_of_lt_of_le
      (by have := T.le_N 320; omega : 0 < T.N 320) ((hN₀.trans (le_max_left _ _)).trans hn)
    have hm : 0 < E.normalization.pack.mass := lt_of_lt_of_le
      (by dsimp [sigma,scale]; positivity : 0 < sigma σ₀*scale (Fintype.card V)) E.normalization.mass
    have hh := (div_le_iff₀ hm).mp hbad
    linarith [E.normalization.both_mass_split (T.index (Fintype.card V)) (highThreshold (Fintype.card V))]

end
end Retune713
