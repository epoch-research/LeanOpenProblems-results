import Submission.Proof.CoreExtras
import Mathlib

/-! # Closed BOTH-role actual square core

This package starts ONLY from `SquareCore.Input` and the displayed numeric
finite guards. It makes no Erdős 713 or F160 source-forcing assertion.
- True whole-square masks; original n, B, factors and references never reset.
- Chronological C6/C8 bills are proved from the rebuilt constant-256 bounds.
- Positive terminal marginals, both role degrees and fresh physical grids.
- No geometric/robust-core oracle is a premise of the endpoint below.
- The optional reserved-square 23/33 join is not an endpoint of this package.
-/
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
namespace SquareCore
open Finset SimpleGraph Balance713
open scoped Classical
universe u
variable {V : Type u} [Fintype V]
attribute [local instance] Classical.propDecidable
noncomputable section

/-- All fields are marginals, graphs, funds, or injections on the ORIGINAL
physical carrier. The only weight object is `w.restrict mask`. -/
structure ClosedPhysicalCore (G B : SimpleGraph V) (w : SquareWeight G)
    (t : Sym2 V → ℝ) (k θ d R : ℝ) (a0 : Sym2 V → ℝ) where
  mask : Finset (SquareKey V)
  mid : mask ⊆ midMask G B t R (high (Fintype.card V))
  mass : (17/32:ℝ)*w.mass ≤ (w.restrict mask).mass
  positive : 0 < (w.restrict mask).mass
  terminal : NumericalTerminal w alpha mask
  robust : Robust (w.restrict mask) B forbiddenBudget
  all_four : ∀ a c u z, 0 < (w.restrict mask).matrix s(a,c) s(u,z) →
    0 < (w.restrict mask).q s(a,c) u ∧ 0 < (w.restrict mask).q s(a,c) z ∧
    0 < (w.restrict mask).q s(u,z) a ∧ 0 < (w.restrict mask).q s(u,z) c
  both_roles : ∀ a u, (supportedGraph (w.restrict mask)).Adj a u →
    (∃ c, 0 < (w.restrict mask).q s(a,c) u) ∧ (∃ z, 0 < (w.restrict mask).q s(u,z) a)
  pair_width : ∀ p, 0 < (w.restrict mask).demand p →
    Real.sqrt (alpha*delta R)*width G t p < currentWidth t (w.restrict mask) p ∧
    width G t p/9 < currentWidth t (w.restrict mask) p ∧
    currentWidth t (w.restrict mask) p ≤ (currentRoots (w.restrict mask) p).card
  partner_width : ∀ p u, 0 < (w.restrict mask).q p u →
    width G t p/67 < partnerWeight t (w.restrict mask) p u
  local_degree : ∀ a u, (supportedGraph (w.restrict mask)).Adj a u →
    (alpha*θ/k)*(Fintype.card V : ℝ)^xi < ((rootGraph (w.restrict mask) u).degree a : ℝ)
  global_degree : ∀ a, 0 < (w.restrict mask).vertexLoad a →
    (alpha*d/k)*(Fintype.card V : ℝ)^(2*xi) < ((pairGraph (w.restrict mask)).degree a : ℝ)
  funds_mono : ∀ r, (w.restrict mask).balanced r ≤ w.balanced r
  fund_load : ∀ e, fundLoad G (w.restrict mask).balanced e = (w.restrict mask).edgeLoad e
  activity : ∀ e, activity (w.restrict mask) (w.restrict mask).balanced e ≤ a0 e
  fresh_roots : ∀ p, 0 < (w.restrict mask).demand p → ∀ U : Finset V,
    U.card ≤ forbiddenBudget+30 → ∃ u z, u ∉ U ∧ z ∉ U ∧ u ≠ z ∧
      0 < (w.restrict mask).matrix p s(u,z)
  grids : ∀ a u, (supportedGraph (w.restrict mask)).Adj a u → ∀ U : Finset V,
    a ∈ U → u ∈ U → U.card ≤ forbiddenBudget-10 → FreshGrid (w.restrict mask) a u U

/-- Principal endpoint: all finite guards are numeric; all graph-theoretic
and geometric conclusions are proved, not supplied by a premise oracle. -/
theorem exists_closed_physical_core {G B : SimpleGraph V} {w : SquareWeight G} {t : Sym2 V → ℝ}
    {D k σ θ d R : ℝ} {a0 : Sym2 V → ℝ}
    (I : Input G B w t D k σ θ d a0) (hR : 320 ≤ R) (hRH : R < high (Fintype.card V))
    (hmid : midError w B t R (high (Fintype.card V)) ≤ w.mass/8)
    (hguard : geometricGuard (Fintype.card V) D k σ R forbiddenBudget ≤ 1/8)
    (hwide : (forbiddenBudget:ℝ)+30 < (alpha*θ/k)*(Fintype.card V : ℝ)^xi)
    (hlarge : (128:ℝ)*(forbiddenBudget+30) ≤ R) :
    Nonempty (ClosedPhysicalCore G B w t k θ d R a0) := by
  obtain ⟨A,hA,hMass,hPos,term,rob,hAct⟩ := closed_core I hR hRH hmid hguard
  have hFund := masked_funds w A a0 (fun e => (I.activity e).1)
  refine ⟨{
    mask := A
    mid := hA
    mass := hMass
    positive := hPos
    terminal := term
    robust := rob
    all_four := fun a c u z h => Actual.all_four_triples (w.restrict A) h
    both_roles := fun a u h => Actual.both_roles (w.restrict A) h
    pair_width := fun p hp => term.current_width_floor I hR hA hp
    partner_width := fun p u hp => term.retained_partner_floor I hR hA hp
    local_degree := fun a u he => terminal_local_power_degree I hA term he
    global_degree := fun a ha => terminal_global_power_degree I hA term ha
    funds_mono := hFund.1
    fund_load := hFund.2.1
    activity := hAct
    fresh_roots := fun p hp U hU => fresh_retained_square I hR hA term hlarge hp U hU
    grids := fun a u he U ha hu hU => terminal_fresh_grid I hA term rob hwide he U ha hu hU
  }⟩

end
end SquareCore
