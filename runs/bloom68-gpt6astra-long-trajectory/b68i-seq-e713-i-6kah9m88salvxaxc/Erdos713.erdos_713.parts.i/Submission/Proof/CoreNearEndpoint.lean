import Submission.Proof.CoreNearFull

/-! The original closed physical core, now with its actual chronology and
near-full loss certificate. The geometric bound is DERIVED from that run. -/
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

namespace Run
variable {G B : SimpleGraph V} {w : SquareWeight G} {t : Sym2 V → ℝ}
    {D k σ θ d R α : ℝ} {a0 : Sym2 V → ℝ} {f : ℕ}
    {C : Finset (SquareKey V)} {L : List (Event V)}

/-- The actual original geometric ledger is bounded by g(n,R) times the
original normalized mass, without a supplied geometric-loss oracle. -/
theorem geometric_bill_guard (run : Run w B α f (midMask G B t R (high (Fintype.card V))) C L)
    (I : Input G B w t D k σ θ d a0) (hR : 320 ≤ R) (hRH : R < high (Fintype.card V)) :
    geoLedger w L ≤ geometricGuard (Fintype.card V) D k σ R f * w.mass := by
  let J := dyadicCount R (high (Fintype.card V))
  have hRp : 0 < R := by linarith
  have hden : 0 < σ*scale V := mul_pos I.sigma_pos
    (mul_pos (by exact_mod_cast I.order_pos) I.sqrt_pos)
  have hb := run.total_geometric_bill I hR J (dyadicCount_cover hRp)
  have hf := I.finiteG_le_geometricG hR J f (dyadicCount_top hRp hRH)
  change finiteG V D k σ R J f ≤ geometricGuard (Fintype.card V) D k σ R f at hf
  have hsum : 0 ≤ ∑ i ∈ range J, (binBill V D k R (dyadic R i) f false +
      binBill V D k R (dyadic R i) f true) :=
    (run.geoDebit_nonneg.trans run.geoDebit_le_ledger).trans hb
  have hg : 0 ≤ geometricGuard (Fintype.card V) D k σ R f :=
    (div_nonneg hsum hden.le).trans hf
  calc
    _ ≤ ∑ i ∈ range J, (binBill V D k R (dyadic R i) f false +
        binBill V D k R (dyadic R i) f true) := hb
    _ = finiteG V D k σ R J f * (σ*scale V) := by
      unfold finiteG
      rw [div_mul_cancel₀ _ hden.ne']
    _ ≤ geometricGuard (Fintype.card V) D k σ R f * (σ*scale V) :=
      mul_le_mul_of_nonneg_right hf hden.le
    _ ≤ _ := mul_le_mul_of_nonneg_left I.density hg
end Run

/-- An actual ClosedPhysicalCore plus the run which produced its mask.
The bound is relative to w (the ORIGINAL normalized pack), not a new reference. -/
structure ChronologicalCore (G B : SimpleGraph V) (w : SquareWeight G)
    (t : Sym2 V → ℝ) (D k σ θ d R : ℝ) (a0 : Sym2 V → ℝ) where
  physical : ClosedPhysicalCore G B w t k θ d R a0
  trace : List (Event V)
  run : Run w B alpha forbiddenBudget
    (midMask G B t R (high (Fintype.card V))) physical.mask trace
  geometric_bill : geoLedger w trace ≤
    geometricGuard (Fintype.card V) D k σ R forbiddenBudget * w.mass
  loss_estimate : w.mass-(w.restrict physical.mask).mass ≤ (9/7:ℝ)*
    (midError w B t R (high (Fintype.card V)) +
      geometricGuard (Fintype.card V) D k σ R forbiddenBudget*w.mass)

/-- Finite kernel endpoint with numeric guards. No node ledger, geometric
bill, terminal pack or robust-core existence is an input premise. -/
theorem exists_chronological_core {G B : SimpleGraph V} {w : SquareWeight G} {t : Sym2 V → ℝ}
    {D k σ θ d R : ℝ} {a0 : Sym2 V → ℝ}
    (I : Input G B w t D k σ θ d a0) (hR : 320 ≤ R) (hRH : R < high (Fintype.card V))
    (hmid : midError w B t R (high (Fintype.card V)) ≤ w.mass/8)
    (hguard : geometricGuard (Fintype.card V) D k σ R forbiddenBudget ≤ 1/8)
    (hwide : (forbiddenBudget:ℝ)+30 < (alpha*θ/k)*(Fintype.card V:ℝ)^xi)
    (hlarge : (128:ℝ)*(forbiddenBudget+30) ≤ R) :
    Nonempty (ChronologicalCore G B w t D k σ θ d R a0) := by
  obtain ⟨A,L,run,term,rob⟩ := exists_run w B alpha forbiddenBudget
    (midMask G B t R (high (Fintype.card V))) (midMask_subset _ _ _ _ _)
  have hgeo := run.geometric_bill_guard I hR hRH
  have hbill := run.near_full_billed (midMask_subset _ _ _ _ _)
  rw [mid_initial_mass] at hbill
  have hloss : w.mass-(w.restrict A).mass ≤ (9/7:ℝ)*
      (midError w B t R (high (Fintype.card V)) +
        geometricGuard (Fintype.card V) D k σ R forbiddenBudget*w.mass) := by
    linarith only [hbill,hgeo]
  have hgeo8 : geoLedger w L ≤ w.mass/8 := by
    have hh := mul_le_mul_of_nonneg_right hguard w.mass_nonneg
    linarith only [hgeo,hh]
  have hmass : (17/32:ℝ)*w.mass ≤ (w.restrict A).mass := by
    linarith [w.mass_nonneg]
  have hFund := masked_funds w A a0 (fun e => (I.activity e).1)
  let K : ClosedPhysicalCore G B w t k θ d R a0 := {
    mask := A
    mid := run.subset
    mass := hmass
    positive := (mul_pos (by norm_num) I.mass_pos).trans_le hmass
    terminal := term
    robust := rob
    all_four := fun a c u z h => Actual.all_four_triples (w.restrict A) h
    both_roles := fun a u h => Actual.both_roles (w.restrict A) h
    pair_width := fun p hp => term.current_width_floor I hR run.subset hp
    partner_width := fun p u hp => term.retained_partner_floor I hR run.subset hp
    local_degree := fun a u he => terminal_local_power_degree I run.subset term he
    global_degree := fun a ha => terminal_global_power_degree I run.subset term ha
    funds_mono := hFund.1
    fund_load := hFund.2.1
    activity := hFund.2.2
    fresh_roots := fun p hp U hU => fresh_retained_square I hR run.subset term hlarge hp U hU
    grids := fun a u he U ha hu hU => terminal_fresh_grid I run.subset term rob hwide he U ha hu hU }
  exact ⟨⟨K,L,run,hgeo,hloss⟩⟩

end
end SquareCore
