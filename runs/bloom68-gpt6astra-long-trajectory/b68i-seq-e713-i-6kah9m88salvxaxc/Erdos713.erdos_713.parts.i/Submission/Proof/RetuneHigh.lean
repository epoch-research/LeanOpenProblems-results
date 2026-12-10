import Submission.Proof.RetuneProduct
import Submission.Proof.RetuneSchedule

/-! High weighted normalizers form a payable physical PAIR relation. It is
not a new forbidden relation; the original frozen B remains unchanged. -/
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
namespace Retune713
open Finset SimpleGraph
open scoped Classical
universe u
variable {V : Type u} [Fintype V]
attribute [local instance] Classical.propDecidable
noncomputable section

def highPairs (G B : SimpleGraph V) (t : Sym2 V → ℝ) (H : ℝ) : SimpleGraph V where
  Adj x z := x ≠ z ∧ ¬B.Adj x z ∧ H ≤ WeakSector.pairZ G t x z
  symm.symm := by
    intro x z h
    exact ⟨h.1.symm,by simpa only [B.adj_comm] using h.2.1,
      by simpa only [WeakSector.pairZ_comm] using h.2.2⟩
  loopless.irrefl := by intro x h; exact h.1 rfl

def midPairs (G B : SimpleGraph V) (t : Sym2 V → ℝ) (R H : ℝ) : SimpleGraph V where
  Adj x z := x ≠ z ∧ ¬B.Adj x z ∧ R < WeakSector.pairZ G t x z ∧ WeakSector.pairZ G t x z < H
  symm.symm := by
    intro x z h
    exact ⟨h.1.symm,by simpa only [B.adj_comm] using h.2.1,
      by simpa only [WeakSector.pairZ_comm] using h.2.2⟩
  loopless.irrefl := by intro x h; exact h.1 rfl

theorem mem_highPairs (G B : SimpleGraph V) (t : Sym2 V → ℝ) (H : ℝ) (p : Sym2 V) :
    p ∈ (highPairs G B t H).edgeFinset ↔
      ¬p.IsDiag ∧ p ∉ B.edgeFinset ∧ H ≤ WeakSector.diagonalZ G t p := by
  induction p using Sym2.inductionOn with
  | _ x z => simp [highPairs,WeakSector.diagonalZ]

theorem mem_midPairs (G B : SimpleGraph V) (t : Sym2 V → ℝ) (R H : ℝ) (p : Sym2 V) :
    p ∈ (midPairs G B t R H).edgeFinset ↔
      ¬p.IsDiag ∧ p ∉ B.edgeFinset ∧ R < WeakSector.diagonalZ G t p ∧ WeakSector.diagonalZ G t p < H := by
  induction p using Sym2.inductionOn with
  | _ x z => simp [midPairs,WeakSector.diagonalZ]

/-- Exact vertex accounting: ∑_{p containing x} T_p = L(x)/2. -/
theorem vertex_demand {G : SimpleGraph V} (w : Balance713.SquareWeight G) (x : V) :
    (∑ z, w.demand s(x,z)) = (∑ u, w.edgeLoad s(x,u))/2 := by
  have h : 2*(∑ z, w.demand s(x,z)) = ∑ u, w.edgeLoad s(x,u) := by
    calc
      _ = ∑ z, ∑ u, w.q s(x,z) u := by
        rw [mul_sum]
        exact sum_congr rfl (fun z _ => (w.total_q s(x,z)).symm)
      _ = _ := by rw [sum_comm]; simp only [w.one_incidence]
  linarith

theorem vertex_load_cap {G : SimpleGraph V} (w : Balance713.SquareWeight G)
    (hl : ∀ e, w.edgeLoad e ≤ 1/2) (x : V) :
    (∑ u, w.edgeLoad s(x,u)) ≤ (G.degree x:ℝ)/2 := by
  calc
    _ = ∑ u, if G.Adj x u then w.edgeLoad s(x,u) else 0 := by
      apply sum_congr rfl
      intro u _
      by_cases h : G.Adj x u
      · rw [if_pos h]
      · rw [if_neg h,w.edgeLoad_zero_off (by simpa using h)]
    _ = ∑ u ∈ G.neighborFinset x, w.edgeLoad s(x,u) := by
      simp only [neighborFinset_eq_filter,sum_filter]
    _ ≤ ∑ _u ∈ G.neighborFinset x, (1/2:ℝ) := sum_le_sum (fun u _ => hl _)
    _ = _ := by simp [div_eq_mul_inv]

namespace Normalization
variable {J : SimpleGraph V} {v : Balance713.SquareWeight J} {D σ₀ k u₀ : ℝ}
    (O : Normalization J v D σ₀ k u₀)

abbrev high (H : ℝ) := highPairs O.host (frozen J u₀) O.residual.factor H
abbrev mid (R H : ℝ) := midPairs O.host (frozen J u₀) O.residual.factor R H

def highDemand (H : ℝ) : ℝ := (toSector O.pack).sectorDemand (O.high H)

/-- Real maximum-degree estimate in the original n, with no high channels cut. -/
theorem high_degree {a : Sym2 V → ℝ} (I : Input J v D σ₀ k a)
    (hk : 0 < k) (hn : 0 < Fintype.card V) (H : ℝ) (hH : 0 < H)
    (hguard : 20 ≤ H) (x : V) :
    ((O.high H).degree x:ℝ) ≤ D*(Fintype.card V:ℝ)/(k*H^2) := by
  have hs : 0 < Real.sqrt (Fintype.card V) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have hb : 0 ≤ k/Real.sqrt (Fintype.card V) := div_nonneg hk.le hs.le
  have hp (z : V) (hz : z ∈ (O.high H).neighborFinset x) :
      (k/Real.sqrt (Fintype.card V))*H^2/4 ≤ O.pack.demand s(x,z) := by
    have he := (SimpleGraph.mem_neighborFinset (O.high H) x z).mp hz
    have hq := Product.demand_quadratic O.residual hb O.ball_cap
      x z he.1 he.2.1 (hguard.trans he.2.2)
    have hz2 := pow_le_pow_left₀ hH.le he.2.2 2
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hz2 hb) (by norm_num)).trans hq
  have hsum := sum_le_sum (s := (O.high H).neighborFinset x) (fun z hz => hp z hz)
  have hsub : (∑ z ∈ (O.high H).neighborFinset x, O.pack.demand s(x,z)) ≤ ∑ z, O.pack.demand s(x,z) :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun z _ _ => O.pack.demand_nonneg _)
  have hv := vertex_load_cap O.pack (fun e => (O.budget e).trans (I.load_cap e)) x
  have hvertex : (∑ z, O.pack.demand s(x,z)) ≤ D*Real.sqrt (Fintype.card V)/4 := by
    rw [vertex_demand]
    linarith [O.degree I x]
  have hraw : ((O.high H).degree x:ℝ)*((k/Real.sqrt (Fintype.card V))*H^2/4) ≤
      D*Real.sqrt (Fintype.card V)/4 := by
    simpa only [sum_const,card_neighborFinset_eq_degree,nsmul_eq_mul] using
      hsum.trans (hsub.trans hvertex)
  apply (le_div_iff₀ (mul_pos hk (sq_pos_of_pos hH))).2
  calc
    _ = (((O.high H).degree x:ℝ)*((k/Real.sqrt (Fintype.card V))*H^2/4)) *
        (4*Real.sqrt (Fintype.card V)) := by field_simp
    _ ≤ (D*Real.sqrt (Fintype.card V)/4)*(4*Real.sqrt (Fintype.card V)) :=
      mul_le_mul_of_nonneg_right hraw (by positivity)
    _ = _ := by rw [show (D*Real.sqrt (Fintype.card V)/4)*(4*Real.sqrt (Fintype.card V)) =
        D*(Real.sqrt (Fintype.card V))^2 by ring,Real.sq_sqrt (Nat.cast_nonneg _)]

theorem high_payment {a : Sym2 V → ℝ} (I : Input J v D σ₀ k a)
    (hk : 0 < k) (hn : 0 < Fintype.card V) (H : ℝ) (hH : 0 < H)
    (hguard : 20 ≤ H) :
    O.highDemand H ≤ 280*O.pack.beta*O.pack.mass + (87/4:ℝ)*(Fintype.card V:ℝ)*
      (Nat.choose ⌈D*(Fintype.card V:ℝ)/(k*H^2)⌉₊ 71:ℝ) := by
  apply sector_payment_7288 O.host (O.free I.free) O.pack (O.high H) _
    (fun x => ?_) O.pack.beta_nonneg (q_le_beta_load O.pack)
    (fun e => (O.budget e).trans (I.load_cap e))
  have h := (O.high_degree I hk hn H hH hguard x).trans (Nat.le_ceil _)
  exact_mod_cast h

/-- A channel marker, not a new restricted square pack. -/
def markedChannel (R H : ℝ) (p r : Sym2 V) : ℝ :=
  if p ∈ (O.mid R H).edgeFinset then O.pack.matrix p r else 0

/-- EVERY old B-allowed entry of a selected channel survives, irrespective of
the other diagonal's Z. In particular A_hi is not added to B. -/
theorem mid_entire_channel (R H : ℝ) (p : Sym2 V) (hp : p ∈ (O.mid R H).edgeFinset) :
    (∀ r, O.markedChannel R H p r = O.pack.matrix p r) ∧
    (∀ u, (∑ z, O.markedChannel R H p s(u,z)) = O.pack.q p u) := by
  constructor
  · intro r; simp only [markedChannel,if_pos hp]
  · intro u; simp only [markedChannel,if_pos hp,Balance713.SquareWeight.q]

/-- Actual square mass with AT LEAST ONE diagonal outside the midrange, each key once. -/
def bothBadMass (R H : ℝ) : ℝ :=
  ∑ q ∈ Balance713.squares O.host,
    if ∃ p ∈ q, p ∉ (O.mid R H).edgeFinset then O.pack.weight q else 0

theorem bothBad_classification (R H : ℝ) (q : Gibbs713.SquareKey V)
    (hq : q ∈ Gibbs713.allowedSquares O.host (frozen J u₀).edgeFinset)
    (hm : ∃ p ∈ q, p ∉ (O.mid R H).edgeFinset) :
    SingleWeak.singleKey O.host O.residual.factor R q ∨ ∃ p ∈ q, p ∈ (O.high H).edgeFinset := by
  have hs := (Gibbs713.mem_allowedSquares _ _ _).mp hq
  obtain ⟨p,hpq,hnot⟩ := hm
  by_cases hR : WeakSector.diagonalZ O.host O.residual.factor p ≤ R
  · left
    induction q using Sym2.inductionOn with
    | _ q r =>
      rcases Sym2.mem_iff.mp hpq with rfl | rfl
      · exact Or.inl hR
      · exact Or.inr hR
  · right
    have hproper : ¬p.IsDiag := Balance713.diagonal_proper hs.1 hpq
    have hoff := hs.2 p hpq
    have hH : H ≤ WeakSector.diagonalZ O.host O.residual.factor p := by
      by_contra hn
      exact hnot ((mem_midPairs _ _ _ _ _ p).mpr
        ⟨hproper,hoff,lt_of_not_ge hR,lt_of_not_ge hn⟩)
    exact ⟨p,hpq,(mem_highPairs _ _ _ _ p).mpr ⟨hproper,hoff,hH⟩⟩

/-- BOTH-mid coverage pays SINGLE-weak mass plus high DEMAND, using one original pack.
It does not delete either family and does not complete a punctured channel. -/
theorem coverage (R H : ℝ) : O.bothBadMass R H ≤ O.singleMass R + O.highDemand H := by
  have hw : O.singleMass R = ∑ q ∈ Balance713.squares O.host,
      if WeakSector.allowedKey ((frozen J u₀).edgeFinset : Set (Sym2 V)) q ∧
        SingleWeak.singleKey O.host O.residual.factor R q then O.pack.weight q else 0 := by
    unfold singleMass SingleWeak.singleSquares
    rw [sum_filter]
    rfl
  have hmass : O.bothBadMass R H ≤ O.singleMass R + (toSector O.pack).sectorMass (O.high H) := by
    rw [hw]
    unfold bothBadMass Sector713.SquareWeight.sectorMass
    change (∑ q ∈ Balance713.squares O.host, _) ≤
      (∑ q ∈ Balance713.squares O.host, _) + (∑ q ∈ Balance713.squares O.host, _)
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro q hq
    dsimp only [toSector]
    by_cases ha : q ∈ Gibbs713.allowedSquares O.host (frozen J u₀).edgeFinset
    · by_cases hm : ∃ p ∈ q, p ∉ (O.mid R H).edgeFinset
      · rw [if_pos hm]
        rcases O.bothBad_classification R H q ha hm with hweak | hhi
        · have hal := (avoids_weak _ _).mp ((Gibbs713.mem_allowedSquares _ _ _).mp ha).2
          rw [if_pos ⟨hal,hweak⟩]
          split_ifs <;> linarith [O.pack.nonneg q]
        · rw [if_pos hhi]
          split_ifs <;> linarith [O.pack.nonneg q]
      · rw [if_neg hm]
        split_ifs <;> linarith [O.pack.nonneg q]
    · have hz : O.pack.weight q = 0 := O.residual.off_family q ha
      simp only [hz,ite_self,add_zero,le_refl]
  exact hmass.trans (add_le_add le_rfl ((toSector O.pack).sectorMass_le_demand (O.high H)))

/-- A mass marker only; the original complete product is unchanged. -/
def bothMidMass (R H : ℝ) : ℝ :=
  ∑ q ∈ Balance713.squares O.host,
    if ∀ p ∈ q, p ∈ (O.mid R H).edgeFinset then O.pack.weight q else 0

theorem both_mass_split (R H : ℝ) : O.bothMidMass R H + O.bothBadMass R H = O.pack.mass := by
  unfold bothMidMass bothBadMass Balance713.SquareWeight.mass
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro q _
  by_cases h : ∀ p ∈ q, p ∈ (O.mid R H).edgeFinset
  · have hn : ¬∃ p ∈ q, p ∉ (O.mid R H).edgeFinset := by simpa using h
    rw [if_pos h,if_neg hn,add_zero]
  · have hn : ∃ p ∈ q, p ∉ (O.mid R H).edgeFinset := by simpa using h
    rw [if_neg h,if_pos hn,zero_add]

theorem bothMid_retained (R H : ℝ) :
    O.pack.mass - (O.singleMass R + O.highDemand H) ≤ O.bothMidMass R H := by
  linarith [O.coverage R H,O.both_mass_split R H]

end Normalization
end
end Retune713
