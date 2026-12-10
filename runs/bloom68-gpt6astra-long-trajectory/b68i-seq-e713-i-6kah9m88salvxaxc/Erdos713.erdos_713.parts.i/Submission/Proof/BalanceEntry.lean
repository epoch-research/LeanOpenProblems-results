import Submission.Proof.BalanceReset

/-! Full finite cap-preserving BALANCEDENTRYR106 from an actual funded pack.
No output normal form or balancing certificate is a hypothesis. -/
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false
namespace Balance713
open Finset SimpleGraph
universe u
variable {V : Type u} [Fintype V]
attribute [local instance] Classical.propDecidable
noncomputable section

def theta (r : ℕ) (R : ℝ) : ℝ := lambda^r/(8*R)

theorem theta_pos (r : ℕ) {R : ℝ} (hR : 0 < R) : 0 < theta r R := by
  unfold theta; positivity

theorem beta_ratio (r : ℕ) {R : ℝ} (hR : 0 < R) :
    (1/5:ℝ)^r / theta r R = 8*R*(1/2:ℝ)^r := by
  have hl : lambda^r ≠ 0 := by positivity
  have h2 : (2:ℝ)^r ≠ 0 := by positivity
  have he : (1/5:ℝ)^r = lambda^r/(2:ℝ)^r := by
    rw [← div_pow]; norm_num [lambda]
  rw [he,theta,one_div_pow]
  field_simp

theorem accuracy_choice {R eps : ℝ} (heps : 0 < eps) (r : ℕ)
    (hc : 8*R/eps ≤ (2:ℝ)^r) : 8*R*(1/2:ℝ)^r ≤ eps := by
  have h := (div_le_iff₀ heps).mp hc
  rw [one_div_pow,← div_eq_mul_one_div]
  exact (div_le_iff₀ (by positivity)).mpr (by nlinarith only [h])

theorem entry_parameter_choice (R eps : ℝ) :
    ∃ r : ℕ, 1 ≤ r ∧ 8*R/eps ≤ (2:ℝ)^r := by
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (8*R/eps) (by norm_num : (1:ℝ) < 2)
  refine ⟨n+1,by omega,hn.le.trans ?_⟩
  exact pow_le_pow_right₀ (by norm_num) (by omega)

namespace FundedPack
variable {G : SimpleGraph V} {b M : ℝ} (F : FundedPack G b M)

/-- The output weights are obtained by actual switching, halving, and finite
closed-family pruning, with no b-dependent change to M. -/
theorem entry_weights (R eps : ℝ) (hR : 8 ≤ R) (heps : 0 < eps)
    (r : ℕ) (hr : 1 ≤ r) (hc : 8*R/eps ≤ (2:ℝ)^r)
    (hM : (2:ℝ)^(3*r*2^r) ≤ M) (hb : 0 < b) (ht : F.Tight)
    (_hS : 0 < F.pack.mass) (he : (G.edgeFinset.card : ℝ) ≤ R*F.pack.mass) :
    ∃ w : SquareWeight G,
      (∀ q, q ∉ squares G → w.weight q = 0) ∧
      (∀ q, w.weight q ≤ b/2) ∧
      (∀ e, 2*w.edgeLoad e ≤ activity F.pack F.mu e) ∧
      lambda^r*F.pack.mass/8 ≤ w.mass ∧
      (∀ p v, w.q p v ≤ (1/5:ℝ)^r) ∧
      (∀ p v, w.q p v ≤ eps*theta r R) ∧
      (∀ e, 0 < w.edgeLoad e → theta r R ≤ w.edgeLoad e) ∧
      w.beta ≤ 8*R*(1/2:ℝ)^r ∧ w.beta ≤ eps := by
  classical
  have hRp : 0 < R := by linarith
  have htheta := theta_pos r hRp
  obtain ⟨w0,h0off,h0cap,h0act,h0mass,h0q⟩ := F.balanced_reset ht hb.le r hr hM
  obtain ⟨U,hU,_,_,_,hm,hfloor⟩ := w0.prune_floor htheta.le
  let w := w0.restrict U
  have hw (q : SquareKey V) : w.weight q ≤ w0.weight q := w0.restrict_le U q
  have hq (p : Sym2 V) (v : V) : w.q p v ≤ (1/5:ℝ)^r := (w0.q_mono hw p v).trans (h0q p v)
  have hacc := accuracy_choice heps r hc
  have hroot : (1/5:ℝ)^r ≤ eps*theta r R := by
    have h : (1/5:ℝ)^r/theta r R ≤ eps := by rw [beta_ratio r hRp]; exact hacc
    exact (div_le_iff₀ htheta).mp h
  have hbeta : w.beta ≤ 8*R*(1/2:ℝ)^r := by
    have h := w.beta_le_q_div htheta (by positivity) hfloor hq
    rwa [beta_ratio r hRp] at h
  refine ⟨w,w0.restrict_off U hU,fun q => (hw q).trans (h0cap q),?_,?_,hq,
    fun p v => (hq p v).trans hroot,hfloor,hbeta,hbeta.trans hacc⟩
  · intro e
    have h := w0.edgeLoad_mono hw e
    linarith [h0act e]
  · have hcost : theta r R * (G.edgeFinset.card : ℝ) ≤ lambda^r*F.pack.mass/8 := by
      calc
        _ ≤ theta r R * (R*F.pack.mass) := mul_le_mul_of_nonneg_left he htheta.le
        _ = _ := by unfold theta; field_simp
    change w0.mass - theta r R * (G.edgeFinset.card : ℝ) ≤ w.mass at hm
    linarith
end FundedPack

/-- The complete quantified finite theorem. Parameter order is R, eps, r, M,
then ANY b>0; the host and its original vertex type are unchanged. The output
fund parameter 2/(eps*theta) is NEW, and is not asserted to equal the old M. -/
theorem BALANCEDENTRYR106
    (R eps : ℝ) (hR : 8 ≤ R) (heps : 0 < eps)
    (r : ℕ) (hr : 1 ≤ r) (hc : 8*R/eps ≤ (2:ℝ)^r)
    (M : ℝ) (hM : (2:ℝ)^(3*r*2^r) ≤ M)
    (b : ℝ) (hb : 0 < b) (G : SimpleGraph V)
    (F : FundedPack G b M) (ht : F.Tight)
    (hS : 0 < F.pack.mass) (he : (G.edgeFinset.card : ℝ) ≤ R*F.pack.mass) :
    ∃ B : FundedPack G (b/2) (2/(eps*theta r R)),
      B.Tight ∧ (∀ p v, B.mu (p,v) = B.pack.q p v/2) ∧
      (∀ e, activity B.pack B.mu e = 2*B.pack.edgeLoad e) ∧
      (∀ e, activity B.pack B.mu e ≤ activity F.pack F.mu e) ∧
      lambda^r*F.pack.mass/8 ≤ B.pack.mass ∧
      (∀ p v, B.pack.q p v ≤ eps*theta r R) ∧
      (∀ e, 0 < B.pack.edgeLoad e → theta r R ≤ B.pack.edgeLoad e) ∧
      B.pack.beta ≤ 8*R*(1/2:ℝ)^r ∧ B.pack.beta ≤ eps ∧
      (∀ r', B.mu r' ≤ eps*theta r R/2) ∧
      (∑ e ∈ G.edgeFinset, activity B.pack B.mu e) = 8*B.pack.mass ∧
      (∑ r' ∈ wedges G, (B.pack.q r'.1 r'.2)^2) ≤ 4*(eps*theta r R)*B.pack.mass ∧
      ∀ p v, 0 < B.mu (p,v) → ∃ z,
        s(p,s(v,z)) ∈ squares G ∧ 0 < B.pack.weight s(p,s(v,z)) := by
  have hRp : 0 < R := by linarith
  have htheta := theta_pos r hRp
  obtain ⟨w,hoff,hcap,hact,hm,_,hq,hfloor,hbeta,heps'⟩ :=
    F.entry_weights R eps hR heps r hr hc hM hb ht hS he
  have hi : 1/(2/(eps*theta r R)) = eps*theta r R/2 := by field_simp
  have hmu : ∀ p v, w.q p v/2 ≤ 1/(2/(eps*theta r R)) := by
    intro p v; rw [hi]; linarith [hq p v]
  have hbudget : ∀ e ∈ G.edgeFinset, 2*w.edgeLoad e ≤ 1 :=
    fun e he => (hact e).trans (F.budget e he)
  let B := w.fundedBalanced (b/2) (2/(eps*theta r R)) hoff hcap hmu hbudget
  have hBt : B.Tight := w.balanced_tight
  refine ⟨B,hBt,fun _ _ => rfl,w.balanced_activity,?_,hm,hq,hfloor,hbeta,heps',?_,
    B.tight_total_activity hBt,w.root_second_moment hq,?_⟩
  · intro e; change activity w w.balanced e ≤ _
    rw [w.balanced_activity]; exact hact e
  · intro r'; change w.q r'.1 r'.2 / 2 ≤ _
    linarith [hq r'.1 r'.2]
  · intro p v hp
    exact w.positive_balanced_square hp

/-- Uniform choice of an integer r suffices; no logarithmic formula is assumed. -/
theorem BALANCEDENTRYR106_uniform (R eps : ℝ) (hR : 8 ≤ R) (heps : 0 < eps) :
    ∃ r : ℕ, 1 ≤ r ∧ 8*R/eps ≤ (2:ℝ)^r ∧
    ∀ (M : ℝ), (2:ℝ)^(3*r*2^r) ≤ M →
    ∀ (b : ℝ), 0 < b → ∀ (V : Type u) [Fintype V] (G : SimpleGraph V)
      (F : FundedPack G b M), F.Tight → 0 < F.pack.mass →
      (G.edgeFinset.card : ℝ) ≤ R*F.pack.mass →
    ∃ B : FundedPack G (b/2) (2/(eps*theta r R)), B.Tight ∧
      (∀ p v, B.mu (p,v) = B.pack.q p v/2) ∧
      (∀ e, activity B.pack B.mu e ≤ activity F.pack F.mu e) ∧
      lambda^r*F.pack.mass/8 ≤ B.pack.mass ∧
      (∀ p v, B.pack.q p v ≤ eps*theta r R) ∧
      (∀ e, 0 < B.pack.edgeLoad e → theta r R ≤ B.pack.edgeLoad e) ∧ B.pack.beta ≤ eps := by
  obtain ⟨r,hr,hc⟩ := entry_parameter_choice R eps
  refine ⟨r,hr,hc,?_⟩
  intro M hM b hb V _ G F ht hS he
  obtain ⟨B,hBt,hbal,_,ha,hm,hq,hfloor,_,hbeta,_⟩ :=
    BALANCEDENTRYR106 R eps hR heps r hr hc M hM b hb G F ht hS he
  exact ⟨B,hBt,hbal,ha,hm,hq,hfloor,hbeta⟩
end
end Balance713
