import Submission.Proof.BalanceIteration
import Submission.Proof.BalancePrune
import Submission.Proof.BalanceMarginals

/-! Halving, exact balanced reset, and finite positive-edge-floor pruning. -/
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false
namespace Balance713
open Finset SimpleGraph
universe u
variable {V : Type u} [Fintype V]
attribute [local instance] Classical.propDecidable
noncomputable section

namespace SquareWeight
variable {G : SimpleGraph V} (w : SquareWeight G)

 theorem restrict_edgeLoad (U : Finset (SquareKey V)) (hU : U ⊆ squares G) (e : Sym2 V) :
    (w.restrict U).edgeLoad e = incidenceLoad (Incident G) w.weight U e := by
  induction e using Sym2.inductionOn with
  | _ x y =>
    rw [w.restrict U |>.edgeLoad_mk (x,y),w.restrict_load U hU (x,y)]
    rfl

 theorem restrict_off (U : Finset (SquareKey V)) (hU : U ⊆ squares G)
    (q : SquareKey V) (hq : q ∉ squares G) : (w.restrict U).weight q = 0 := by
  have hu : q ∉ U := fun h => hq (hU h)
  simp [restrict,hu]

/-- A completely finite real pruning theorem on the SAME actual host.
Only a square-weight loss is asserted; no graph deletion bill is substituted. -/
theorem prune_floor {theta : ℝ} (htheta : 0 ≤ theta) :
    ∃ U ⊆ squares G, ∃ X ⊆ G.edgeFinset,
      U = (squares G).filter (fun q => ∀ e ∈ X, ¬Incident G q e) ∧
      w.mass - theta*(G.edgeFinset.card : ℝ) ≤ (w.restrict U).mass ∧
      ∀ e, 0 < (w.restrict U).edgeLoad e → theta ≤ (w.restrict U).edgeLoad e := by
  classical
  obtain ⟨U,hU,X,hX,hclosed,hm,hfloor⟩ := prune_closed_incidence (Incident G) w.weight w.nonneg
    (fun _ => theta) (fun _ => htheta) G.edgeFinset (squares G)
    (fun _ _ _ he => incident_mem_edges he)
  refine ⟨U,hU,X,hX,?_,?_,?_⟩
  · rw [hclosed]
    ext q
    simp only [mem_filter]
  · rw [w.restrict_mass U hU]
    simpa only [SquareWeight.mass,sum_const,nsmul_eq_mul,mul_comm] using hm
  · intro e he
    rw [w.restrict_edgeLoad U hU] at he ⊢
    exact (hfloor e).resolve_left (ne_of_gt he)

/-- Convenience constructor for the exact balanced funds, whose support,
tightness and physical load identities were proved from actual squares. -/
def fundedBalanced (b N : ℝ)
    (hoff : ∀ q, q ∉ squares G → w.weight q = 0)
    (hcap : ∀ q, w.weight q ≤ b)
    (hmu : ∀ p v, w.q p v/2 ≤ 1/N)
    (hbudget : ∀ e ∈ G.edgeFinset, 2*w.edgeLoad e ≤ 1) : FundedPack G b N where
  pack := w
  mu := w.balanced
  mu_nonneg := w.balanced_nonneg
  square_off := hoff
  wedge_off := w.balanced_off
  square_cap q _ := hcap q
  wedge_cap r _ := hmu r.1 r.2
  budget e he := by rw [w.balanced_activity]; exact hbudget e he
  funded p := (w.balanced_tight p).ge

 theorem fundedBalanced_tight (b N : ℝ)
    (hoff : ∀ q, q ∉ squares G → w.weight q = 0)
    (hcap : ∀ q, w.weight q ≤ b)
    (hmu : ∀ p v, w.q p v/2 ≤ 1/N)
    (hbudget : ∀ e ∈ G.edgeFinset, 2*w.edgeLoad e ≤ 1) :
    (w.fundedBalanced b N hoff hcap hmu hbudget).Tight := w.balanced_tight
end SquareWeight

namespace FundedPack
variable {G : SimpleGraph V} {b M : ℝ} (F : FundedPack G b M)

theorem balanced_reset (ht : F.Tight) (hb : 0 ≤ b) (r : ℕ) (hr : 1 ≤ r)
    (hM : (2:ℝ)^(3*r*2^r) ≤ M) :
    ∃ w : SquareWeight G,
      (∀ q, q ∉ squares G → w.weight q = 0) ∧
      (∀ q, w.weight q ≤ b/2) ∧
      (∀ e, 2*w.edgeLoad e ≤ activity F.pack F.mu e) ∧
      lambda^r*F.pack.mass/4 ≤ w.mass ∧
      ∀ p v, w.q p v ≤ (1/5:ℝ)^r := by
  obtain ⟨H,_,ha,hm,_,hq⟩ := F.finite_iteration ht hb r hr hM
  let w := H.pack.scale (1/2) (by norm_num)
  refine ⟨w,?_,?_,?_,?_,?_⟩
  · intro q hq
    simp only [w,SquareWeight.scale_weight,H.square_off q hq,mul_zero]
  · intro q
    have h := H.weight_le hb q
    change (1/2)*H.pack.weight q ≤ b/2
    linarith
  · intro e
    have h := ha e
    have hn := fundLoad_nonneg (G := G) H.mu_nonneg e
    unfold activity at h
    change 2*(H.pack.scale (1/2) _).edgeLoad e ≤ _
    rw [SquareWeight.scale_load]
    unfold activity
    linarith
  · change lambda^r*F.pack.mass/4 ≤ (H.pack.scale (1/2) _).mass
    rw [SquareWeight.scale_mass]
    linarith
  · intro p v
    change (H.pack.scale (1/2) _).q p v ≤ _
    rw [SquareWeight.scale_q]
    linarith [hq p v]
end FundedPack
end
end Balance713
