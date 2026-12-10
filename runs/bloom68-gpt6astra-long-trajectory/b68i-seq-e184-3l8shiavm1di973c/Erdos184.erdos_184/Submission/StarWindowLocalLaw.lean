import Submission.StarWindowPhysicalHP
import Submission.StarWindowBridgeSupport

/-!
# Pre-HP averaging for dependent physical closing laws

These are finite-law composition theorems, not a local existence oracle.
The HP count certificate is required on the support of the SAME HP law that
supplies spoke marginals. Bridge kernels may depend on that actual HP state
and every previous bridge. No success event is conditioned on. Disjoint
U1/U2 spoke palettes are charged by their MAXIMUM tariff, not their sum.
-/
set_option autoImplicit false
set_option linter.style.openClassical false
set_option linter.unusedSectionVars false
open scoped BigOperators Classical
noncomputable section
namespace StarWindowLocal
open FiniteLaw StarWindowFiniteKernel
variable {Q Ω E : Type*} [Fintype Q] [Fintype Ω]

/-- Supported counts are averaged under the original law. A favorable count
chosen after inspecting an HP outcome would not satisfy this hypothesis. -/
theorem conditional_count_envelope (μ : Distribution Q) (K : Q → Distribution Ω)
    (event : Q → Ω → Prop) (count : Q → ℕ) {cap : ℕ} {price : ℝ} (hp : 0 ≤ price)
    (hcap : ∀ q, 0 < μ.weight q → count q ≤ cap)
    (hconditional : ∀ q, 0 < μ.weight q → (K q).prob (event q) ≤ count q * price) :
    (joint μ K).prob (fun z => event z.1 z.2) ≤ cap * price := by
  apply prob_joint_le
  intro q hq
  exact (hconditional q hq).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hcap q hq) hp)

/-- No edge can pay both HP-helper and closing-endpoint prices: the two
reservoir spoke palettes are fixed and physically disjoint. -/
theorem disjoint_spoke_envelope (μ : Distribution Q) (K : Q → Distribution Ω)
    (hpEvent : Q → Prop) (closingEvent : Q → Ω → Prop) (inHP inClosing : Prop)
    (hdis : ¬(inHP ∧ inClosing)) {a b : ℝ}
    (hHP : μ.prob hpEvent ≤ a)
    (hclosing : ∀ q, 0 < μ.weight q → (K q).prob (closingEvent q) ≤ b)
    (hHPorigin : ∀ q, 0 < μ.weight q → hpEvent q → inHP)
    (hclosingOrigin : ∀ q, 0 < μ.weight q → ∀ ω, 0 < (K q).weight ω → closingEvent q ω → inClosing) :
    (joint μ K).prob (fun z => hpEvent z.1 ∨ closingEvent z.1 z.2) ≤ max a b := by
  by_cases hin : inHP
  · have hno : ¬inClosing := fun h => hdis ⟨hin, h⟩
    apply le_trans _ (hHP.trans (le_max_left a b))
    rw [← prob_joint_fst_event μ K hpEvent]
    apply prob_mono_support
    intro z hz he
    rcases he with he | he
    · exact he
    · have hz' := (joint_pos_iff μ K z.1 z.2).mp hz
      exact (hno (hclosingOrigin z.1 hz'.1 z.2 hz'.2 he)).elim
  · apply le_trans _ ((prob_joint_le μ K (fun z => closingEvent z.1 z.2) hclosing).trans (le_max_right a b))
    apply prob_mono_support
    intro z hz he
    rcases he with he | he
    · exact (hin (hHPorigin z.1 ((joint_pos_iff μ K z.1 z.2).mp hz).1 he)).elim
    · exact he

/-- Exact local pre-HP envelope transfer. The closing schedule and its
conditional physical budgets remain DISPLAYED inputs, not a hidden local
S* existence theorem. Later success selection does not re-use this law. -/
theorem preHP_edge_envelope (μ : Distribution Q) (K : Q → Distribution Ω)
    (hpEvent : Q → Prop) (spoke bulk : Q → Ω → Prop) (inHP inClosing : Prop)
    (hdis : ¬(inHP ∧ inClosing)) (count : Q → ℕ) {cap : ℕ} {a b price : ℝ}
    (hp : 0 ≤ price)
    (hHP : μ.prob hpEvent ≤ a)
    (hspoke : ∀ q, 0 < μ.weight q → (K q).prob (spoke q) ≤ b)
    (hHPorigin : ∀ q, 0 < μ.weight q → hpEvent q → inHP)
    (hspokeOrigin : ∀ q, 0 < μ.weight q → ∀ ω, 0 < (K q).weight ω → spoke q ω → inClosing)
    (hcap : ∀ q, 0 < μ.weight q → count q ≤ cap)
    (hbulk : ∀ q, 0 < μ.weight q → (K q).prob (bulk q) ≤ count q * price) :
    (joint μ K).prob (fun z => (hpEvent z.1 ∨ spoke z.1 z.2) ∨ bulk z.1 z.2) ≤
      max a b + cap * price := by
  exact (prob_or_le (joint μ K) _ _).trans (add_le_add
    (disjoint_spoke_envelope μ K hpEvent spoke inHP inClosing hdis hHP hspoke hHPorigin hspokeOrigin)
    (conditional_count_envelope μ K bulk count hp hcap hbulk))

/-- A bridge event records one entire physical path at each step. -/
def bridgeEver (P : (n : ℕ) → History Ω n → Ω → Prop) :
    (n : ℕ) → History Ω n → Prop
  | 0, _ => False
  | n + 1, h => bridgeEver P n (Fin.init h) ∨ P n (Fin.init h) (h (Fin.last n))

/-- Finite conditional union bound for an adaptive schedule. Kernels at
zero-mass pasts need no bound, and the law is never conditioned on avoiding
an earlier path: any required taboo must already be in that step's kernel. -/
theorem bridge_history_union_bound
    (K : (n : ℕ) → History Ω n → Distribution Ω)
    (P : (n : ℕ) → History Ω n → Ω → Prop) (n : ℕ) {price : ℝ}
    (hconditional : ∀ j < n, ∀ h, 0 < (historyLaw K j).weight h → (K j h).prob (P j h) ≤ price) :
    (historyLaw K n).prob (bridgeEver P n) ≤ n * price := by
  induction n with
  | zero => simp [historyLaw, bridgeEver, Distribution.prob_pointMass]
  | succ n ih =>
    have hstep : (historyLaw K (n + 1)).prob (bridgeEver P (n + 1)) ≤
        (historyLaw K n).prob (bridgeEver P n) + price := by
      rw [historyLaw, StarWindowBridge.prob_map]
      simp only [bridgeEver, Fin.init_snoc, Fin.snoc_last]
      apply le_trans (prob_or_le (joint (historyLaw K n) (K n)) _ _)
      rw [prob_joint_fst_event]
      exact add_le_add le_rfl (prob_joint_le _ _ _ (hconditional n (Nat.lt_succ_self n)))
    calc
      _ ≤ (historyLaw K n).prob (bridgeEver P n) + price := hstep
      _ ≤ (n : ℝ) * price + price := add_le_add (ih (fun j hj => hconditional j (Nat.lt_succ_of_lt hj))) le_rfl
      _ = _ := by push_cast; ring
end StarWindowLocal

namespace StarWindowLocal
open PhysicalPathCover PhysicalPathCover.Mixed FiniteLaw
variable {T U : Type*} [Fintype T] [DecidableEq T] [Fintype U] [DecidableEq U]
variable (M : Matching T) (B : T → U → Prop)

/-- The actual HP row marginal gives 16/d_R(t), using the terminal's OWN
reference degree in its access lower bound. -/
theorem hp_reference_spoke_tariff (μ : Distribution (Outcome M B))
    (hm : ∀ t u, μ.prob (fun q => t ∈ q.1.val u) ≤ 2 * rowProbability B t u)
    (dR : T → ℝ) (hd : ∀ t, 0 < dR t)
    (hrow : ∀ t, dR t / 8 ≤ (terminalDegree B t : ℝ)) (t : T) (u : U) :
    μ.prob (fun q => t ∈ q.1.val u) ≤ 16 / dR t := by
  have ht := hd t
  apply (hm t u).trans
  unfold rowProbability
  split_ifs
  · have hdegree : (0 : ℝ) < terminalDegree B t := (by positivity : 0 < dR t / 8).trans_le (hrow t)
    calc
      2 * (1 / (terminalDegree B t : ℝ)) = 2 / (terminalDegree B t : ℝ) := by ring
      _ ≤ 16 / dR t := (div_le_div_iff₀ hdegree ht).mpr (by linarith [hrow t])
  · simp only [mul_zero]
    positivity
end StarWindowLocal
