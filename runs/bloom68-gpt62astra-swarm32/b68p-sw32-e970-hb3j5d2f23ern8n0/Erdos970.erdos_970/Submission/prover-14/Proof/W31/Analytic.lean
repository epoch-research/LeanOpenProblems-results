import Submission.Proof.W31.OrdinaryStep
import Submission.Proof.W31.Barrier
import Submission.Proof.Profile4.StepBarrier

/-! # Unconditional analytic inputs for the passed-prime recursion

The witnesses are the concrete clamped derivative `Profile4.Hc` and
`Profile4.J K 1`. The two onsets are ordinary energy and integer endpoint
onsets, not logarithmic ones. `analyticPackage` has no assumptions. -/

namespace Pass31
open Real

/-- Literal strict/closed flag, with the integer power `beta` in the denominator.
A prime tied at both original endpoints is excluded. -/
theorem Good.quadClosed_switch {s : State} (hs : s.Good) :
    s.quadClosed = (if log s.w ≤ s.ell/(beta s.σ : ℝ) then false else true) := by
  rw [cast_beta]
  by_cases h : log s.w ≤ s.ell/Profile4.cut s.σ
  · rw [if_pos h]; cases hf : s.quadClosed with
    | false => rfl
    | true => exact (h.not_gt ((Good.quadClosed_iff hs).mp hf)).elim
  · exact (if_neg h).symm ▸ (Good.quadClosed_iff hs).mpr (lt_of_not_ge h)

/-- The exact operator equality with both cutoff coordinates written explicitly. -/
theorem Good.Q_eq_prime_min {s : State} (hs : s.Good) (j : ℕ) (g : Bool → ℝ → ℝ) :
    Q j g s = Profile4.Q j (if log s.w ≤ s.ell/(beta s.σ : ℝ) then false else true)
      s.ell (min (log s.w/s.ell) (1/Profile4.cut s.σ)) (g (!s.σ)) := by
  rw [Good.Q_eq_profileQ hs, Good.quadClosed_switch hs, Good.radius_eq_min hs]

/-- The ratio `Hc / b` decays to **any** polynomial order, simultaneously in both
phases. In particular the order-two bound holds already for `u ≥ 1`, rather than
merely after an unspecified moving threshold. -/
theorem Hc_ratio_tail (n : ℕ) : ∃ D ≥ (0 : ℝ), ∀ σ u, 1 ≤ u →
    Profile4.Hc σ u ≤ D * b u / (1+u)^n := by
  obtain ⟨D, hD, hd⟩ := Profile4.Hc_decay (↑(n+2) : ℝ)
  refine ⟨D, hD, fun σ u hu ↦ ?_⟩
  have hpos : 0 < 1+u := by linarith
  have hpoly : (1+u)^(n+2) ≤ (exp u)^(n+2) :=
    pow_le_pow_left₀ hpos.le (by simpa [add_comm] using add_one_le_exp u) _
  calc
    Profile4.Hc σ u ≤ |Profile4.Hc σ u| := le_abs_self _
    _ ≤ D * exp (-(↑(n+2) : ℝ)*u) := hd σ u hu
    _ = D * ((exp u)^(n+2))⁻¹ := by rw [neg_mul, exp_neg, exp_nat_mul]
    _ ≤ D * ((1+u)^(n+2))⁻¹ := mul_le_mul_of_nonneg_left
      (inv_anti₀ (pow_pos hpos _) hpoly) hD
    _ = D * b u / (1+u)^n := by rw [pow_add, mul_inv_rev, b, one_div, div_eq_mul_inv, mul_assoc]

/-- The all-state degree-two estimate even needs no lower bound on `w` beyond goodness. -/
theorem Q_two_Hc_uniform : ∃ C ≥ (0 : ℝ), ∀ s : State, s.Good →
    |Q 2 Profile4.Hc s - Profile4.Hc s.σ s.param| ≤ C * b s.param / s.ell := by
  obtain ⟨C, hC, h⟩ := Profile4.Q_two_Hc_error_shape
  refine ⟨C, hC, fun s hs ↦ ?_⟩
  rw [Good.Q_eq_profileQ hs, ← bar_eq_b]
  exact h s.σ s.quadClosed (Good.ell_pos hs) (Good.one_le_param hs)

/-- `QBounds` and positivity of its slack with the *actual*, normalized profiles. -/
theorem profile4_QBounds : ∃ K > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∃ c > (0 : ℝ),
    ∃ E0 > (0 : ℝ), ∃ W0 : ℕ, 2 ≤ W0 ∧ QBounds Profile4.Hc (Profile4.J K 1) C c E0 W0 := by
  obtain ⟨K, hK, C, hC, c, hc, L0, _, U0, hU, h⟩ := Profile4.pass_bounds
  obtain ⟨E0, hE0, W0, hW0, run⟩ := exists_quad_onsets L0 U0 hU.le
  refine ⟨K, hK, C, hC, c, hc, E0, hE0, W0, hW0, ?_⟩
  have step (s : State) (hs : s.Good) (hE : E0 ≤ s.E) (hw : W0 ≤ s.w) :
      |Q 2 Profile4.Hc s - Profile4.Hc s.σ s.param| ≤ C*b s.param/s.ell ∧
      c*b s.param ≤ Q 3 (Profile4.J K 1) s - Profile4.J K 1 s.σ s.param := by
    obtain ⟨hL, hr⟩ := run s hs hE hw
    rw [Good.Q_eq_profileQ hs, Good.Q_eq_profileQ hs, ← bar_eq_b]
    exact h s.ell hL s.σ s.quadClosed s.param (Good.one_le_param hs) hr
  exact ⟨fun s hs hE hw ↦ (step s hs hE hw).1, fun s hs hE hw ↦ (step s hs hE hw).2⟩

/-- Unconditional at every nonnegative multiplier `K`; `J` is normalized with a *unit*
coefficient of `b`, as needed for the moving-slab floor. -/
theorem profile4_ProfileLaw {K : ℝ} (hK : 0 ≤ K) :
    ProfileLaw Profile4.Hc (Profile4.J K 1) K :=
  ⟨hK, fun σ u _ ↦ (Profile4.Hc_pos σ u).le,
    fun σ u _ ↦ by rw [Profile4.J, one_mul, bar_eq_b]⟩

/-- Outputs consumed by the discrete induction, with no hidden premise on a sieve or on
prime sums. The two positive constants have distinct roles: `K` shapes `J`, `c` is the
quantitative degree-three surplus. -/
structure AnalyticData (H J : Bool → ℝ → ℝ) (K C c E0 : ℝ) (W0 : ℕ) : Prop where
  q : QBounds H J C c E0 W0
  law : ProfileLaw H J K
  K_pos : 0 < K
  C_nonneg : 0 ≤ C
  c_pos : 0 < c
  E0_pos : 0 < E0
  two_le_W0 : 2 ≤ W0
  H_pos : ∀ σ u, 0 < H σ u
  H_cont : ∀ σ, Continuous (H σ)
  H_le_eight : ∀ σ u, H σ u ≤ 8
  exp_decay : ∀ A : ℝ, ∃ D ≥ (0 : ℝ), ∀ σ u, 1 ≤ u → |H σ u| ≤ D*exp (-A*u)
  ratio_tail : ∀ n : ℕ, ∃ D ≥ (0 : ℝ), ∀ σ u, 1 ≤ u → H σ u ≤ D*b u/(1+u)^n

/-- The analytic package on passed states. The realizers also have globally positive,
continuous, bounded `H`, uniform rapid decay, and the required order-two ratio tail. -/
theorem analyticPackage : ∃ (H J : Bool → ℝ → ℝ) (K C c E0 : ℝ) (W0 : ℕ),
    AnalyticData H J K C c E0 W0 := by
  obtain ⟨K, hK, C, hC, c, hc, E0, hE, W0, hw, hq⟩ := profile4_QBounds
  exact ⟨Profile4.Hc, Profile4.J K 1, K, C, c, E0, W0, hq, profile4_ProfileLaw hK.le,
    hK, hC, hc, hE, hw, Profile4.Hc_pos, Profile4.cont_Hc, Profile4.Hc_le_eight,
    Profile4.Hc_decay, Hc_ratio_tail⟩

/-- Direct projection in the form used by `ProfileLaw.large_log_w_of_lower_pos`. -/
theorem AnalyticData.order_two {H J : Bool → ℝ → ℝ} {K C c E0 : ℝ} {W0 : ℕ}
    (a : AnalyticData H J K C c E0 W0) : ∃ D ≥ (0 : ℝ), ∀ σ u, 1 ≤ u →
    H σ u ≤ D*b u/(1+u)^2 := a.ratio_tail 2

/-- Order one is the input to the bounded-tiny-endpoint induction. -/
theorem AnalyticData.order_one {H J : Bool → ℝ → ℝ} {K C c E0 : ℝ} {W0 : ℕ}
    (a : AnalyticData H J K C c E0 W0) : ∃ D ≥ (0 : ℝ), ∀ σ u, 1 ≤ u →
    H σ u ≤ D*b u/(1+u) := by simpa only [pow_one] using a.ratio_tail 1

/-- Conjunction-only interface, for callers who want to destructure the package without
using any projections from `AnalyticData`. All constants precede all states. -/
theorem analyticPackage_explicit : ∃ (H J : Bool → ℝ → ℝ) (K C c E0 : ℝ) (W0 : ℕ),
    QBounds H J C c E0 W0 ∧ ProfileLaw H J K ∧ 0 < K ∧ 0 ≤ C ∧ 0 < c ∧ 0 < E0 ∧ 2 ≤ W0 ∧
    (∀ σ, Continuous (H σ)) ∧ (∀ σ u, 0 < H σ u ∧ H σ u ≤ 8) ∧
    (∃ D ≥ (0 : ℝ), ∀ σ u, 1 ≤ u → H σ u ≤ D*b u/(1+u)^2) := by
  obtain ⟨H,J,K,C,c,E0,W0,a⟩ := analyticPackage
  exact ⟨H,J,K,C,c,E0,W0,a.q,a.law,a.K_pos,a.C_nonneg,a.c_pos,a.E0_pos,a.two_le_W0,
    a.H_cont,fun σ u ↦ ⟨a.H_pos σ u,a.H_le_eight σ u⟩,a.order_two⟩

end Pass31
