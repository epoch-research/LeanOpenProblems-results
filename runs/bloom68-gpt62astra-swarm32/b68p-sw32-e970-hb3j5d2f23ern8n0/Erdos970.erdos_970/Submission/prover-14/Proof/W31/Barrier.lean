import Submission.Proof.W31.PassState

/-! # Two-sided transport on the ordinary passed-prime tree

`QBounds` is the only analytic input to transport. In particular we do not
apply a quadrature estimate at endpoints `w < W0`. The comparison is additive
in the two barrier defects, not an iteration of a relative error per generation.

* `QBounds.transport_above_slab` gives both surpluses uniformly.
* `QBounds.slab_zero`, `QBounds.slab_unit` and `QBounds.slab_bounded_tiny`
  propagate a user-supplied base comparison without depth-dependent losses.
* `ProfileLaw.compact_comparison` turns the propagated inequalities into
  two positive constant multiples of `E/ell²` on a compact parameter range.
-/

namespace Pass31

open Finset Real Set Filter

variable {H J : Bool → ℝ → ℝ} {C c E0 K0 : ℝ} {W0 : ℕ}

/-- The two discrete quadrature statements, both only above the onsets. -/
structure QBounds (H J : Bool → ℝ → ℝ) (C c E0 : ℝ) (W0 : ℕ) : Prop where
  h2 : ∀ s : State, s.Good → E0 ≤ s.E → W0 ≤ s.w →
    |Q 2 H s - H s.σ s.param| ≤ C * b s.param / s.ell
  h3 : ∀ s : State, s.Good → E0 ≤ s.E → W0 ≤ s.w →
    c * b s.param ≤ Q 3 J s - J s.σ s.param

/-- The shape assumptions needed for the elementary estimates on the barriers.
Neither strict positivity nor tail decay is needed for the upper barrier floor. -/
structure ProfileLaw (H J : Bool → ℝ → ℝ) (K0 : ℝ) : Prop where
  K_nonneg : 0 ≤ K0
  H_nonneg : ∀ σ u, 1 ≤ u → 0 ≤ H σ u
  J_eq : ∀ σ u, 1 ≤ u → J σ u = K0 * H σ u - b u

theorem Good.E_pos {s : State} (hs : s.Good) : 0 < s.E :=
  (Nat.cast_pos.mpr ((by decide : 0 < 2).trans_le hs.1)).trans_le hs.2

theorem Good.scale_pos {s : State} (hs : s.Good) : 0 < s.E / s.ell^2 :=
  div_pos (Good.E_pos hs) (pow_pos (Good.ell_pos hs) _)

lemma b_pos_of_one_le {u : ℝ} (hu : 1 ≤ u) : 0 < b u := by
  have : 0 < 1 + u := by linarith
  unfold b; positivity

lemma b_le_one_of_one_le {u : ℝ} (hu : 1 ≤ u) : b u ≤ 1 := by
  have hv : 1 ≤ 1 + u := by linarith
  exact (div_le_one (pow_pos (zero_lt_one.trans_le hv) 2)).2 (one_le_pow₀ hv)

/-- Uniform power floor for the reciprocal-square profile. -/
noncomputable def floorCoeff : ℝ := (log 2 / 2)^2

theorem floorCoeff_pos : 0 < floorCoeff := by
  have h : 0 < log 2 := log_pos (by norm_num)
  unfold floorCoeff; positivity

theorem Good.param_le_ell_div_log_two {s : State} (hs : s.Good) :
    s.param ≤ s.ell / log 2 := by
  exact div_le_div_of_nonneg_left (Good.ell_pos hs).le (log_pos (by norm_num))
    (log_le_log (by norm_num) (by exact_mod_cast hs.1))

theorem Good.b_lower {s : State} (hs : s.Good) : floorCoeff / s.ell^2 ≤ b s.param := by
  have hl := Good.ell_pos hs
  have h2 : 0 < log 2 := log_pos (by norm_num)
  have hu := Good.one_le_param hs
  have hp := Good.param_le_ell_div_log_two hs
  have hsum : 1 + s.param ≤ 2 * s.ell / log 2 := by
    rw [mul_div_assoc]; linarith only [hu, hp]
  calc
    floorCoeff / s.ell^2 = 1 / (2 * s.ell / log 2)^2 := by
      unfold floorCoeff; field_simp
    _ ≤ b s.param := one_div_le_one_div_of_le (pow_pos (by linarith : 0 < 1 + s.param) _)
      (pow_le_pow_left₀ (by linarith) hsum 2)

/-- Exact transfer identity, before any discrete error estimates are used. -/
theorem transfer_barrier (H J : Bool → ℝ → ℝ) (r : ℝ) {s : State} (hs : s.Good) :
    s.transfer (barrier H J r) = s.E / s.ell^2 * (Q 2 H s + r / s.ell * Q 3 J s) := by
  unfold State.transfer Q
  rw [mul_add, mul_sum, ← mul_assoc, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro p hp
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (mem_kids.mp hp).2.1.ne_zero
  have hl := (Good.ell_pos hs).ne'
  have hl' := (Good.ell_pos (good_child hp)).ne'
  unfold barrier
  rw [child_E, child_σ]
  field_simp

/-- Common, unscaled additive surplus on *both* sides of the comparison. -/
noncomputable def transportSlack (c t : ℝ) (s : State) : ℝ :=
  (c/2) * t * s.E * b s.param / s.ell^3

lemma transportSlack_nonneg {s : State} (hs : s.Good) {t : ℝ} (hc : 0 ≤ c) (ht : 0 ≤ t) :
    0 ≤ transportSlack c t s := by
  have he := Good.E_pos hs
  have hl := Good.ell_pos hs
  have hb := b_pos_of_one_le (Good.one_le_param hs)
  unfold transportSlack; positivity

/-- At a good, large endpoint the sub- and super-solution have the same slack.
The budget `2*C ≤ c*t` absorbs the entire `Q 2` error, independently of depth. -/
theorem QBounds.transport (q : QBounds H J C c E0 W0) {t : ℝ}
    (ht : 0 ≤ t) (htC : 2*C ≤ c*t) {s : State} (hs : s.Good)
    (hE : E0 ≤ s.E) (hw : W0 ≤ s.w) :
    transportSlack c t s ≤ s.transfer (barrier H J t) - barrier H J t s ∧
    transportSlack c t s ≤ barrier H J (-t) s - s.transfer (barrier H J (-t)) := by
  have hl := Good.ell_pos hs
  have hb := (b_pos_of_one_le (Good.one_le_param hs)).le
  obtain ⟨hmin, hmax⟩ := abs_le.mp (q.h2 s hs hE hw)
  have hj := mul_le_mul_of_nonneg_left (q.h3 s hs hE hw) (div_nonneg ht hl.le)
  have hminor : (c/2)*t*b s.param / s.ell ≤
      t/s.ell * (c*b s.param) - C*b s.param / s.ell := calc
    _ ≤ (c*t-C)*b s.param / s.ell :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith only [htC]) hb) hl.le
    _ = _ := by ring
  have hsl : transportSlack c t s = s.E / s.ell^2 * ((c/2)*t*b s.param / s.ell) := by
    unfold transportSlack; ring
  rw [hsl, transfer_barrier H J t hs, transfer_barrier H J (-t) hs]
  unfold barrier
  rw [← mul_sub, ← mul_sub]
  constructor <;> apply mul_le_mul_of_nonneg_left _ (Good.scale_pos hs).le
  · linarith only [hminor, hj, hmin]
  · simp only [neg_div, neg_mul]
    linarith only [hminor, hj, hmax]

/-- The lower bound for the `b` part of either barrier is uniform even at very
small endpoints. -/
theorem Good.poly_floor {s : State} (hs : s.Good) {t : ℝ} (ht : 0 ≤ t) :
    floorCoeff * t * s.E / s.ell^5 ≤ t * s.E * b s.param / s.ell^3 := calc
  _ = t * s.E / s.ell^3 * (floorCoeff / s.ell^2) := by ring
  _ ≤ t * s.E / s.ell^3 * b s.param := mul_le_mul_of_nonneg_left (Good.b_lower hs)
    (div_nonneg (mul_nonneg ht (Good.E_pos hs).le) (pow_nonneg (Good.ell_pos hs).le _))
  _ = _ := by ring

/-- Upper barrier dominates its positive reciprocal-square term. The stronger
onset `2*K0*t ≤ ell` in `upper_floor` also keeps half the original H profile. -/
theorem ProfileLaw.upper_b {s : State} (law : ProfileLaw H J K0) (hs : s.Good) {t : ℝ}
    (hKt : K0*t ≤ s.ell) : t*s.E*b s.param / s.ell^3 ≤ barrier H J (-t) s := by
  have hl := Good.ell_pos hs
  have hu := Good.one_le_param hs
  have hcoef : 0 ≤ 1 - K0*t/s.ell := sub_nonneg.mpr ((div_le_one hl).mpr hKt)
  calc
    _ = s.E / s.ell^2 * (t/s.ell * b s.param) := by ring
    _ ≤ s.E / s.ell^2 * (t/s.ell * b s.param + (1-K0*t/s.ell)*H s.σ s.param) := by
      apply mul_le_mul_of_nonneg_left _ (Good.scale_pos hs).le
      exact le_add_of_nonneg_right (mul_nonneg hcoef (law.H_nonneg _ _ hu))
    _ = barrier H J (-t) s := by rw [barrier, law.J_eq _ _ hu]; ring

theorem ProfileLaw.upper_floor {s : State} (law : ProfileLaw H J K0) (hs : s.Good) {t : ℝ}
    (ht : 0 ≤ t) (h2Kt : 2*K0*t ≤ s.ell) :
    floorCoeff * t * s.E / s.ell^5 ≤ barrier H J (-t) s :=
  (Good.poly_floor hs ht).trans <| law.upper_b hs (by linarith [mul_nonneg law.K_nonneg ht])

theorem ProfileLaw.upper_pos {s : State} (law : ProfileLaw H J K0) (hs : s.Good) {t : ℝ}
    (ht : 0 < t) (h2Kt : 2*K0*t ≤ s.ell) : 0 < barrier H J (-t) s :=
  lt_of_lt_of_le (div_pos (mul_pos (mul_pos floorCoeff_pos ht) (Good.E_pos hs))
    (pow_pos (Good.ell_pos hs) _)) (law.upper_floor hs ht.le h2Kt)

/-- Uniform for `t ≥ 1`; this is the only growth fact needed to absorb bounded
sources and bounded small-endpoint counts. -/
lemma exists_poly_floor_gt {k : ℝ} (hk : 0 < k) (R : ℝ) :
    ∃ L : ℝ, ∀ s : State, s.Good → L ≤ s.ell → ∀ t : ℝ, 1 ≤ t →
      R < k*t*s.E / s.ell^5 := by
  obtain ⟨L,hL⟩ := eventually_atTop.mp
    (((tendsto_exp_div_pow_atTop 5).const_mul_atTop hk).eventually_gt_atTop R)
  refine ⟨L, fun s hs h t ht => ?_⟩
  have h' : R < k * (exp s.ell / s.ell^5) := hL _ h
  rw [show exp s.ell = s.E from exp_log (Good.E_pos hs)] at h'
  calc
    R < k * (s.E / s.ell^5) := h'
    _ = k*1*(s.E / s.ell^5) := by ring
    _ ≤ k*t*(s.E / s.ell^5) := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ht hk.le) (div_nonneg (Good.E_pos hs).le
        (pow_nonneg (Good.ell_pos hs).le _))
    _ = _ := by ring

/-- In particular the unscaled common slack strictly exceeds one at high levels,
and any fixed positive upper multiplier can absorb a unit source. -/
theorem exists_transportSlack_gt (hc : 0 < c) (R : ℝ) :
    ∃ L : ℝ, ∀ s : State, s.Good → L ≤ s.ell → ∀ t : ℝ, 1 ≤ t → R < transportSlack c t s := by
  obtain ⟨L,hL⟩ := exists_poly_floor_gt (mul_pos (half_pos hc) floorCoeff_pos) R
  refine ⟨L, fun s hs h t ht => (hL s hs h t ht).trans_le ?_⟩
  calc
    _ = (c/2) * (floorCoeff*t*s.E / s.ell^5) := by ring
    _ ≤ (c/2) * (t*s.E*b s.param / s.ell^3) := mul_le_mul_of_nonneg_left
      (Good.poly_floor hs (zero_le_one.trans ht)) (half_pos hc).le
    _ = transportSlack c t s := by unfold transportSlack; ring

/-- Exact sign test. On a base slab `ell ≤ A*t` the sufficient high-parameter
tail bound is `(A+K0)*H ≤ b`; no relative-error estimate on `Wlo` is needed. -/
theorem ProfileLaw.lower_nonpos_iff (law : ProfileLaw H J K0) {s : State} (hs : s.Good) (t : ℝ) :
    barrier H J t s ≤ 0 ↔ (s.ell + K0*t)*H s.σ s.param ≤ t*b s.param := by
  rw [barrier, law.J_eq _ _ (Good.one_le_param hs)]
  simp only [mul_nonpos_iff, (Good.scale_pos hs).le, (Good.scale_pos hs).not_ge,
    true_and, false_and, or_false]
  have hl := Good.ell_pos hs
  rw [show H s.σ s.param + t/s.ell*(K0*H s.σ s.param - b s.param) =
      ((s.ell+K0*t)*H s.σ s.param - t*b s.param)/s.ell by field_simp; ring,
    div_le_iff₀ hl, zero_mul, sub_nonpos]

theorem ProfileLaw.lower_nonpos_on_slab (law : ProfileLaw H J K0) {s : State} (hs : s.Good)
    {A t : ℝ} (ht : 0 ≤ t) (hslab : s.ell ≤ A*t)
    (htail : (A+K0)*H s.σ s.param ≤ b s.param) : barrier H J t s ≤ 0 := by
  apply (law.lower_nonpos_iff hs t).mpr
  calc
    _ ≤ (A*t+K0*t)*H s.σ s.param := mul_le_mul_of_nonneg_right
      (add_le_add_left hslab _) (law.H_nonneg _ _ (Good.one_le_param hs))
    _ = t*((A+K0)*H s.σ s.param) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left htail ht

/-- Tiny endpoints are allowed *no* `QBounds`. One power of decay of `H/b`
suffices for the direct lower comparison when `t` is large. -/
theorem ProfileLaw.lower_nonpos_small (law : ProfileLaw H J K0) {D U : ℝ}
    (hD : 0 ≤ D) (hU : 0 ≤ U) (htail : ∀ σ u, U ≤ u → H σ u ≤ D*b u/(1+u))
    {s : State} (hs : s.Good) (hw : s.w < W0) {t : ℝ}
    (hL : U*log W0 ≤ s.ell) (ht : 2*D*log W0 ≤ t) (hKt : K0*t ≤ s.ell) :
    barrier H J t s ≤ 0 := by
  have hl := Good.ell_pos hs
  have hlw := Good.log_w_pos hs
  have hlog : log s.w ≤ log W0 := log_le_log (by exact_mod_cast ((by decide : 0 < 2).trans_le hs.1))
    (by exact_mod_cast hw.le)
  have hu := Good.one_le_param hs
  have hu' : U ≤ s.param := (le_div_iff₀ hlw).2 ((mul_le_mul_of_nonneg_left hlog hU).trans hL)
  have hp : 0 < 1+s.param := by linarith
  have hratio : s.ell/(1+s.param) ≤ log W0 := by
    apply le_trans _ hlog
    apply (div_le_iff₀ hp).2
    calc
      s.ell = log s.w * s.param := by rw [State.param]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hlw.le
  have hb := (b_pos_of_one_le hu).le
  apply (law.lower_nonpos_iff hs t).2
  calc
    _ ≤ 2*s.ell * H s.σ s.param := mul_le_mul_of_nonneg_right (by linarith only [hKt])
      (law.H_nonneg _ _ hu)
    _ ≤ 2*s.ell * (D*b s.param/(1+s.param)) := mul_le_mul_of_nonneg_left (htail _ _ hu')
      (by linarith)
    _ = (2*D)*(s.ell/(1+s.param))*b s.param := by ring
    _ ≤ (2*D)*log W0*b s.param := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hratio (by linarith)) hb
    _ ≤ _ := mul_le_mul_of_nonneg_right ht hb

/-- A moving level eventually exceeds any fixed level at the same time that
`t` exceeds any prescribed fixed threshold. -/
lemma exists_moving_onset {A : ℝ} (hA : 0 < A) (t₀ L : ℝ) :
    ∃ T ≥ (1 : ℝ), ∀ t ≥ T, t₀ ≤ t ∧ L ≤ A*t := by
  refine ⟨max 1 (max t₀ (L/A)), le_max_left .., fun t ht => ?_⟩
  have h := (le_max_right ..).trans ht
  exact ⟨(le_max_left ..).trans h, (div_le_iff₀' hA).mp ((le_max_right ..).trans h)⟩

/-- For a nonnegative target bounded by `R` at `w<W0` (including identically
zero), both tiny-endpoint inputs follow eventually, separately, without a
recursion or a prime-sum estimate there. One can use `A/2` instead of `A` to
include the base if `4*K0 ≤ A`. -/
theorem ProfileLaw.tiny_bounds_eventually (law : ProfileLaw H J K0) {D U A a d : ℝ}
    (hD : 0 ≤ D) (hU : 0 ≤ U) (htail : ∀ σ u, U ≤ u → H σ u ≤ D*b u/(1+u))
    (W0 : ℕ) (R : ℝ) (hA : 0 < A) (hK : 2*K0 ≤ A) (ha : 0 ≤ a) (hd : 0 < d) :
    ∃ T ≥ (1 : ℝ), ∀ t ≥ T, ∀ s : State, s.Good → A*t ≤ s.ell → s.w < W0 →
      a * barrier H J t s ≤ 0 ∧ R ≤ d * barrier H J (-t) s := by
  obtain ⟨L,hL⟩ := exists_poly_floor_gt floorCoeff_pos (R/d)
  obtain ⟨T,hT,h⟩ := exists_moving_onset hA (2*D*log W0) (max L (U*log W0))
  refine ⟨T,hT,fun t ht s hs hlevel hw => ?_⟩
  obtain ⟨ht', hl'⟩ := h t ht
  have ht1 := hT.trans ht
  have ht0 := zero_le_one.trans ht1
  have h2Kt := (mul_le_mul_of_nonneg_right hK ht0).trans hlevel
  have hK' : K0*t ≤ s.ell := by linarith [mul_nonneg law.K_nonneg ht0]
  constructor
  · exact mul_nonpos_of_nonneg_of_nonpos ha (law.lower_nonpos_small hD hU htail hs hw
      ((le_max_right ..).trans (hl'.trans hlevel)) ht' hK')
  · apply (div_le_iff₀' hd).mp
    exact (hL s hs ((le_max_left ..).trans (hl'.trans hlevel)) t ht1).le.trans
      (law.upper_floor hs ht0 h2Kt)

/-- Uniform positive minimum and finite maximum, simultaneously for the two phases. -/
lemma compact_profile_bounds (H : Bool → ℝ → ℝ) {S : ℝ} (hS : 1 ≤ S)
    (hcont : ∀ σ, ContinuousOn (H σ) (Icc 1 S))
    (hpos : ∀ σ u, u ∈ Icc 1 S → 0 < H σ u) :
    ∃ m > 0, ∃ M > 0, ∀ σ u, u ∈ Icc 1 S → m ≤ H σ u ∧ H σ u ≤ M := by
  have single (σ : Bool) : ∃ m > 0, ∃ M > 0, ∀ u ∈ Icc 1 S, m ≤ H σ u ∧ H σ u ≤ M := by
    obtain ⟨x, hx, hx'⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hS) (hcont σ)
    obtain ⟨y, hy, hy'⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hS) (hcont σ)
    exact ⟨_, hpos σ x hx, _, hpos σ y hy, fun u hu =>
      ⟨isMinOn_iff.mp hx' u hu, isMaxOn_iff.mp hy' u hu⟩⟩
  obtain ⟨m₀, hm₀, M₀, hM₀, h₀⟩ := single false
  obtain ⟨m₁, hm₁, M₁, hM₁, h₁⟩ := single true
  refine ⟨min m₀ m₁, lt_min hm₀ hm₁, max M₀ M₁, hM₀.trans_le (le_max_left ..), ?_⟩
  intro σ u hu
  cases σ with
  | false => exact ⟨(min_le_left ..).trans (h₀ u hu).1, (h₀ u hu).2.trans (le_max_left ..)⟩
  | true => exact ⟨(min_le_right ..).trans (h₁ u hu).1, (h₁ u hu).2.trans (le_max_right ..)⟩

/-- Both signs of the perturbation are allowed. Constants are independent of
`t`, `E`, `w` and the phase, for the given compact interval. -/
theorem ProfileLaw.compact_barrier (law : ProfileLaw H J K0) {S : ℝ} (hS : 1 ≤ S)
    (hcont : ∀ σ, ContinuousOn (H σ) (Icc 1 S))
    (hpos : ∀ σ u, u ∈ Icc 1 S → 0 < H σ u) :
    ∃ ε > 0, ∃ m > 0, ∃ M > 0, ∀ s : State, s.Good → s.param ≤ S →
      ∀ r : ℝ, |r| / s.ell ≤ ε →
        m * (s.E / s.ell^2) ≤ barrier H J r s ∧ barrier H J r s ≤ M * (s.E / s.ell^2) := by
  obtain ⟨m, hm, M, hM, hbounds⟩ := compact_profile_bounds H hS hcont hpos
  have hkM := mul_nonneg law.K_nonneg hM.le
  have hD : 0 < K0*M+1 := by linarith
  refine ⟨(m/2)/(K0*M+1), div_pos (half_pos hm) hD, m/2, half_pos hm,
    M+m/2, add_pos hM (half_pos hm), ?_⟩
  intro s hs hS' r hr
  have hu := Good.one_le_param hs
  obtain ⟨hmin, hmax⟩ := hbounds s.σ s.param ⟨hu, hS'⟩
  have hj : |J s.σ s.param| ≤ K0*M+1 := by
    rw [law.J_eq _ _ hu, abs_le]
    constructor
    · linarith only [hkM, mul_nonneg law.K_nonneg (hm.le.trans hmin), b_le_one_of_one_le hu]
    · linarith only [mul_le_mul_of_nonneg_left hmax law.K_nonneg, b_pos_of_one_le hu]
  have herr : |r / s.ell * J s.σ s.param| ≤ m/2 := calc
    _ = |r| / s.ell * |J s.σ s.param| := by rw [abs_mul, abs_div, abs_of_pos (Good.ell_pos hs)]
    _ ≤ (m/2)/(K0*M+1) * (K0*M+1) := mul_le_mul hr hj (abs_nonneg _) (div_pos (half_pos hm) hD).le
    _ = m/2 := div_mul_cancel₀ _ hD.ne'
  have ⟨hlo, hhi⟩ := abs_le.mp herr
  rw [barrier, mul_comm (m/2), mul_comm (M+m/2)]
  constructor <;> apply mul_le_mul_of_nonneg_left _ (Good.scale_pos hs).le <;>
    linarith only [hlo, hhi, hmin, hmax]

/-- Uniform high-endpoint version in the moving-slab parameters. In particular,
`R = 1` gives strict unit slack in each unscaled comparison. -/
theorem QBounds.transport_above_slab (q : QBounds H J C c E0 W0) {A : ℝ}
    (hc : 0 < c) (hA : 0 < A) (R : ℝ) :
    ∃ T ≥ (1 : ℝ), ∀ t ≥ T, ∀ s : State, s.Good → A*t ≤ s.ell → W0 ≤ s.w →
      R < transportSlack c t s ∧
      transportSlack c t s ≤ s.transfer (barrier H J t) - barrier H J t s ∧
      transportSlack c t s ≤ barrier H J (-t) s - s.transfer (barrier H J (-t)) := by
  obtain ⟨L,hL⟩ := exists_transportSlack_gt hc R
  obtain ⟨T,hT,h⟩ := exists_moving_onset hA (2*C/c) (max L E0)
  refine ⟨T,hT,fun t ht s hs hlev hw => ?_⟩
  obtain ⟨hC,hL'⟩ := h t ht
  have hE : E0 ≤ s.E := ((le_max_right ..).trans (hL'.trans hlev)).trans (log_le_self (Good.E_pos hs).le)
  exact ⟨hL s hs ((le_max_left ..).trans (hL'.trans hlev)) t (hT.trans ht),
    q.transport (zero_le_one.trans (hT.trans ht)) ((div_le_iff₀' hc).mp hC) hs hE hw⟩

/-- Convert the `A=1` instance of a rapid-decay Big-O input for `H/b` into
the single pair of constants used by `tiny_bounds_eventually`. -/
theorem exists_ratioTail_of_isBigO
    (htail : ∀ σ, (fun u : ℝ => H σ u / b u) =O[atTop] (fun u : ℝ => 1/(1+u))) :
    ∃ D ≥ (0:ℝ), ∃ U ≥ (1:ℝ), ∀ σ u, U ≤ u → H σ u ≤ D*b u/(1+u) := by
  have one (σ : Bool) : ∃ D ≥ (0:ℝ), ∃ U ≥ (1:ℝ), ∀ u ≥ U, H σ u ≤ D*b u/(1+u) := by
    obtain ⟨D,hD,h⟩ := (htail σ).exists_nonneg
    obtain ⟨U,hU⟩ := eventually_atTop.mp h.bound
    refine ⟨D,hD,max 1 U,le_max_left ..,fun u hu => ?_⟩
    have h1 := (le_max_left ..).trans hu
    have hb := b_pos_of_one_le h1
    have hr : ‖H σ u / b u‖ ≤ D*‖1/(1+u)‖ := hU u ((le_max_right ..).trans hu)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ 1/(1+u))] at hr
    calc H σ u ≤ D*(1/(1+u))*b u := (div_le_iff₀ hb).mp ((le_abs_self _).trans hr)
         _ = _ := by ring
  obtain ⟨D₀,hD₀,U₀,hU₀,h₀⟩ := one false
  obtain ⟨D₁,_,U₁,_,h₁⟩ := one true
  refine ⟨max D₀ D₁,hD₀.trans (le_max_left ..),max U₀ U₁,hU₀.trans (le_max_left ..),?_⟩
  intro σ u hu
  have h1 := hU₀.trans ((le_max_left ..).trans hu)
  have hwiden (D : ℝ) (h : D ≤ max D₀ D₁) : D*b u/(1+u) ≤ max D₀ D₁*b u/(1+u) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h (b_pos_of_one_le h1).le) (by linarith)
  cases σ with
  | false => exact (h₀ u ((le_max_left ..).trans hu)).trans (hwiden _ (le_max_left ..))
  | true => exact (h₁ u ((le_max_right ..).trans hu)).trans (hwiden _ (le_max_right ..))

/-- Optional base-slab gate for a constructive lower-bound caller: if the lower
barrier is positive on the slab, primes with log of order `t` really fit
below its endpoint. Two powers of decay of `H/b` suffice. -/
theorem ProfileLaw.large_log_w_of_lower_pos (law : ProfileLaw H J K0) {A D U t : ℝ}
    (hA : 0 < A) (hK : K0 ≤ A) (hD : 0 ≤ D) (hD' : 128*D ≤ A) (hU : 8*U ≤ A)
    (htail : ∀ σ u, U ≤ u → H σ u ≤ D*b u/(1+u)^2) (ht : 0 ≤ t)
    {s : State} (hs : s.Good) (hbase : A*t/2 ≤ s.ell) (hbase' : s.ell ≤ A*t)
    (hpos : 0 < barrier H J t s) : 4*t < log s.w := by
  by_contra! hsmall
  have hlw := Good.log_w_pos hs
  have hu := Good.one_le_param hs
  have hparam : A/8 ≤ s.param := by
    apply (le_div_iff₀ hlw).2
    calc
      A/8 * log s.w ≤ A/8*(4*t) := mul_le_mul_of_nonneg_left hsmall (by positivity)
      _ = A*t/2 := by ring
      _ ≤ s.ell := hbase
  have hsuf : (A+K0)*D ≤ (1+s.param)^2 := calc
    _ ≤ (2*A)*D := mul_le_mul_of_nonneg_right (by linarith only [hK]) hD
    _ ≤ (A/8)^2 := by linarith only [mul_le_mul_of_nonneg_right hD' hA.le]
    _ ≤ _ := pow_le_pow_left₀ (by positivity) (by linarith only [hparam]) 2
  apply hpos.not_ge (law.lower_nonpos_on_slab hs ht hbase' ?_)
  calc
    _ ≤ (A+K0)*(D*b s.param/(1+s.param)^2) := mul_le_mul_of_nonneg_left
      (htail _ _ (by linarith only [hparam,hU])) (add_nonneg hA.le law.K_nonneg)
    _ = (A+K0)*D*b s.param/(1+s.param)^2 := by ring
    _ ≤ b s.param := (div_le_iff₀ (pow_pos (by linarith : 0 < 1+s.param) _)).2 <|
      (mul_le_mul_of_nonneg_right hsuf (b_pos_of_one_le hu).le).trans_eq (mul_comm ..)

/-! ## Moving-base comparison -/

/-- Either endpoint of the closed moving base `cut/2 ≤ ell ≤ cut` belongs to the
base case. Induct on the *natural* endpoint, not on the real log level. -/
theorem slab_induction (cut : ℝ) {P : State → Prop}
    (base : ∀ s : State, s.Good → cut/2 ≤ s.ell → s.ell ≤ cut → P s)
    (step : ∀ s : State, s.Good → cut < s.ell → (∀ p ∈ s.kids, P (s.child p)) → P s) :
    ∀ s : State, s.Good → cut/2 ≤ s.ell → P s := by
  have aux (n : ℕ) : ∀ s : State, s.w = n → s.Good → cut/2 ≤ s.ell → P s := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro s hn hs hlevel
      by_cases hb : s.ell ≤ cut
      · exact base s hs hlevel hb
      · apply step s hs (lt_of_not_ge hb)
        intro p hp
        exact ih p ((mem_kids.mp hp).1.trans_eq hn) (s.child p) rfl (good_child hp)
          ((div_le_div_of_nonneg_right (le_of_not_ge hb) (by norm_num : (0:ℝ) ≤ 2)).trans
            (ell_half_le_child hp))
  exact fun s => aux s.w s rfl

/-- `F` may be any target (weighted counts, in particular). No ordering of
`Wlo` and `Wup` themselves is assumed. -/
def BetweenBarriers (H J : Bool → ℝ → ℝ) (t a d : ℝ) (F : State → ℝ) (s : State) : Prop :=
  a * barrier H J t s ≤ F s ∧ F s ≤ d * barrier H J (-t) s

/-- Inputs **only** at the closed moving base, or at tiny endpoints above it.
The tiny lower and upper inputs are deliberately independent. -/
structure SlabData (H J : Bool → ℝ → ℝ) (A t a d : ℝ) (W0 : ℕ) (F : State → ℝ) : Prop where
  base : ∀ s : State, s.Good → A*t/2 ≤ s.ell → s.ell ≤ A*t → BetweenBarriers H J t a d F s
  tiny_lo : ∀ s : State, s.Good → A*t < s.ell → s.w < W0 → a * barrier H J t s ≤ F s
  tiny_up : ∀ s : State, s.Good → A*t < s.ell → s.w < W0 → F s ≤ d * barrier H J (-t) s

lemma State.transfer_mono_on_kids (s : State) {f g : State → ℝ}
    (h : ∀ p ∈ s.kids, f (s.child p) ≤ g (s.child p)) : s.transfer f ≤ s.transfer g :=
  sum_le_sum h

lemma State.mul_transfer (s : State) (k : ℝ) (f : State → ℝ) :
    k * s.transfer f = s.transfer (fun x => k * f x) := mul_sum ..

/-- Generic two-sided comparison: any *nonnegative* source `K` fitting the
scaled upper surplus is allowed. The source is constrained only on interior,
non-tiny states. There is no normalization by `H` or by a child value. -/
theorem QBounds.slab (q : QBounds H J C c E0 W0) {A t a d : ℝ} {F K : State → ℝ}
    (ht : 0 ≤ t) (htC : 2*C ≤ c*t) (hstart : E0 ≤ exp (A*t))
    (hc : 0 ≤ c) (ha : 0 ≤ a) (hd : 0 ≤ d) (data : SlabData H J A t a d W0 F)
    (hrec : ∀ s : State, s.Good → A*t < s.ell → W0 ≤ s.w → F s = s.transfer F + K s)
    (hK : ∀ s : State, s.Good → A*t < s.ell → W0 ≤ s.w →
      0 ≤ K s ∧ K s ≤ d * transportSlack c t s) :
    ∀ s : State, s.Good → A*t/2 ≤ s.ell → BetweenBarriers H J t a d F s := by
  apply slab_induction (A*t) data.base
  intro s hs hint ih
  by_cases hw : W0 ≤ s.w
  · have hE := hstart.trans ((le_log_iff_exp_le (Good.E_pos hs)).mp hint.le)
    obtain ⟨hlo, hup⟩ := q.transport ht htC hs hE hw
    obtain ⟨hK₀, hK₁⟩ := hK s hs hint hw
    have hpos := transportSlack_nonneg hs hc ht
    have trlo : a * s.transfer (barrier H J t) ≤ s.transfer F := by
      rw [State.mul_transfer]; exact s.transfer_mono_on_kids fun p hp => (ih p hp).1
    have trup : s.transfer F ≤ d * s.transfer (barrier H J (-t)) := by
      rw [State.mul_transfer]; exact s.transfer_mono_on_kids fun p hp => (ih p hp).2
    unfold BetweenBarriers
    rw [hrec s hs hint hw]
    constructor
    · calc
        _ ≤ a * s.transfer (barrier H J t) := mul_le_mul_of_nonneg_left (by linarith only [hlo,hpos]) ha
        _ ≤ s.transfer F := trlo
        _ ≤ _ := le_add_of_nonneg_right hK₀
    · calc
        _ ≤ d * s.transfer (barrier H J (-t)) + d * transportSlack c t s := add_le_add trup hK₁
        _ ≤ _ := by rw [← mul_add]; exact mul_le_mul_of_nonneg_left (by linarith only [hup]) hd
  · exact ⟨data.tiny_lo s hs hint (lt_of_not_ge hw), data.tiny_up s hs hint (lt_of_not_ge hw)⟩

/-- Source-free version, without any unit-absorption condition on `t` or `d`. -/
theorem QBounds.slab_zero (q : QBounds H J C c E0 W0) {A t a d : ℝ} {F : State → ℝ}
    (ht : 0 ≤ t) (htC : 2*C ≤ c*t) (hstart : E0 ≤ exp (A*t))
    (hc : 0 ≤ c) (ha : 0 ≤ a) (hd : 0 ≤ d) (data : SlabData H J A t a d W0 F)
    (hrec : ∀ s : State, s.Good → A*t < s.ell → W0 ≤ s.w → F s = s.transfer F) :
    ∀ s : State, s.Good → A*t/2 ≤ s.ell → BetweenBarriers H J t a d F s := by
  apply q.slab (K := fun _ => 0) ht htC hstart hc ha hd data
  · simpa only [add_zero] using hrec
  · intro s hs _ _; exact ⟨le_rfl, mul_nonneg hd (transportSlack_nonneg hs hc ht)⟩

/-- Conditions that let *every* interior state absorb a unit in the upper
comparison. They depend on the constants but not on the target or the slab data. -/
structure SlabOnset (C c E0 A t d : ℝ) : Prop where
  one_le_t : 1 ≤ t
  budget : 2*C ≤ c*t
  energy : E0 ≤ exp (A*t)
  unit_le : ∀ s : State, s.Good → A*t ≤ s.ell → 1 ≤ d * transportSlack c t s

theorem exists_slabOnset {A d : ℝ} (hc : 0 < c) (hA : 0 < A) (hd : 0 < d) :
    ∃ T ≥ (1 : ℝ), ∀ t ≥ T, SlabOnset C c E0 A t d := by
  obtain ⟨L,hL⟩ := exists_transportSlack_gt hc (1/d)
  obtain ⟨T,hT,h⟩ := exists_moving_onset hA (2*C/c) (max L E0)
  refine ⟨T,hT,fun t ht => ?_⟩
  obtain ⟨ht',hlev⟩ := h t ht
  refine ⟨hT.trans ht,(div_le_iff₀' hc).mp ht',?_,?_⟩
  · exact ((le_max_right ..).trans hlev).trans (by linarith only [add_one_le_exp (A*t)])
  · intro s hs hlevel
    exact (div_le_iff₀' hd).mp (hL s hs ((le_max_left ..).trans (hlev.trans hlevel)) t (hT.trans ht)).le

/-- A source between zero and one; it may depend on the state, e.g. the unit
term in a support recursion only on designated states. -/
theorem QBounds.slab_unit (q : QBounds H J C c E0 W0) {A t a d : ℝ} {F K : State → ℝ}
    (r : SlabOnset C c E0 A t d) (hc : 0 ≤ c) (ha : 0 ≤ a) (hd : 0 ≤ d)
    (data : SlabData H J A t a d W0 F)
    (hrec : ∀ s : State, s.Good → A*t < s.ell → W0 ≤ s.w → F s = s.transfer F + K s)
    (hK : ∀ s : State, s.Good → A*t < s.ell → W0 ≤ s.w → 0 ≤ K s ∧ K s ≤ 1) :
    ∀ s : State, s.Good → A*t/2 ≤ s.ell → BetweenBarriers H J t a d F s := by
  apply q.slab (zero_le_one.trans r.one_le_t) r.budget r.energy hc ha hd data hrec
  intro s hs hsl hw
  exact ⟨(hK s hs hsl hw).1, (hK s hs hsl hw).2.trans (r.unit_le s hs hsl.le)⟩

/-- For the literal `+1` support recurrence. -/
theorem QBounds.slab_add_one (q : QBounds H J C c E0 W0) {A t a d : ℝ} {F : State → ℝ}
    (r : SlabOnset C c E0 A t d) (hc : 0 ≤ c) (ha : 0 ≤ a) (hd : 0 ≤ d)
    (data : SlabData H J A t a d W0 F)
    (hrec : ∀ s : State, s.Good → A*t < s.ell → W0 ≤ s.w → F s = s.transfer F + 1) :
    ∀ s : State, s.Good → A*t/2 ≤ s.ell → BetweenBarriers H J t a d F s :=
  q.slab_unit (K := fun _ => 1) r hc ha hd data hrec (fun _ _ _ _ => ⟨zero_le_one,le_rfl⟩)

/-- End-to-end version with only a *trivial* tiny-endpoint input `0 ≤ F ≤ R`.
Choose `A,a,d,R` first. A single threshold then works for every `t` above it,
every target `F`, and every source bounded by one. -/
theorem QBounds.slab_bounded_tiny (q : QBounds H J C c E0 W0) (law : ProfileLaw H J K0)
    {D U A a d : ℝ} (hD : 0 ≤ D) (hU : 0 ≤ U)
    (htail : ∀ σ u, U ≤ u → H σ u ≤ D*b u/(1+u)) (R : ℝ) (hc : 0 < c)
    (hA : 0 < A) (hK0 : 2*K0 ≤ A) (ha : 0 ≤ a) (hd : 0 < d) :
    ∃ T ≥ (1 : ℝ), ∀ t ≥ T, ∀ F K : State → ℝ,
      (∀ s : State, s.Good → A*t/2 ≤ s.ell → s.ell ≤ A*t → BetweenBarriers H J t a d F s) →
      (∀ s : State, s.Good → A*t < s.ell → s.w < W0 → 0 ≤ F s) →
      (∀ s : State, s.Good → A*t < s.ell → s.w < W0 → F s ≤ R) →
      (∀ s : State, s.Good → A*t < s.ell → W0 ≤ s.w → F s = s.transfer F + K s) →
      (∀ s : State, s.Good → A*t < s.ell → W0 ≤ s.w → 0 ≤ K s ∧ K s ≤ 1) →
      ∀ s : State, s.Good → A*t/2 ≤ s.ell → BetweenBarriers H J t a d F s := by
  obtain ⟨T₁,hT₁,h₁⟩ := exists_slabOnset (C := C) (E0 := E0) hc hA hd
  obtain ⟨T₂,_,h₂⟩ := law.tiny_bounds_eventually hD hU htail W0 R hA hK0 ha hd
  refine ⟨max T₁ T₂,hT₁.trans (le_max_left ..),fun t ht F K hb hl hu hr hk => ?_⟩
  have hsmall := h₂ t ((le_max_right ..).trans ht)
  exact q.slab_unit (h₁ t ((le_max_left ..).trans ht)) hc.le ha hd.le
    ⟨hb,fun s hs h hw => (hsmall s hs h.le hw).1.trans (hl s hs h hw),
      fun s hs h hw => (hu s hs h hw).trans (hsmall s hs h.le hw).2⟩ hr hk

/-- Once the comparison is known, the compact-state constants for the target
are uniform over `t`, the state, the target, and its slab partition. -/
theorem ProfileLaw.compact_comparison (law : ProfileLaw H J K0) {S a d : ℝ} (hS : 1 ≤ S)
    (hcont : ∀ σ, ContinuousOn (H σ) (Icc 1 S))
    (hpos : ∀ σ u, u ∈ Icc 1 S → 0 < H σ u) (ha : 0 < a) (hd : 0 < d) :
    ∃ ε > 0, ∃ m > 0, ∃ M > 0, ∀ (t : ℝ) (F : State → ℝ) (s : State),
      0 ≤ t → s.Good → s.param ≤ S → t / s.ell ≤ ε → BetweenBarriers H J t a d F s →
      m * (s.E / s.ell^2) ≤ F s ∧ F s ≤ M * (s.E / s.ell^2) := by
  obtain ⟨ε,hε,m,hm,M,hM,h⟩ := law.compact_barrier hS hcont hpos
  refine ⟨ε,hε,a*m,mul_pos ha hm,d*M,mul_pos hd hM,?_⟩
  intro t F s ht hs hS' hr hb
  have hlo := (h s hs hS' t (by rwa [abs_of_nonneg ht])).1
  have hhi := (h s hs hS' (-t) (by rwa [abs_neg, abs_of_nonneg ht])).2
  rw [mul_assoc, mul_assoc]
  exact ⟨(mul_le_mul_of_nonneg_left hlo ha.le).trans hb.1, hb.2.trans (mul_le_mul_of_nonneg_left hhi hd.le)⟩

/-- Optional elementary small-endpoint input for a support count. If its
recursion at these endpoints has source in `[0,1]`, then the geometric series
over *all* smaller naturals majorizes the allowed prime children. In particular
`R = (2:ℝ)^W0` suffices in `QBounds.slab_bounded_tiny`. -/
theorem tiny_support_bounds {F : State → ℝ}
    (hrec : ∀ s : State, s.Good → s.w < W0 → s.transfer F ≤ F s ∧ F s ≤ s.transfer F + 1) :
    ∀ s : State, s.Good → s.w < W0 → 0 ≤ F s ∧ F s ≤ (2:ℝ)^s.w := by
  have aux := slab_induction 0 (P := fun s => s.w < W0 → 0 ≤ F s ∧ F s ≤ (2:ℝ)^s.w)
    (fun s hs _ h => ((Good.ell_pos hs).not_ge h).elim) (by
      intro s hs _ ih hw
      have kid (p : ℕ) (hp : p ∈ s.kids) := ih p hp ((mem_kids.mp hp).1.trans hw)
      obtain ⟨hlo,hup⟩ := hrec s hs hw
      refine ⟨(sum_nonneg fun p hp => (kid p hp).1).trans hlo, hup.trans ?_⟩
      calc
        s.transfer F + 1 ≤ (∑ p ∈ s.kids, (2:ℝ)^p) + 1 :=
          add_le_add_left (sum_le_sum fun p hp => (kid p hp).2) _
        _ ≤ (∑ p ∈ range s.w, (2:ℝ)^p) + 1 := by
          apply add_le_add_left
          apply sum_le_sum_of_subset_of_nonneg (fun p hp => mem_range.mpr (mem_kids.mp hp).1)
          intro p _ _; positivity
        _ = _ := by norm_num [geom_sum_eq (by norm_num : (2:ℝ) ≠ 1)])
  exact fun s hs => aux s hs (by simpa only [zero_div] using (Good.ell_pos hs).le)

end Pass31
