import Submission.Proof.W31.AnalyticBridge
import Submission.Proof.Profile4.MainResidual
import Submission.Proof.Profile4.LogBarrier

/-! # The ordinary signed main: one-step comparison on the actual children

`ordinaryModel` is `V(log w) * G σ (ell/log w)`, *not* the positive derivative
profile in `Pass31.barrier`. The target satisfies the signed recursion
`M(s) = 1 - Σ M(child p)/p`. Here we bound the residual of the explicit model
and show how the logarithmic comparison weight pays for it at a single step.
The primary residual is on the natural profile domain; the clamped residual
covers the remaining lower-phase roots with `1 ≤ param < 2`.
No terminal estimate, induction hypothesis on an entire family, or asymptotic
for the ordinary signed main is assumed in the construction of the constants. -/

namespace Pass31
open Real Finset

/-- Transfer for the main term per unit of level. -/
noncomputable def State.recipTransfer (s : State) (f : State → ℝ) : ℝ :=
  ∑ p ∈ s.kids, f (s.child p) / p

noncomputable def ordinaryModel (s : State) : ℝ :=
  Profile4.V (log s.w) * Profile4.G s.σ s.param

noncomputable def ordinaryWeight (A B : ℝ) (s : State) : ℝ :=
  Profile4.logWeight A B s.σ s.ell s.param

theorem Good.recipTransfer_model {s : State} (hs : s.Good) :
    s.recipTransfer ordinaryModel = ∑ p ∈ Profile4.primeCut s.quadClosed (s.ell*s.radius),
      Profile4.V (log p) / p * Profile4.G (!s.σ) ((Profile4.vprime s.ell p)⁻¹-1) := by
  rw [State.recipTransfer, ← Good.kids_eq_primeCut hs]
  apply sum_congr rfl
  intro p hp
  rw [ordinaryModel, child_w, child_σ, param_child_eq_vprime hp]; ring

theorem Good.recipTransfer_weight {s : State} (hs : s.Good) (A B : ℝ) :
    s.recipTransfer (ordinaryWeight A B) = ∑ p ∈ Profile4.primeCut s.quadClosed (s.ell*s.radius),
      (1/(p:ℝ)) * Profile4.logWeight A B (!s.σ) (s.ell*(1-Profile4.vprime s.ell p))
        ((Profile4.vprime s.ell p)⁻¹-1) := by
  rw [State.recipTransfer, ← Good.kids_eq_primeCut hs]
  apply sum_congr rfl
  intro p hp
  rw [ordinaryWeight, child_σ, Good.ell_child_eq_mul hs hp, param_child_eq_vprime hp]; ring

/-- The same residual constant works for both phases and both endpoint regimes, and
requires no integer-endpoint onset at all (besides goodness). -/
theorem ordinary_residual_of_domain : ∃ C ≥ (0 : ℝ), ∃ L0 > (0 : ℝ), ∀ s : State,
    s.Good → L0 ≤ s.ell → Profile4.lo s.σ ≤ s.param →
    |1-s.recipTransfer ordinaryModel-ordinaryModel s| ≤ C*b s.param/s.ell^2 := by
  obtain ⟨C,hC,L0,hL0,h⟩ := Profile4.main_residual
  refine ⟨C,hC,L0,hL0,fun s hs hL hlo ↦ ?_⟩
  have hu : log 2 ≤ s.ell/s.param := by
    rw [Good.ell_div_param hs]; exact log_le_log (by norm_num) (by exact_mod_cast hs.1)
  have hr := h s.ell hL s.σ s.quadClosed s.param hlo hu
    (fun hf ↦ ((quadClosed_iff_param_lt s).mp hf).le)
  rw [Good.recipTransfer_model hs, ordinaryModel, ← Good.ell_div_param hs, ← bar_eq_b]
  exact hr

/-- The clamped estimate covers even a lower-phase root below its natural domain.
No domain or endpoint hypothesis is left in the residual except `Good`. -/
theorem ordinary_residual : ∃ C ≥ (0 : ℝ), ∃ L0 > (0 : ℝ), ∀ s : State,
    s.Good → L0 ≤ s.ell → |1-s.recipTransfer ordinaryModel-ordinaryModel s| ≤ C*b s.param/s.ell^2 := by
  obtain ⟨C,hC,L,hL,hn⟩ := ordinary_residual_of_domain
  obtain ⟨D,hD,hcl⟩ := Profile4.main_residual_clamped
  refine ⟨max C (16*D),hC.trans (le_max_left ..),max L (3*log 2),hL.trans_le (le_max_left ..),?_⟩
  intro s hs hlev
  have hu := Good.one_le_param hs
  have hpos : 0 < 1+s.param := by linarith
  have hb : 0 ≤ b s.param := by unfold b; positivity
  by_cases hlo : Profile4.lo s.σ ≤ s.param
  · exact (hn s hs ((le_max_left ..).trans hlev) hlo).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left ..) hb) (sq_nonneg _))
  · have hcut : s.param ≤ Profile4.cut s.σ := (le_of_not_ge hlo).trans (by cases s.σ <;> norm_num)
    have h := hcl s.σ s.quadClosed ((le_max_right ..).trans hlev) hu hcut
    rw [Good.recipTransfer_model hs, ordinaryModel, ← Good.ell_div_param hs,
      State.radius, max_eq_right hcut]
    apply h.trans (div_le_div_of_nonneg_right _ (sq_nonneg _))
    have hb16 : 1 ≤ 16*b s.param := by
      rw [b, one_div, ← div_eq_mul_inv, le_div_iff₀ (sq_pos_of_pos hpos), one_mul]
      have hi := hcut.trans (cut_le_three _)
      calc _ ≤ (4:ℝ)^2 := pow_le_pow_left₀ hpos.le (by linarith) 2
           _ = _ := by norm_num
    calc D ≤ D*(16*b s.param) := le_mul_of_one_le_right hD hb16
         _ = (16*D)*b s.param := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right ..) hb

/-- State-space specialization of the full log-weight inequality. -/
theorem ordinary_weight_pay (C : ℝ) (hC : 0 ≤ C) :
    ∃ A > (0 : ℝ), ∃ B > (0 : ℝ), ∃ L0 > (0 : ℝ), ∃ U0 > (0 : ℝ),
    ∀ s : State, s.Good → L0 ≤ s.ell → U0 ≤ s.ell*s.radius →
      C*b s.param/s.ell^2 + s.recipTransfer (ordinaryWeight A B) ≤ ordinaryWeight A B s := by
  obtain ⟨A,hA,B,hB,L0,hL0,U0,hU0,h⟩ := Profile4.log_barrier C hC
  refine ⟨A,hA,B,hB,L0,hL0,U0,hU0,fun s hs hL hU ↦ ?_⟩
  rw [Good.recipTransfer_weight hs, ordinaryWeight, ← bar_eq_b]
  exact h s.ell hL s.σ s.quadClosed s.param (Good.one_le_param hs) hU

/-- Both estimates with one choice of constants and ordinary onsets. -/
structure OrdinaryStepBounds (C A B E0 : ℝ) (W0 : ℕ) : Prop where
  residual : ∀ s : State, s.Good → E0 ≤ s.E →
    |1-s.recipTransfer ordinaryModel-ordinaryModel s| ≤ C*b s.param/s.ell^2
  pay : ∀ s : State, s.Good → E0 ≤ s.E → W0 ≤ s.w →
    C*b s.param/s.ell^2 + s.recipTransfer (ordinaryWeight A B) ≤ ordinaryWeight A B s

/-- No premise: the joint residual and comparison inequalities apply above fixed onsets. -/
theorem ordinaryStepPackage : ∃ C ≥ (0 : ℝ), ∃ A > (0 : ℝ), ∃ B > (0 : ℝ),
    ∃ E0 > (0 : ℝ), ∃ W0 : ℕ, 2 ≤ W0 ∧ OrdinaryStepBounds C A B E0 W0 := by
  obtain ⟨C,hC,Lr,_,hr⟩ := ordinary_residual
  obtain ⟨A,hA,B,hB,Lw,_,U,hU,hp⟩ := ordinary_weight_pay C hC
  obtain ⟨Ew,hEw,W0,hW0,run⟩ := exists_quad_onsets Lw U hU.le
  refine ⟨C,hC,A,hA,B,hB,max Ew (exp Lr),hEw.trans_le (le_max_left ..),W0,hW0,?_,?_⟩
  · intro s hs hE
    have he := (Nat.cast_pos.mpr (zero_lt_two.trans_le hs.1)).trans_le hs.2
    exact hr s hs ((le_log_iff_exp_le he).mpr ((le_max_right ..).trans hE))
  · intro s hs hE hw
    obtain ⟨hL,hr⟩ := run s hs ((le_max_left ..).trans hE) hw
    exact hp s hs hL hr

/-- A childwise estimate pays for the absolute transfer error, irrespective of the
sign of either of the two functions being compared. -/
theorem State.abs_recipTransfer_sub_le (s : State) (f g W : State → ℝ) (d : ℝ)
    (hk : ∀ p ∈ s.kids, |f (s.child p)-g (s.child p)| ≤ d*W (s.child p)) :
    |s.recipTransfer f - s.recipTransfer g| ≤ d*s.recipTransfer W := by
  simp only [State.recipTransfer, ← sum_sub_distrib, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun p hp ↦ ?_))
  rw [← sub_div, abs_div, abs_of_nonneg (Nat.cast_nonneg p : (0:ℝ) ≤ p), ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (hk p hp) (Nat.cast_nonneg p)

/-- The signed recurrence preserves the error envelope, also when the multiplier `d ≥ 1`
is chosen *after* the onsets (e.g. to handle the terminal states). -/
theorem OrdinaryStepBounds.compare {C A B E0 : ℝ} {W0 : ℕ} (h : OrdinaryStepBounds C A B E0 W0)
    {s : State} (hs : s.Good) (hE : E0 ≤ s.E) (hw : W0 ≤ s.w)
    {d : ℝ} (hd : 1 ≤ d) (M : State → ℝ) (hm : M s = 1-s.recipTransfer M)
    (hk : ∀ p ∈ s.kids, |M (s.child p)-ordinaryModel (s.child p)| ≤ d*ordinaryWeight A B (s.child p)) :
    |M s-ordinaryModel s| ≤ d*ordinaryWeight A B s := by
  let R := 1-s.recipTransfer ordinaryModel-ordinaryModel s
  have hpay : |R| + s.recipTransfer (ordinaryWeight A B) ≤ ordinaryWeight A B s :=
    (add_le_add_left (h.residual s hs hE) _).trans (h.pay s hs hE hw)
  calc
    |M s-ordinaryModel s| = |R - (s.recipTransfer M - s.recipTransfer ordinaryModel)| := by
      rw [hm]; dsimp only [R]; congr 1; ring
    _ ≤ |R| + |s.recipTransfer M - s.recipTransfer ordinaryModel| := abs_sub _ _
    _ ≤ d*|R| + d*s.recipTransfer (ordinaryWeight A B) := add_le_add
      (le_mul_of_one_le_left (abs_nonneg _) hd) (s.abs_recipTransfer_sub_le _ _ _ _ hk)
    _ = d*(|R| + s.recipTransfer (ordinaryWeight A B)) := (mul_add ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hpay (zero_le_one.trans hd)

/-- Conjugation of the reciprocal transfer by the absolute energy, before taking
absolute values or imposing a comparison hypothesis. -/
theorem State.transfer_level_mul (s : State) (f : State → ℝ) :
    s.transfer (fun v ↦ v.E * f v) = s.E * s.recipTransfer f := by
  rw [State.transfer, State.recipTransfer, mul_sum]
  exact sum_congr rfl (fun p _ ↦ by rw [child_E]; ring)

theorem Good.recipTransfer_normalize {s : State} (hs : s.Good) (N : State → ℝ) :
    s.recipTransfer (fun v ↦ N v/v.E) = s.transfer N/s.E := by
  have he := (Nat.cast_pos.mpr (zero_lt_two.trans_le hs.1)).trans_le hs.2
  rw [State.recipTransfer, State.transfer, sum_div]
  apply sum_congr rfl
  intro p hp
  have hp0 : (p:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (mem_kids.mp hp).2.1.ne_zero
  rw [child_E]; field_simp [hp0,he.ne']

theorem Good.normalize_signed_rec {s : State} (hs : s.Good) {N : State → ℝ}
    (h : N s = s.E - s.transfer N) : N s/s.E = 1 - s.recipTransfer (fun v ↦ N v/v.E) := by
  have he := (Nat.cast_pos.mpr (zero_lt_two.trans_le hs.1)).trans_le hs.2
  rw [h, sub_div, div_self he.ne', Good.recipTransfer_normalize hs]

private lemma abs_normalize_sub {x y e : ℝ} (he : 0 < e) : |x/e-y| = |x-e*y|/e := by
  rw [← abs_of_pos he, ← abs_div, abs_of_pos he]; congr 1; field_simp

/-- The exact same constants also work in absolute counts. This pays for the signed
recursion `N s = s.E - s.transfer N` without dividing any child's estimate by its
possibly small profile value. -/
theorem OrdinaryStepBounds.compare_absolute {C A B E0 : ℝ} {W0 : ℕ}
    (h : OrdinaryStepBounds C A B E0 W0) {s : State} (hs : s.Good) (hE : E0 ≤ s.E)
    (hw : W0 ≤ s.w) {d : ℝ} (hd : 1 ≤ d) (N : State → ℝ) (hn : N s = s.E - s.transfer N)
    (hk : ∀ p ∈ s.kids, |N (s.child p)-(s.child p).E*ordinaryModel (s.child p)| ≤
      d*((s.child p).E * ordinaryWeight A B (s.child p))) :
    |N s-s.E*ordinaryModel s| ≤ d*(s.E*ordinaryWeight A B s) := by
  have he := (Nat.cast_pos.mpr (zero_lt_two.trans_le hs.1)).trans_le hs.2
  have hb := h.compare hs hE hw hd (fun v ↦ N v/v.E) (Good.normalize_signed_rec hs hn) (by
    intro p hp
    have hc := good_child hp
    have hec := (Nat.cast_pos.mpr (zero_lt_two.trans_le hc.1)).trans_le hc.2
    rw [abs_normalize_sub hec, div_le_iff₀ hec]; simpa only [mul_assoc, mul_comm, mul_left_comm] using hk p hp)
  rw [abs_normalize_sub he, div_le_iff₀ he] at hb
  simpa only [mul_assoc, mul_comm, mul_left_comm] using hb

end Pass31
