import Submission.RollBudgets7
import Submission.RollCore
import Submission.Control

/-! # One enforceable choice of all scalar bounds for the clipped graph tests

Probability and deterministic graph estimates can be connected without any
reference to the horizon in the scalar hypotheses. The row mass cap and
the exponent use exactly the same prefix of the rolling model. -/

namespace Erdos66.Roll.Stage7
open Budget7 Real Finset Filter

/-- More than the number of exceptional graphs tested at one site (`4d+2`
old epoch pairs, four near bad slices, and one tiny test). -/
noncomputable def countCap (d : ℕ) : ℝ := 100*((d:ℝ)+2)
/-- Include two orientations of each graph when allocating the threshold. -/
noncomputable def charge (d : ℕ) : ℝ := 2*countCap d

private theorem cpos (d : ℕ) : 0 < countCap d := by dsimp [countCap]; positivity
private theorem ch_ge_one (d : ℕ) : 1 ≤ charge d := by
  dsimp [charge,countCap]; linarith [Nat.cast_nonneg (α:=ℝ) d]

/-- At fixed width a target fraction independent of every radix and of the
round. An arbitrary-width-precision near-bad mean estimate can target this
function directly. -/
noncomputable def need (d : ℕ) : ℝ := rareFrac charge d

theorem need_pos {d : ℕ} (hd : 0 < d) : 0 < need d :=
  mul_pos (div_pos (precision_pos hd) (zero_lt_one.trans_le (ch_ge_one d))) (exp_pos _)

noncomputable abbrev Ready (d : ℕ) (ell : ℝ) :=
  StageReady 16 (16*1024) charge (fun d _ _ => need d) d 0 ell

/-- Nested slowdown test independent of the profile/cardinality estimates. -/
noncomputable def scalarTest : Test := fun d _ ell => Ready d ell ∧ 1 ≤ need d*ell

theorem scalarTest_admissible : scalarTest.admissible := by
  have hz := eventually_stageReady 16 (16*1024) charge (fun _ _ _ => (0:ℝ))
    (.of_forall ch_ge_one) (.of_forall (fun _ δ hδ => .of_forall (fun _ => .of_forall (fun _ => hδ.le))))
  filter_upwards [hz,eventually_gt_atTop 0] with d hd hd0
  filter_upwards [hd] with j hj
  filter_upwards [hj,eventually_ge_atTop (1/(need d))] with ell he hl
  refine ⟨{width_pos:=he.width_pos,sites_pos:=he.sites_pos,scale_pos:=he.scale_pos,
            near_margin:=he.near_margin,cheap_pieces:=he.cheap_pieces,
            uncompressible:=le_rfl,rare_star:=he.rare_star,tiny_test:=he.tiny_test},?_⟩
  exact (div_le_iff₀ (need_pos hd0)).mp hl |>.trans_eq (mul_comm _ _)

/-- All scalar inputs needed for the event of a single whole oriented graph. -/
structure Coeff (M : Model) (d v : ℕ) : Prop where
  ok : Ready d (scale M v)
  weakMean : 1 ≤ need d * scale M v
  low : 1 ≤ marginLog M v
  high : marginLog M v ≤ (d:ℝ)^(-(1/128:ℝ))*scale M v

/-- Pull the single enforceable clock condition to the actual target-epoch
index. The two remaining hypotheses are standard prefix-size estimates (not
probability or parameter constraints). -/
theorem coeff_of_meets (M : Model) {D J : ℕ → ℕ} (hm : M.meets D J scalarTest)
    (hlow : ∀ᶠ v in atTop, 1 ≤ marginLog M v)
    (hhigh : ∀ᶠ v in atTop, marginLog M v ≤ (D v:ℝ)^(-(1/128:ℝ))*scale M v) :
    ∀ᶠ v in atTop, Coeff M (D v) v := by
  have hs := Model.meets_self hm (scale M) (.of_forall fun v => by
    apply log_le_log (by exact_mod_cast M.U_pos _)
    exact_mod_cast (M.U_mono (show v-6*D v-10 ≤ v by omega)).trans (M.U_le_N v))
  filter_upwards [hs,hlow,hhigh] with v hv hlow hhigh
  exact ⟨hv.1,hv.2,hlow,hhigh⟩

namespace Coeff
variable {M : Model} {d v : ℕ} (H : Coeff M d v)
include H

/-- `moderate24` after summing two orientations has threshold exactly
`precision d * scale M v`, even though a mean as large as `4*scale M v`
is admitted. -/
theorem good_rate : 17*marginLog M v ≤ (precision d/8)^2*(4*scale M v)/(20*1024) := by
  have h1 := H.ok.near_sig (T:=scale M v) (by norm_num) (by norm_num) H.high le_rfl
  norm_num at *; linarith

theorem good_cut : 17*marginLog M v + 8*marginLog M v + 1 ≤ (marginLog M v/16)*1024/1 := by
  linarith [H.low]

theorem near_col : exp (-(marginLog M v / 16)) ≤ 1024 :=
  (exp_le_one_iff.mpr (by linarith [H.low])).trans (by norm_num)

theorem raw_cut : 4*scale M v + 2*scale M v + 1 ≤
    (scale M v/(128*(d:ℝ)))*rawClip d/edgeCap d := H.ok.raw_rowcut

theorem raw_row : exp (-(scale M v/(128*(d:ℝ)))) ≤
    edgeCap d*exp (-(scale M v/(128*(d:ℝ)))) :=
  le_mul_of_one_le_left (exp_pos _).le (one_le_pow₀ (by norm_num : (1:ℝ)≤2))

/-- The complete chain of numerical high-tail hypotheses for `rare24`.
The union over the two orientations has threshold exactly
`precision d*scale M v/countCap d`. -/
theorem raw_inputs {C μ : ℝ} (hμ : μ ≤ need d*scale M v)
    (hC : C ≤ exp (-(scale M v/(128*(d:ℝ))))) :
    let x := fraction charge d * scale M v
    let proxy := x * exp (-(depth charge d))
    0 < proxy ∧ μ ≤ proxy ∧ proxy ≤ x ∧ C*x ≤ rawClip d*proxy ∧
      4*scale M v ≤ (x/rawClip d)*(log (x/proxy)-2) := H.ok.rare_inputs hμ hC

theorem good_threshold : 2*((precision d/8)*(4*scale M v)) = precision d*scale M v := by ring

theorem raw_threshold : 2*(fraction charge d*scale M v) = precision d*scale M v/countCap d := by
  dsimp [fraction,charge]; ring

end Coeff

/-- A scalar upper bound for every stage failure probability after the
four *separate* compressed good-event unions and the raw-site union. -/
noncomputable def budget (M : Model) (D : ℕ → ℕ) (v : ℕ) : ℝ :=
  4*exp (16*marginLog M v)*(8*exp (-(17*marginLog M v))) +
  ((M.N (v+1)-M.N v : ℕ):ℝ)*countCap (D v)*(4*exp (-(4*scale M v)))

theorem summable_budget (M : Model) (D : ℕ → ℕ)
    (hcoef : ∀ᶠ v in atTop, Coeff M (D v) v)
    (hmesh : ∀ᶠ v in atTop, scale M (v+1) ≤ 2*scale M v)
    (hindex : ∀ᶠ v : ℕ in atTop, (v:ℝ)/2 ≤ marginLog M v) : Summable (budget M D) := by
  apply ((summable_exp_nat_mul_iff.mpr (by norm_num : (-1/2:ℝ) < 0)).mul_left 36).of_norm_bounded_eventually_nat
  filter_upwards [hcoef,hmesh,hindex] with v h hm hidx
  have hn : ((M.N (v+1)-M.N v : ℕ):ℝ) ≤ exp (2*scale M v) := by
    have h := exp_le_exp.mpr hm
    rw [scale, exp_log (by exact_mod_cast M.N_pos _)] at h
    exact (show ((M.N (v+1)-M.N v : ℕ):ℝ) ≤ (M.N (v+1):ℝ) by exact_mod_cast Nat.sub_le _ _).trans h
  have hx := h.ok.cheap_pieces
  have hfar := pay_count (show ((M.N (v+1)-M.N v : ℕ):ℝ)*countCap (D v) ≤ exp (3*scale M v) by
    calc
      _ ≤ exp (2*scale M v)*exp (scale M v) := by
        refine mul_le_mul hn ?_ (cpos _).le (exp_pos _).le
        exact (le_trans (by dsimp [charge]; linarith [cpos (D v)]) hx)
      _ = _ := by rw [← exp_add]; ring_nf) (h:=marginLog M v) (A:=4*scale M v)
      (by linarith [prefix_le_scale M v])
  have hn' : exp (16*marginLog M v)*exp (-(17*marginLog M v)) = exp (-(marginLog M v)) := by
    rw [←exp_add]; ring_nf
  change ‖budget M D v‖ ≤ 36*exp ((v:ℝ)*(-1/2))
  rw [Real.norm_of_nonneg (by dsimp [budget,countCap]; positivity)]
  calc
    budget M D v ≤ 36*exp (-(marginLog M v)) := by dsimp [budget]; linarith
    _ ≤ 36*exp ((v:ℝ)*(-1/2)) := by gcongr; linarith

end Erdos66.Roll.Stage7
