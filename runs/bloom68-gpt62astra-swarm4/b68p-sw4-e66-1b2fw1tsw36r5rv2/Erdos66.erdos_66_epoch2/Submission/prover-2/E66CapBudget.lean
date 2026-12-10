import Submission.E66CapPrice
import Submission.E66NearTime

/-!
# Absorbing cap losses at cubic logarithmic depth

This module has no geometric or probabilistic hypotheses. A polynomial in the dyadic index
`k` costs only `O(log k)` in the exponent; the requested exponent `K D(k)` costs at most
quadratic logarithm. Either fits beneath the *same* cubic depth. Optional slow scheduling
of arbitrary finite level costs takes place before choosing a compatible physical calendar.
-/
noncomputable section
open E66Near Real Filter Asymptotics
open scoped Topology
namespace E66NearCaps

/-- An upper `exp(o(depth))` envelope. No logarithm of a zero budget is required. -/
def SubexpBudget (F : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, F k ≤ exp (ε * (depth k:ℝ))

def quadScale (k : ℕ) : ℝ := ((k.log2:ℝ)+1)^2

private theorem one_le_quad (k : ℕ) : 1 ≤ quadScale k :=
  one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) k.log2])

private theorem eventually_quad_le (c : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, c * quadScale k ≤ ε * (depth k:ℝ) := by
  have hr : Tendsto (fun k : ℕ ↦ (k.log2:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp tendsto_log2
  filter_upwards [hr.eventually_ge_atTop (c/ε)] with k hk
  have h := (div_le_iff₀ hε).mp hk
  calc _ ≤ (((k.log2:ℝ)+1)*ε) * quadScale k :=
          mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
       _ = _ := by simp only [depth,quadScale,Nat.cast_add,Nat.cast_one,Nat.cast_pow]; ring

/-- Quadratic logarithmic costs (including an exponent bounded by `O(quadScale)`)
are genuinely little-o of the cubic depth. -/
theorem quadScale_isLittleO_depth : quadScale =o[atTop] (fun k ↦ (depth k:ℝ)) := by
  apply isLittleO_iff.mpr
  intro ε hε
  filter_upwards [eventually_quad_le 1 hε] with k hk
  have hq : 0 ≤ quadScale k := zero_le_one.trans (one_le_quad k)
  simpa only [Real.norm_eq_abs,abs_of_nonneg hq,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (depth k)),one_mul] using hk

private theorem log_size (k : ℕ) : log ((k:ℝ)+3) ≤ 3 * quadScale k := by
  have hu : k+1 < 2^((k.log2+1)+1) := by rw [pow_succ]; have := Nat.lt_log2_self (n := k); omega
  have hl := logShift_le_dyad hu
  simp only [E66Weight.logShift,Nat.cast_add,Nat.cast_one] at hl
  rw [show (k:ℝ)+1+2 = k+3 by ring] at hl
  unfold quadScale
  nlinarith only [hl,sq_nonneg (k.log2:ℝ),Nat.cast_nonneg (α := ℝ) k.log2]

theorem subexp_of_le_exp_littleO {F u : ℕ → ℝ} (hu : u =o[atTop] (fun k ↦ (depth k:ℝ)))
    (hf : ∀ᶠ k in atTop, F k ≤ exp (u k)) : SubexpBudget F := by
  intro ε hε
  filter_upwards [hu.bound hε,hf] with k hk h
  simp only [Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (depth k))] at hk
  exact h.trans (exp_le_exp.mpr ((le_abs_self _).trans hk))

theorem subexp_of_log_littleO {F : ℕ → ℝ}
    (hf : (fun k ↦ log (max 1 (F k))) =o[atTop] (fun k ↦ (depth k:ℝ))) : SubexpBudget F :=
  subexp_of_le_exp_littleO hf (.of_forall fun k ↦ (le_max_right ..).trans_eq
    (exp_log (zero_lt_one.trans_le (le_max_left 1 (F k)))).symm)

/-- Polynomial budget, in the target exponent `k` itself (not merely in its logarithm).
Only an eventual *upper* bound is needed; no strict positivity or lower bound on `F`. -/
theorem subexp_of_polynomial {F : ℕ → ℝ} {c : ℝ} {p : ℕ}
    (hf : ∀ᶠ k in atTop, F k ≤ c*((k:ℝ)+1)^p) : SubexpBudget F := by
  let b := max 1 c
  have hb : 0 < b := zero_lt_one.trans_le (le_max_left ..)
  intro ε hε
  filter_upwards [hf,eventually_quad_le (|log b| +3*p) hε] with k hk hq
  have hp : log ((k:ℝ)+1) ≤ 3 * quadScale k := (log_le_log (by positivity) (by linarith : (k:ℝ)+1 ≤ k+3)).trans (log_size k)
  have hconst : log b ≤ |log b| * quadScale k := (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) (one_le_quad _))
  have hmul := mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg (α := ℝ) p)
  calc F k ≤ b*((k:ℝ)+1)^p := hk.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity))
       _ = exp (log b + p * log ((k:ℝ)+1)) := by rw [exp_add,exp_nat_mul,exp_log hb,exp_log (by positivity)]
       _ ≤ exp (ε * (depth k:ℝ)) := exp_le_exp.mpr (le_trans (by nlinarith only [hconst,hmul]) hq)

theorem subexp_of_polyBound {F : ℕ → ℕ} (hf : E66Time.PolyBound F) : SubexpBudget (fun k ↦ (F k:ℝ)) := by
  obtain ⟨c,p,h⟩ := hf
  exact subexp_of_polynomial (c := (c:ℝ)) (p := p) (.of_forall fun k ↦ by exact_mod_cast h k)

/-- Uniform over represented epochs. The same slow clock works for **any subsequent** f79
calendar with its geometry, even one constructed using the clock. `cost` may be a joint finite
upper bound for M·B·J at a precision level (including the indicated look-ahead). -/
theorem exists_cost_clock (cost : ℕ → ℕ) (spacing advance : ℕ) :
    ∃ j : E66Slow.Clock spacing, ∀ {C : E66Time.Calendar} {w : ℕ → ℕ}, C.Geometry w →
      ∀ᶠ k in atTop, ∀ x, nearStart k ≤ x → x < 2^(k+1) →
      ∀ i ≤ j (E66Time.round C.N (C.era x)+spacing)+advance, cost i ≤ k.log2 := by
  obtain ⟨j,hj⟩ := E66Slow.exists_clock cost spacing advance
  refine ⟨j,fun {C w} h ↦ ?_⟩
  filter_upwards [tendsto_log2.eventually hj, E66Time.nearStart_tendsto.eventually_ge_atTop (C.cut 0),
    eventually_ge_atTop 1] with k hcost hstart hk x hx hx' i hi
  have hinit : C.cut 0 ≤ x := hstart.trans hx
  have hb := (h.era_log_bounds hinit).1
  unfold E66Time.Calendar.κ at hb
  have hhi : x.log2 ≤ k := Nat.le_of_lt_succ ((Nat.log2_lt ((C.cut_pos _).trans_le hinit).ne').mpr hx')
  have hr : E66Time.round C.N (C.era x) ≤ k.log2 := (Nat.le_log2 (by omega)).mpr
    (by have := (h.half_band (C.era x)).1; omega)
  exact hcost i (hi.trans (Nat.add_le_add_right (j.mono (Nat.add_le_add_right hr spacing)) advance))

/-- Core numerical absorption. The denominator may be any fixed positive real, e.g. 2000
or `1000*A` in the two-sided tail. No convergence rate input for `D` beyond ordinary big-O. -/
theorem eventually_budget_le_exp_div {F D : ℕ → ℝ} (hf : SubexpBudget F)
    (hD : D =O[atTop] quadScale) (K : ℝ) {u : ℝ} (hu : 0 < u) :
    ∀ᶠ k in atTop, 6 * F k * ((k:ℝ)+3) / scale k ≤ exp (-K * D k) / u := by
  obtain ⟨c,_,h⟩ := hD.exists_pos
  let ε := log 2 / 2
  have hε : 0 < ε := by dsimp [ε]; positivity
  let b := |log 6| + |log u|
  filter_upwards [hf ε hε,h.bound,eventually_quad_le (b+3+|K| * c) hε] with k hk hd hq
  have hpos : 0 ≤ quadScale k := (zero_le_one.trans (one_le_quad k))
  simp only [Real.norm_eq_abs,abs_of_nonneg hpos] at hd
  have hKD : K*D k ≤ (|K| * c)*quadScale k := calc
    _ ≤ |K * D k| := le_abs_self _
    _ ≤ _ := by rw [abs_mul,mul_assoc]; exact mul_le_mul_of_nonneg_left hd (abs_nonneg _)
  have hb : log 6 + log u ≤ b*quadScale k := (add_le_add (le_abs_self _) (le_abs_self _)).trans
    (le_mul_of_one_le_right (add_nonneg (abs_nonneg _) (abs_nonneg _)) (one_le_quad _))
  calc _ ≤ 6 * exp (ε * (depth k:ℝ)) * ((k:ℝ)+3) / scale k := by
            apply div_le_div_of_nonneg_right _ (scale_pos _).le
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk (by norm_num)) (by positivity)
       _ = exp (log 6 + ε*(depth k:ℝ) + log ((k:ℝ)+3) - (depth k:ℝ)*log 2) := by
            rw [exp_sub,exp_add,exp_add,exp_nat_mul,exp_log (by norm_num : (0:ℝ)<2),
              exp_log (by norm_num : (0:ℝ)<6),exp_log (by positivity)]; rfl
       _ ≤ exp (-K * D k - log u) := by
            apply exp_le_exp.mpr
            dsimp only [ε] at hq ⊢
            linarith only [hb,hKD,hq,log_size k]
       _ = _ := by rw [exp_sub,exp_log hu]

end E66NearCaps
