import Submission.RouteDef

/-! # Extending a gain to the opposite parity by one generation -/

set_option autoImplicit false
noncomputable section
namespace E970.Tree
open Real Finset Filter

/-- Primes with `t/(m+1) < log p ≤ t/(m+0.96)` have all three properties
needed for lifting: they are below `z`, they pass the parity restriction
(even when `3 * log p ≤ t` is needed), and their children lie in sector `m`. -/
private lemma lift_prime {m t : ℝ} {b : Bool} {z p : ℕ}
    (hm : 2.04 ≤ m) (hv : Live b t z) (ht : t ≤ (m+0.5) * log z)
    (hp : p ∈ pr (exp (1/(m+1)*t)) (exp (1/(m+0.96)*t))) :
    p ∈ kids b t z ∧ t - log p ≤ m * log p := by
  obtain ⟨hp, hlo, hhi⟩ := mem_pr.mp hp
  have hp0 : (0:ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hz0 : (0:ℝ) < z := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide) hv.hz)
  have hlp : 0 < log p := Real.log_pos (by exact_mod_cast hp.one_lt)
  rw [← lt_log_iff_exp_lt hp0, one_div, inv_mul_eq_div,
    div_lt_iff₀ (show 0 < m+1 by linarith)] at hlo
  rw [← log_le_iff_le_exp hp0, one_div, inv_mul_eq_div,
    le_div_iff₀ (show 0 < m+0.96 by linarith)] at hhi
  have hpz : p < z := by
    apply Nat.cast_lt (α := ℝ) |>.mp
    apply (log_lt_log_iff hp0 hz0).mp
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ m+0.5 by linarith)
    linarith
  refine ⟨mem_kids.mpr ⟨hpz, hp, Or.inr ?_⟩, by linarith⟩
  linarith [mul_le_mul_of_nonneg_left hm hlp.le]

/-- Lift the gain to the other parity, doubling the minimum scale and
increasing the sector parameter by `1/2`. -/
theorem lift_band (hm : PrimeMass) : Lift := by
  intro m hm'
  obtain ⟨c, hc, hmass⟩ := hm (1/(m+1)) (1/(m+0.96))
    (one_div_pos.mpr (by linarith)) (one_div_lt_one_div_of_lt (by linarith) (by linarith))
  obtain ⟨L₀, hmass⟩ := eventually_atTop.mp hmass
  refine ⟨c, hc, ?_⟩
  filter_upwards [eventually_ge_atTop L₀, eventually_ge_atTop (0:ℝ)] with L hL₀ hL
  intro Y Z F b T H hY hF hH hband d z hnode hz h2 hT ht
  let t := log (Y/d)
  have hLt : L ≤ t := by change L ≤ log (Y/d); linarith
  let S := pr (exp (1/(m+1)*t)) (exp (1/(m+0.96)*t))
  have hS : ∀ p ∈ S, p ∈ kids (!b) t z ∧ t - log p ≤ m * log p :=
    fun _ hp ↦ lift_prime hm' hnode.live ht hp
  have hstep := hF.step (!b) d z hnode hz hLt
  rw [Bool.not_not] at hstep
  calc
    c*H * (Y/d) / t^2 = c * (H * (Y/d) / t^2) := by ring
    _ ≤ (∑ p ∈ S, 1/(p:ℝ)) * (H * (Y/d) / t^2) :=
      mul_le_mul_of_nonneg_right (hmass t (hL₀.trans hLt)) (by positivity)
    _ = ∑ p ∈ S, 1/(p:ℝ) * (H * (Y/d) / t^2) := by rw [sum_mul]
    _ ≤ ∑ p ∈ S, F b (d*p) p := by
      refine sum_le_sum fun p hp ↦ ?_
      obtain ⟨hk, hsector⟩ := hS p hp
      have hchild := hnode.child hY hk
      rw [Bool.not_not] at hchild
      have hlog : log (Y / ((d*p:ℕ):ℝ)) = t - log p :=
        log_child hY hnode.pos (mem_kids.mp hk).2.1.pos
      have hlow : L ≤ log (Y / ((d*p:ℕ):ℝ)) :=
        (show L ≤ t/2 by dsimp [t]; linarith).trans (hnode.half hY hk)
      have hle : log (Y / ((d*p:ℕ):ℝ)) ≤ t :=
        hlog.le.trans (sub_le_self _ (log_natCast_nonneg p))
      have hpZ : p ≤ Z := (mem_kids.mp hk).1.le.trans hz
      calc
        _ = H * (Y / ((d*p:ℕ):ℝ)) / t^2 := by rw [Nat.cast_mul, ← div_div]; ring
        _ ≤ H * (Y / ((d*p:ℕ):ℝ)) / (log (Y / ((d*p:ℕ):ℝ)))^2 :=
          div_le_div_of_nonneg_left (by positivity) (pow_pos hchild.live.pos _)
            (pow_le_pow_left₀ hchild.live.pos.le hle 2)
        _ ≤ _ := hband _ _ hchild hpZ hlow (hle.trans hT) (hlog.le.trans hsector)
    _ ≤ ∑ p ∈ kids (!b) t z, F b (d*p) p :=
      sum_le_sum_of_subset_of_nonneg (fun p hp ↦ (hS p hp).1) (fun _ _ _ ↦ hF.nonneg _ _ _)
    _ ≤ F (!b) d z := hstep

end E970.Tree
