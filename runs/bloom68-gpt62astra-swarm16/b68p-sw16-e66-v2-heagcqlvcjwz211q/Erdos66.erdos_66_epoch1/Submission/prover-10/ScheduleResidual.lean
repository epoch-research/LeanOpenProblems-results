import Submission.ScheduleLD

/-! # Tail row lists and stage-level losses in the key selection argument

The chain indices start at zero; physical stream stages are one larger.  Here
`farList cut J` uses only physical stages at least `cut + 1` on both ends.
-/

namespace Erdos66.Sliding.Chain
open Filter Finset Topology
noncomputable section
variable {Good : ℕ → ℕ → Prop} {F : ℕ → ℝ} (s : Chain Good F)

/-- All physical row pairs (smaller stage first) for the far contribution to
sum targets of epoch `J`. This list does not depend on the precise target. -/
def farList (cut J : ℕ) : Finset (ℕ × ℕ) :=
  (((range (J+1)) ×ˢ (Finset.Ico (J-1) (J+1))).filter
    (fun z ↦ cut ≤ z.1 ∧ z.1 < s.hi z.2)).image (fun z ↦ (z.1+1,z.2+1))

theorem card_farList_le (cut J : ℕ) : (s.farList cut J).card ≤ 2*(J+1) := by
  unfold farList
  apply card_image_le.trans ((card_filter_le _ _).trans ?_)
  simp only [card_product, card_range, Nat.card_Ico]
  rw [Nat.mul_comm]
  gcongr
  omega

theorem mem_farList_iff {cut J : ℕ} {z : ℕ×ℕ} : z ∈ s.farList cut J ↔
    ∃ i j, z = (i+1,j+1) ∧ cut ≤ i ∧ i < s.hi j ∧ j ≤ J ∧ J ≤ j+1 := by
  simp only [farList, mem_image, mem_filter, mem_product, mem_range, mem_Ico, Prod.exists]
  constructor
  · rintro ⟨i,j,⟨⟨_,h₁,h₂⟩,hc,hi⟩,rfl⟩
    exact ⟨i,j,rfl,hc,hi,by omega,by omega⟩
  · rintro ⟨i,j,rfl,hc,hi,h₁,h₂⟩
    have hle : s.hi j ≤ j := Nat.sub_le _ _
    exact ⟨i,j,⟨⟨by omega,by omega,by omega⟩,hc,hi⟩,rfl⟩

theorem succ_mem_farList {cut J i j : ℕ} : (i+1,j+1) ∈ s.farList cut J ↔
    cut ≤ i ∧ i < s.hi j ∧ j ≤ J ∧ J ≤ j+1 := by simp [s.mem_farList_iff]

theorem mem_farList_of_pair {cut a b n : ℕ} (hab : a ≤ b) (hn : a+b=n) (ha : s.Q 0 ≤ a)
    (hc : cut ≤ s.epoch a) (hfar : s.epoch a < s.hi (s.epoch b)) :
    (s.stage a,s.stage b) ∈ s.farList cut (s.epoch n) := by
  have hb := ha.trans hab
  simpa [stage,ha,hb] using (s.succ_mem_farList.mpr ⟨hc,hfar,s.adjacent_large hab hn hb⟩)

/-- Finite target rows used by the compactness argument (taking `N` very large
is harmless even at fixed epoch). -/
def targetSlice (J N : ℕ) : Finset ℕ := (range (N+1)).filter (fun n ↦ s.epoch n=J)

theorem target_bounds {J n : ℕ} (hJ : J ≠ 0) (hn : s.epoch n=J) :
    s.Q J ≤ n ∧ n < s.Q (J+1) := by
  have h := Nat.findGreatest_of_ne_zero (P:=fun i ↦ s.Q i ≤ n) hn hJ
  simpa [hn] using s.epoch_bounds ((s.Qmono.monotone (Nat.zero_le J)).trans h)

theorem card_targetSlice (J N : ℕ) : (s.targetSlice J N).card ≤ s.Q (J+1) := by
  refine (card_le_card (t:=range (s.Q (J+1))) ?_).trans_eq (card_range _)
  intro n hn
  have he := (mem_filter.mp hn).2
  change s.epoch n = J at he
  rw [mem_range]
  by_cases h : s.Q 0 ≤ n
  · simpa [he] using (s.epoch_bounds h).2
  · exact lt_of_lt_of_le (lt_of_not_ge h) (s.Qmono.monotone (Nat.zero_le _))

/-- The numerical upper bound from the residual event lemma, after the union
over both targets and far rows, is summable in epoch number. -/
theorem residual_decay (J : ℕ) {t f : ℕ} (ht : t ≤ s.Q (J+1)) (hf : f ≤ 2*(J+1)) :
    (t:ℝ) * (2+3*f) / (s.ldRoot J ^ s.ldPower J)^2 ≤ Real.exp (-(J:ℝ)) := by
  set Q := (s.Q (J+1):ℝ)
  set Y := s.ldRoot J ^ s.ldPower J
  have hQ : (2:ℝ) ≤ Q := Nat.cast_le.mpr (s.posQ _)
  have hY1 : 1 ≤ Y := one_le_pow₀ (s.ldRoot_ge_one _)
  have hY : 0 < Y := zero_lt_one.trans_le hY1
  have hj : (J:ℝ)+1 ≤ Q := by dsimp [Q]; exact_mod_cast (s.prefix_lt_index (J+1)).le
  have hf' : (f:ℝ) ≤ 2*((J:ℝ)+1) := by exact_mod_cast hf
  have hfs : 2 + (3:ℝ)*f ≤ 8*Q := by linarith only [hQ,hj,hf']
  have hQ3 : (8:ℝ) ≤ Q^3 := by rw [show (8:ℝ)=2^3 by norm_num]; exact pow_le_pow_left₀ (by norm_num) hQ 3
  have ht' : (t:ℝ) ≤ Q := Nat.cast_le.mpr ht
  calc _ ≤ (Q^31)/Y := by
          have hnum : (t:ℝ)*(2+3*f) ≤ Q^31 := calc
            _ ≤ Q*(8*Q) := mul_le_mul ht' hfs (by positivity) (by positivity)
            _ ≤ Q*(Q^3*Q) := by gcongr
            _ = Q^5 := by ring
            _ ≤ Q^31 := pow_le_pow_right₀ (by linarith only [hQ]) (by omega)
          refine div_le_div₀ (by positivity) hnum hY ?_
          simpa only [pow_one] using (pow_le_pow_right₀ hY1 (by decide : 1≤2))
       _ ≤ _ := s.stage_risk_decay J

/-- Per-rank charge for the small additive loss remaining after trimming.
Its square (not the square multiplied by any epoch index) suffices in the ledger. -/
def trimCharge (W loop : ℕ → ℕ) (k : ℕ) : ℝ :=
  loop k + (((4096*(k+1)^2 : ℕ) : ℝ)^2)*(W k : ℝ)

def trimTolerance (W loop : ℕ → ℕ) (J : ℕ) : ℝ :=
  32 * (((J:ℝ)+1) * trimCharge W loop (s.r J) / s.L J)

theorem trimTolerance_nonneg (W loop : ℕ → ℕ) (J : ℕ) : 0 ≤ s.trimTolerance W loop J := by
  unfold trimTolerance trimCharge; positivity [s.Lpos J]

theorem trimTolerance_tendsto (W loop : ℕ → ℕ) (hF : ∀ k, (trimCharge W loop k)^2 ≤ F k) :
    Tendsto (s.trimTolerance W loop) atTop (𝓝 0) := by
  have h := s.overhead_tendsto (A:=trimCharge W loop) (fun k ↦ by unfold trimCharge; positivity) hF
  unfold trimTolerance
  simpa only [mul_zero] using h.const_mul (32:ℝ)

/-- Uniformly bound the post-trimming loss on each target by a vanishing
fraction of `log n`. The finite-rank multiplicity bound `W` may be arbitrarily
large; likewise for the finite-rank bound on loops. -/
theorem trimTolerance_loss (W loop : ℕ → ℕ) {J n f w : ℕ} {ℓ : ℝ}
    (hn : s.Q J ≤ n) (hf : f ≤ 2*(J+1)) (hw : w ≤ W (s.r J)) (hℓ : ℓ ≤ loop (s.r J)) :
    ℓ + 8*(s.ldPower J:ℝ)*(s.ldPower J:ℝ)*w +
      2*(f:ℝ)*(((4*s.ldPower J*s.ldPower J+s.ldPower J)*w:ℕ):ℝ) ≤
    s.trimTolerance W loop J * Real.log n := by
  set q := (s.ldPower J:ℝ)
  have hq1 : 1 ≤ q := by change (1:ℝ) ≤ ((4096*(s.r J+1)^2 : ℕ) : ℝ); rw [Nat.one_le_cast]; change 0<4096*(s.r J+1)^2; positivity
  have hllog : s.L J ≤ Real.log n := Real.log_le_log
    (Nat.cast_pos.mpr (lt_trans Nat.zero_lt_one (s.posQ _))) (Nat.cast_le.mpr hn)
  set M := (W (s.r J):ℝ)
  set b := (loop (s.r J):ℝ)
  have hM : 0 ≤ M := by positivity
  have hL : 0 ≤ b := by positivity
  have hj : 1 ≤ (J:ℝ)+1 := by linarith only [Nat.cast_nonneg (α:=ℝ) J]
  have hf' : (f:ℝ) ≤ 2*((J:ℝ)+1) := by exact_mod_cast hf
  have hw' : (w:ℝ) ≤ M := Nat.cast_le.mpr hw
  have hq2 : q ≤ q*q := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hq1 (zero_le_one.trans hq1)
  have hq : 4*q*q+q ≤ 5*(q*q) := by linarith only [hq2]
  calc _ ≤ b + 8*q*q*M + 2*(2*((J:ℝ)+1))*(5*(q*q)*M) := by
             push_cast
             change ℓ+8*q*q*w+2*(f:ℝ)*((4*q*q+q)*w) ≤ _
             gcongr
       _ ≤ 32*(((J:ℝ)+1)*(b+q^2*M)) := by
             nlinarith only [mul_nonneg (sub_nonneg.mpr hj) hL,
               mul_nonneg (sub_nonneg.mpr hj) (mul_nonneg (sq_nonneg q) hM),hL,
               mul_nonneg (sq_nonneg q) hM]
       _ = s.trimTolerance W loop J * s.L J := by
             unfold trimTolerance trimCharge
             rw [mul_assoc, div_mul_cancel₀ _ (s.Lpos _).ne']
             rfl
       _ ≤ _ := mul_le_mul_of_nonneg_left hllog (s.trimTolerance_nonneg W loop J)

end
end Erdos66.Sliding.Chain
