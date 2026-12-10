import Submission.WalkBase

/-!
# Conservation of the walk flow

The plus, minus, and serial edges enter the next states according to `hit`.
There is also a direct failure edge of amount twice the serial carry. After
orienting the root output, integrality forces all four amounts to be nonnegative.
-/

namespace E1

private structure ArcFlow where
  plus : ℕ → ℤ
  minus : ℕ → ℤ
  carry : ℕ → ℤ

private def digitFlow (h : ℕ) (z v c : ℕ → ℤ) : ArcFlow where
  plus i := T h * c i + v i + z i
  minus i := T h * c i + v i
  carry := c

private def ArcFlow.out (F : ArcFlow) (i : ℕ) : ℤ :=
  F.plus i + F.minus i + 3 * F.carry i

private def ArcFlow.sent (F : ArcFlow) (W : Walk) (i r : ℕ) : ℤ :=
  F.plus i * hit W (W.pos i) r + F.minus i * hit W (W.neg i) r + F.carry i * hit W (i+1) r

private def ArcFlow.Conserved (F : ArcFlow) (W : Walk) : Prop :=
  ∀ r < W.k, F.out r = ∑ i ∈ Finset.range W.k, F.sent W i r

private def ArcFlow.NonnegAt (F : ArcFlow) (i : ℕ) : Prop :=
  0 ≤ F.plus i ∧ 0 ≤ F.minus i ∧ 0 ≤ F.carry i

private theorem sum_live_hit (W : Walk) (f : ℕ → ℤ) {r : ℕ} (hr : r < W.k) :
    (∑ i ∈ Finset.range W.k, f i * hit W i r) = f r := by
  rw [Finset.sum_eq_single_of_mem r (Finset.mem_range.mpr hr)]
  · simp [hit, hr.ne, show r ≠ W.k + 1 by omega]
  · intro i hi hir
    have hik := Finset.mem_range.mp hi
    simp [hit, hik.ne, show i ≠ W.k + 1 by omega, hir]

private theorem digit_conserved (W : Walk) (h : ℕ) (z v c : ℕ → ℤ)
    (hc : ∀ r < W.k, raw W z v r = ∑ i ∈ Finset.range W.k, c i * col W h i r) :
    (digitFlow h z v c).Conserved W := by
  let F := digitFlow h z v c
  intro r hr
  apply sub_eq_zero.mp
  calc
    F.out r - ∑ i ∈ Finset.range W.k, F.sent W i r =
        ∑ i ∈ Finset.range W.k, (F.out i * hit W i r - F.sent W i r) := by
      rw [Finset.sum_sub_distrib, sum_live_hit W F.out hr]
    _ = (∑ i ∈ Finset.range W.k, c i * col W h i r) - raw W z v r := by
      rw [raw, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [F, ArcFlow.out, ArcFlow.sent, digitFlow, col, B]
      ring
    _ = 0 := by rw [hc r hr, sub_self]

/-- Away from the root only earlier vertices can send any input. -/
private theorem ArcFlow.nonroot {F : ArcFlow} {W : Walk} (con : F.Conserved W)
    {r : ℕ} (hr : r < W.k) (hr0 : r ≠ 0) :
    F.out r = ∑ i ∈ Finset.range r, F.sent W i r := by
  rw [con r hr]
  symm
  refine Finset.sum_subset (Finset.range_mono hr.le) ?_
  intro i hi hnot
  have hik := Finset.mem_range.mp hi
  have hri : r ≤ i := by simpa using hnot
  have quiet (j : ℕ) (hj : r < j) : hit W j r = 0 := by
    by_cases hw : j = W.k <;> simp [hit, hw, hr0.symm, hj.ne']
  have hp := W.pos_later i hik
  have hq := W.neg_later i hik
  simp [ArcFlow.sent, quiet (W.pos i) (by omega), quiet (W.neg i) (by omega),
    quiet (i+1) (by omega)]

private theorem digit_nonneg_at (h : ℕ) (z v c : ℕ → ℤ) (i : ℕ)
    (hz : -1 ≤ z i ∧ z i ≤ 1) (hv : -T h < v i ∧ v i < T h)
    (ho : 0 ≤ (digitFlow h z v c).out i) : (digitFlow h z v c).NonnegAt i := by
  have ht : 0 ≤ T h := by unfold T; positivity
  dsimp only [ArcFlow.out, digitFlow] at ho
  have hc : 0 ≤ c i := by
    by_contra! hn
    have hm := mul_le_mul_of_nonneg_left (show c i ≤ -1 by omega) ht
    simp only [mul_neg_one] at hm
    omega
  dsimp only [ArcFlow.NonnegAt, digitFlow]
  by_cases he : c i = 0
  · simp only [he, mul_zero, zero_add] at ho ⊢
    omega
  · have hm := mul_le_mul_of_nonneg_left (show 1 ≤ c i by omega) ht
    simp only [mul_one] at hm
    omega

private theorem hit_nonneg (W : Walk) (j r : ℕ) : 0 ≤ hit W j r := by
  unfold hit
  split_ifs <;> decide

private theorem flow_nonneg {W : Walk} {F : ArcFlow} (con : F.Conserved W)
    (localRule : ∀ i < W.k, 0 ≤ F.out i → F.NonnegAt i) (hroot : 0 ≤ F.out 0) :
    ∀ i < W.k, F.NonnegAt i := by
  intro r
  induction r using Nat.strong_induction_on with
  | h r ih =>
    intro hr
    apply localRule r hr
    rcases eq_or_ne r 0 with rfl | hr0
    · exact hroot
    rw [ArcFlow.nonroot con hr hr0]
    apply Finset.sum_nonneg
    intro i hi
    have hir := Finset.mem_range.mp hi
    obtain ⟨hp, hq, hc⟩ := ih i hir (hir.trans hr)
    exact add_nonneg (add_nonneg (mul_nonneg hp (hit_nonneg ..)) (mul_nonneg hq (hit_nonneg ..)))
      (mul_nonneg hc (hit_nonneg ..))

/-- Pull a test function back to a head, respecting redirection and failure. -/
private def headValue (W : Walk) (f : ℕ → ℤ) (j : ℕ) : ℤ :=
  if j = W.k + 1 then 0 else f (if j = W.k then 0 else j)

private theorem sum_hit_weight (W : Walk) (f : ℕ → ℤ) {j : ℕ} (hj : j ≤ W.k + 1) :
    (∑ r ∈ Finset.range W.k, hit W j r * f r) = headValue W f j := by
  by_cases hf : j = W.k + 1
  · simp [hit, headValue, hf]
  by_cases hw : j = W.k
  · simp [hit, headValue, hw, ite_mul, Finset.sum_ite_eq, W.hk]
  · have hlt : j < W.k := by omega
    simp [hit, headValue, hf, hw, ite_mul, Finset.sum_ite_eq, hlt]

private theorem ArcFlow.weighted {F : ArcFlow} {W : Walk} (con : F.Conserved W) (f : ℕ → ℤ) :
    (∑ r ∈ Finset.range W.k, F.out r * f r) = ∑ i ∈ Finset.range W.k,
      (F.plus i * headValue W f (W.pos i) + F.minus i * headValue W f (W.neg i) +
        F.carry i * headValue W f (i+1)) := by
  calc
    _ = ∑ r ∈ Finset.range W.k, ∑ i ∈ Finset.range W.k, F.sent W i r * f r := by
      refine Finset.sum_congr rfl fun r hr => ?_
      rw [con r (Finset.mem_range.mp hr), Finset.sum_mul]
    _ = ∑ i ∈ Finset.range W.k, ∑ r ∈ Finset.range W.k, F.sent W i r * f r :=
      Finset.sum_comm
    _ = _ := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hik := Finset.mem_range.mp hi
      simp only [ArcFlow.sent, add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum,
        sum_hit_weight W f (W.pos_bound i hik), sum_hit_weight W f (W.neg_bound i hik),
        sum_hit_weight W f (show i+1 ≤ W.k+1 by omega)]

private def lost (W : Walk) (j : ℕ) (a : ℤ) : ℤ := if j = W.k + 1 then a else 0

private def ArcFlow.NoFailureAt (F : ArcFlow) (W : Walk) (i : ℕ) : Prop :=
  F.carry i = 0 ∧ (W.pos i = W.k + 1 → F.plus i = 0) ∧ (W.neg i = W.k + 1 → F.minus i = 0)

/-- The total of the direct and edge failure amounts is zero. Nonnegativity
then kills every carry, and each edge whose actual head is the failure state. -/
private theorem no_failure {W : Walk} {F : ArcFlow} (con : F.Conserved W)
    (hn : ∀ i < W.k, F.NonnegAt i) : ∀ i < W.k, F.NoFailureAt W i := by
  have kept (j : ℕ) (a : ℤ) : a * headValue W (fun _ => 1) j = a - lost W j a := by
    by_cases hf : j = W.k + 1 <;> simp [headValue, lost, hf]
  have mass := ArcFlow.weighted con (fun _ => 1)
  simp only [mul_one, kept] at mass
  let loss (i : ℕ) := lost W (W.pos i) (F.plus i) + lost W (W.neg i) (F.minus i) +
    lost W (i+1) (F.carry i) + 2 * F.carry i
  have hsum : (∑ i ∈ Finset.range W.k, loss i) = 0 := calc
    _ = ∑ i ∈ Finset.range W.k, (F.out i -
        ((F.plus i - lost W (W.pos i) (F.plus i)) + (F.minus i - lost W (W.neg i) (F.minus i)) +
          (F.carry i - lost W (i+1) (F.carry i)))) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [loss, ArcFlow.out]
      ring
    _ = 0 := by rw [Finset.sum_sub_distrib, mass, sub_self]
  have hl (j : ℕ) {a : ℤ} (ha : 0 ≤ a) : 0 ≤ lost W j a := by
    unfold lost; split <;> omega
  have hnonneg (i : ℕ) (hi : i ∈ Finset.range W.k) : 0 ≤ loss i := by
    obtain ⟨hp, hq, hc⟩ := hn i (Finset.mem_range.mp hi)
    exact add_nonneg (add_nonneg (add_nonneg (hl _ hp) (hl _ hq)) (hl _ hc)) (by positivity)
  intro i hi
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum i (Finset.mem_range.mpr hi)
  obtain ⟨hp, hq, hc⟩ := hn i hi
  have hlp := hl (W.pos i) hp
  have hlq := hl (W.neg i) hq
  have hlc := hl (i+1) hc
  change lost W (W.pos i) (F.plus i) + lost W (W.neg i) (F.minus i) + lost W (i+1) (F.carry i) +
    2 * F.carry i = 0 at hzero
  refine ⟨by omega, ?_, ?_⟩
  · intro hf
    have : lost W (W.pos i) (F.plus i) = 0 := by omega
    simpa [lost, hf] using this
  · intro hf
    have : lost W (W.neg i) (F.minus i) = 0 := by omega
    simpa [lost, hf] using this

/-- Count level increments on the unredirected walk. Lifting the test weight
at the root from zero to one restores the true level of every success head;
on the tail side this adds exactly the root output. -/
private theorem level_balance {W : Walk} {F : ArcFlow} (con : F.Conserved W)
    (clean : ∀ i < W.k, F.NoFailureAt W i) :
    F.out 0 = ∑ i ∈ Finset.range W.k, (F.plus i - F.minus i) := by
  let f (r : ℕ) := W.level r + if r = 0 then 1 else 0
  have head {j : ℕ} (hj0 : 0 < j) (hj : j ≤ W.k) : headValue W f j = W.level j := by
    by_cases hw : j = W.k
    · simp [headValue, f, hw, W.level_root, W.level_win]
    · simp [headValue, f, show j ≠ W.k + 1 by omega, hw, hj0.ne']
  have edge (j : ℕ) (a x : ℤ) (hj0 : 0 < j) (hj : j ≤ W.k + 1)
      (fail : j = W.k + 1 → a = 0) (step : j ≤ W.k → W.level j = x) :
      a * headValue W f j = a * x := by
    by_cases hf : j = W.k + 1
    · simp [fail hf]
    · have hj' : j ≤ W.k := by omega
      rw [head hj0 hj', step hj']
  apply add_left_cancel (a := ∑ i ∈ Finset.range W.k, F.out i * W.level i)
  calc
    _ = ∑ r ∈ Finset.range W.k, F.out r * f r := by
      simp [f, mul_add, mul_ite, Finset.sum_add_distrib, Finset.sum_ite_eq', W.hk]
    _ = _ := ArcFlow.weighted con f
    _ = _ := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hik := Finset.mem_range.mp hi
      obtain ⟨hc, hp, hq⟩ := clean i hik
      have hp0 := W.pos_later i hik
      have hq0 := W.neg_later i hik
      rw [edge _ _ _ (by omega) (W.pos_bound i hik) hp (W.level_pos i hik),
        edge _ _ _ (by omega) (W.neg_bound i hik) hq (W.level_neg i hik), ArcFlow.out, hc]
      ring

private theorem empty_of_root {W : Walk} {F : ArcFlow} (con : F.Conserved W)
    (hn : ∀ i < W.k, F.NonnegAt i) (hzero : F.out 0 = 0) :
    ∀ i < W.k, F.plus i = 0 ∧ F.minus i = 0 ∧ F.carry i = 0 := by
  intro r
  induction r using Nat.strong_induction_on with
  | h r ih =>
    intro hr
    have ho : F.out r = 0 := by
      rcases eq_or_ne r 0 with rfl | hr0
      · exact hzero
      rw [ArcFlow.nonroot con hr hr0]
      apply Finset.sum_eq_zero
      intro i hi
      have hir := Finset.mem_range.mp hi
      obtain ⟨hp, hq, hc⟩ := ih i hir (hir.trans hr)
      simp [ArcFlow.sent, hp, hq, hc]
    obtain ⟨hp, hq, hc⟩ := hn r hr
    unfold ArcFlow.out at ho
    omega

private theorem flow_zero_of_nonneg (W : Walk) (h : ℕ) (z v c : ℕ → ℤ)
    (hz : ∀ i < W.k, -1 ≤ z i ∧ z i ≤ 1) (hv : ∀ i < W.k, -T h < v i ∧ v i < T h)
    (con : (digitFlow h z v c).Conserved W) (hroot : c 0 = -∑ i ∈ Finset.range W.k, z i)
    (hs : 0 ≤ (digitFlow h z v c).out 0) : ∀ i < W.k, z i = 0 ∧ v i = 0 := by
  let F := digitFlow h z v c
  have hn : ∀ i < W.k, F.NonnegAt i := flow_nonneg con
    (fun i hi => digit_nonneg_at h z v c i (hz i hi) (hv i hi)) hs
  have clean := no_failure con hn
  have hc0 : c 0 = 0 := (clean 0 W.hk).1
  have hzero : F.out 0 = 0 := calc
    _ = ∑ i ∈ Finset.range W.k, (F.plus i - F.minus i) := level_balance con clean
    _ = ∑ i ∈ Finset.range W.k, z i := by simp [F, digitFlow]
    _ = 0 := by omega
  intro i hi
  obtain ⟨hp, hq, hc⟩ := empty_of_root con hn hzero i hi
  change c i = 0 at hc
  change T h * c i + v i + z i = 0 at hp
  change T h * c i + v i = 0 at hq
  simp only [hc, mul_zero, zero_add] at hp hq
  omega

/-- A bounded conserved digit flow satisfying the root height equation is trivial. -/
theorem flow_zero (W : Walk) (h : ℕ) (z v c : ℕ → ℤ)
    (hz : ∀ i < W.k, -1 ≤ z i ∧ z i ≤ 1) (hv : ∀ i < W.k, -T h < v i ∧ v i < T h)
    (hc : ∀ r < W.k, raw W z v r = ∑ i ∈ Finset.range W.k, c i * col W h i r)
    (hroot : c 0 = -∑ i ∈ Finset.range W.k, z i) : ∀ i < W.k, z i = 0 ∧ v i = 0 := by
  have con := digit_conserved W h z v c hc
  by_cases hs : 0 ≤ (digitFlow h z v c).out 0
  · exact flow_zero_of_nonneg W h z v c hz hv con hroot hs
  have outNeg (i : ℕ) : (digitFlow h (-z) (-v) (-c)).out i = -(digitFlow h z v c).out i := by
    dsimp only [ArcFlow.out, digitFlow, Pi.neg_apply]
    ring
  have conNeg : (digitFlow h (-z) (-v) (-c)).Conserved W := by
    intro r hr
    rw [outNeg, con r hr, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [ArcFlow.sent, digitFlow, Pi.neg_apply]
    ring
  have hrootNeg : (-c) 0 = -∑ i ∈ Finset.range W.k, (-z) i := by
    simp [Finset.sum_neg_distrib, hroot]
  have result := flow_zero_of_nonneg W h (-z) (-v) (-c)
    (fun i hi => by have := hz i hi; simp only [Pi.neg_apply]; omega)
    (fun i hi => by have := hv i hi; simp only [Pi.neg_apply]; omega)
    conNeg hrootNeg (by rw [outNeg]; omega)
  simpa only [Pi.neg_apply, neg_eq_zero] using result

end E1
