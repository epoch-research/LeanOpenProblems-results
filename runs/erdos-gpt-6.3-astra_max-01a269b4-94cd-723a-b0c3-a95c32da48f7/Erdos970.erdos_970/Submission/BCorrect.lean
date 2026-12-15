import Submission.BankDef

/-!
# Correcting the signed count

At a node of residual length `y` add `D * y * U` to the balance.  The
factor `y` converts the weighted sum `up` into an ordinary sum over the
children.  We choose `D` both to pay for the error in `Recurrence` and to
make the result nonnegative in the bottom range of logarithmic lengths.
-/

set_option autoImplicit false
noncomputable section
namespace E970.Tree
open Real Finset

private def corrected (D : ℝ) (U : Test) (X : ℝ) (a : ℤ) : Fund := fun b d z ↦
  balance X a b d z + D * (X/d) * U b (log (X/d)) z

variable {b : Bool} {d z k : ℕ} {X D C t T : ℝ} {a : ℤ} {U : Test}

private lemma powW_nonneg (k : ℕ) (h : Live b t z) : 0 ≤ powW k b t z :=
  div_nonneg (pow_nonneg (div_nonneg h.log_pos.le h.pos.le) _) (sq_nonneg _)

/-- Uniform positive lower bound for the weight on bounded log lengths. -/
private lemma powW_floor (k : ℕ) (h : Live b t z) (ht : t ≤ T) :
    (log 2 / T)^k / T^2 ≤ powW k b t z := by
  have hz : log 2 ≤ log z := log_le_log (by norm_num) (by exact_mod_cast h.hz)
  have hT := h.pos.trans_le ht
  have hl : 0 < log 2 := log_pos (by norm_num)
  exact div_le_div₀ (pow_nonneg (div_nonneg h.log_pos.le h.pos.le) _)
    (pow_le_pow_left₀ (by positivity) (div_le_div₀ h.log_pos.le hz h.pos ht) k)
    (sq_pos_of_pos h.pos) (pow_le_pow_left₀ h.pos.le ht 2)

/-- The drift of `U` absorbs the recurrence error when `C ≤ D`. -/
private lemma corrected_step (hx : 0 < X) (hn : Node X b d z) (hD : 0 ≤ D) (hCD : C ≤ D)
    (hr : ∑ p ∈ kids b (log (X/d)) z, balance X a (!b) (d*p) p ≤
      balance X a b d z + C * (X/d) * powW k b (log (X/d)) z)
    (hu : up U b (log (X/d)) z + powW k b (log (X/d)) z ≤ U b (log (X/d)) z) :
    ∑ p ∈ kids b (log (X/d)) z, corrected D U X a (!b) (d*p) p ≤
      corrected D U X a b d z := by
  have hy : 0 < X / d := div_pos hx (Nat.cast_pos.mpr hn.pos)
  have heq : (∑ p ∈ kids b (log (X/d)) z,
      D * (X / ((d*p : ℕ) : ℝ)) * U (!b) (log (X / ((d*p : ℕ) : ℝ))) p) =
      D * (X/d) * up U b (log (X/d)) z := by
    rw [up, mul_sum]
    refine sum_congr rfl fun p hp ↦ ?_
    rw [log_child hx hn.pos (mem_kids.mp hp).2.1.pos, Nat.cast_mul, ← div_div]
    ring
  unfold corrected
  rw [sum_add_distrib, heq]
  have hpay := mul_le_mul_of_nonneg_left hu (mul_nonneg hD hy.le)
  have herr := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCD hy.le)
    (powW_nonneg k hn.live)
  linarith only [hr, hpay, herr]

/-- On the bottom range it suffices for the correction to cover twice the length. -/
private lemma corrected_nonneg_of_two (hx : 0 < X) (hn : Node X b d z)
    (hu : 2 ≤ D * U b (log (X/d)) z) : 0 ≤ corrected D U X a b d z := by
  have hy : 0 < X / d := div_pos hx (Nat.cast_pos.mpr hn.pos)
  have hs : -(2 * (X/d)) ≤ signed X a b d z := by
    cases b with
    | false =>
      have hy1 : 1 ≤ X / d := (log_nonneg_iff hy).mp hn.live.pos.le
      simp only [signed, Bool.false_eq_true, ↓reduceIte]
      linarith only [col_bound hx.le a d z hn.pos, ref_nonneg (X/d) false z, hy1]
    | true =>
      simp only [signed, ↓reduceIte]
      linarith only [ref_le hy.le true z, col_nonneg X a d z]
  unfold corrected balance
  linarith only [hs, fine_nonneg b (log (X/d)) z, mul_le_mul_of_nonneg_right hu hy.le]

/-- At log lengths at least `2*T`, every child has log length at least `T`
and strictly smaller cutoff. Thus nonnegativity propagates from `[T,2*T]`. -/
private lemma propagate_nonneg {H : Fund} (hx : 0 < X)
    (hstep : ∀ b d z, Node X b d z → 2*T ≤ log (X/d) →
      ∑ p ∈ kids b (log (X/d)) z, H (!b) (d*p) p ≤ H b d z)
    (hbase : ∀ b d z, Node X b d z → T ≤ log (X/d) → log (X/d) ≤ 2*T → 0 ≤ H b d z)
    (b : Bool) (d z : ℕ) (hn : Node X b d z) (ht : T ≤ log (X/d)) : 0 ≤ H b d z := by
  induction z using Nat.strong_induction_on generalizing b d with
  | h z ih =>
    rcases le_total (log (X/d)) (2*T) with h | h
    · exact hbase b d z hn ht h
    refine le_trans (sum_nonneg fun p hp ↦ ?_) (hstep b d z hn h)
    exact ih p (mem_kids.mp hp).1 (!b) (d*p) (hn.child hx hp)
      ((show T ≤ log (X/d) / 2 by linarith only [h]).trans (hn.half hx hp))

private lemma corrected_root {K : ℝ} (hx : 0 < X) (hD : 0 ≤ D) (hK : D*C ≤ K)
    (ht : 1 ≤ log X) (hu : U true (log X) z ≤ C * log (log X) / (log X)^2) :
    corrected D U X a true 1 z ≤ col X a 1 z + K * X * log (log X) / (log X)^2 := by
  simp only [corrected, balance, signed, ↓reduceIte, Nat.cast_one, div_one, fine_true, add_zero]
  refine add_le_add (sub_le_self _ (ref_nonneg _ _ _)) ?_
  calc
    _ ≤ D * X * (C * log (log X) / (log X)^2) :=
      mul_le_mul_of_nonneg_left hu (mul_nonneg hD hx.le)
    _ = D*C * X * log (log X) / (log X)^2 := by ring
    _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hK hx.le) (log_nonneg ht)) (sq_nonneg _)

/-- A superharmonic potential for the recurrence error gives a bank whose
root cost is at most `K * X * log (log X) / (log X)^2` above the column count. -/
theorem bank_bound (hr : Recurrence) (hc : Charge) : BankBound := by
  obtain ⟨k, U, A, _, hA, hu⟩ := hc
  obtain ⟨C, hC, hs⟩ := hr k
  let T := max A C
  have hAT : A ≤ T := le_max_left _ _
  have hCT : C ≤ T := le_max_right _ _
  have hT : 10 ≤ T := hA.trans hAT
  have hT0 : 0 < T := by linarith only [hT]
  -- Pay at least 2 per unit of residual length throughout the bottom range.
  let w := (log 2 / (2*T))^k / (2*T)^2
  have hw : 0 < w := by
    have hl : 0 < log 2 := log_pos (by norm_num)
    unfold w
    positivity
  let D := max C (2/w)
  have hCD : C ≤ D := le_max_left _ _
  have hD : 0 ≤ D := by linarith only [hC, hCD]
  have hwD : 2 ≤ D * w := (div_le_iff₀ hw).mp (le_max_right _ _)
  let K := max T (D*A)
  have hTK : T ≤ K := le_max_left _ _
  have hDA : D*A ≤ K := le_max_right _ _
  refine ⟨K, hT.trans hTK, ?_⟩
  intro X hx a
  let H := corrected D U X a
  have hstep : ∀ b d z, Node X b d z → 2*T ≤ log (X/d) →
      ∑ p ∈ kids b (log (X/d)) z, H (!b) (d*p) p ≤ H b d z := by
    intro b d z hn ht
    have h : T ≤ log (X/d) := by linarith only [hT0, ht]
    exact corrected_step hx hn hD hCD (hs X a b d z hx hn (hCT.trans h))
      (hu b _ z hn.live (hAT.trans h)).2.2
  have hbase : ∀ b d z, Node X b d z → T ≤ log (X/d) → log (X/d) ≤ 2*T →
      0 ≤ H b d z := by
    intro b d z hn hlo hhi
    apply corrected_nonneg_of_two hx hn
    exact hwD.trans (mul_le_mul_of_nonneg_left ((powW_floor k hn.live hhi).trans
      (hu b _ z hn.live (hAT.trans hlo)).1) hD)
  have hH := propagate_nonneg hx hstep hbase
  -- The positive part enforces the global condition without changing H on
  -- any node used by the bank's step or root bound.
  refine ⟨fun b d z ↦ max (H b d z) 0, ?_⟩
  constructor
  · exact fun _ _ _ ↦ le_max_right _ _
  · intro d z hn ht
    have hu0 : 0 ≤ U false (log (X/d)) z := (powW_nonneg k hn.live).trans
      (hu false _ z hn.live (hAT.trans (hTK.trans ht))).1
    have hy : 0 < X / d := div_pos hx (Nat.cast_pos.mpr hn.pos)
    refine le_trans ?_ (le_max_left _ _)
    simp only [H, corrected, balance, signed, Bool.false_eq_true, ↓reduceIte]
    exact (le_add_of_nonneg_right (fine_nonneg _ _ _)).trans
      (le_add_of_nonneg_right (by positivity))
  · intro b d z hn ht
    have ht' : 2*T ≤ log (X/d) := by linarith only [hTK, ht]
    refine le_trans ?_ ((hstep b d z hn ht').trans (le_max_left _ _))
    refine sum_le_sum fun p hp ↦ max_le le_rfl ?_
    exact hH (!b) (d*p) p (hn.child hx hp)
      ((show T ≤ log (X/d) / 2 by linarith only [ht']).trans (hn.half hx hp))
  · intro z hl ht
    have ht' := hTK.trans ht
    have hn : Node X true 1 z := ⟨Nat.one_pos, rough_one z, by simpa using hl⟩
    rw [max_eq_left (hH true 1 z hn (by simpa using ht'))]
    exact corrected_root hx hD hDA (by linarith only [ht', hT])
      (hu true _ z hl (hAT.trans ht')).2.1

end E970.Tree
