import Submission.BankDef

/-!
# Recurrence for the signed sieve count

First sum over *all* primes by the two Buchstab identities. The restricted
sum can only increase by two per omitted prime, which is the parent's fine.
The fines on the children themselves are then covered by `Drop`.
-/

set_option autoImplicit false
noncomputable section
namespace E970.Tree
open Real Finset

variable {X : ℝ} {b : Bool} {d z : ℕ}

/-- Reversing the sign on the children leaves the same Liouville error
for either parity. The endpoint errors cost at most two in total. -/
private lemma signed_full (a : ℤ) (hx : 0 < X) (h : Node X b d z) :
    ∑ p ∈ Nat.primesBelow z, signed X a (!b) (d*p) p ≤
      signed X a b d z + (2 + |∑ n ∈ seg (X/d), (ArithmeticFunction.liouville n : ℝ)|) := by
  have hy : 0 < X/d := div_pos hx (Nat.cast_pos.mpr h.pos)
  have hc := buchstab X a d z h.rough
  have hr := ref_buchstab (X/d) b z
  obtain ⟨hc₁, hc₂⟩ := abs_le.mp (count_mod_bound hx.le a d h.pos)
  have hl := Nat.floor_le hy.le
  have hu := Nat.lt_floor_add_one (X/d)
  have hL := le_abs_self (∑ n ∈ seg (X/d), (ArithmeticFunction.liouville n : ℝ))
  cases b <;>
    simp only [signed, Bool.not_true, Bool.not_false, Bool.false_eq_true, if_false, if_true,
      sum_sub_distrib, Nat.cast_mul, ← div_div, one_mul, neg_one_mul] at hr ⊢ <;>
    linarith

/-- Every omitted child is even and below the square of its cutoff. -/
private lemma signed_omitted (a : ℤ) (hx : 0 < X) (hd : 0 < d) {p : ℕ}
    (hp : p ∈ Nat.primesBelow z \ kids b (log (X/d)) z) :
    -2 ≤ signed X a (!b) (d*p) p := by
  obtain ⟨hpz, hnot⟩ := mem_sdiff.mp hp
  have hn : ¬ (b = true ∨ 3 * log p ≤ log (X/d)) :=
    fun h ↦ hnot (mem_filter.mpr ⟨hpz, h⟩)
  obtain ⟨hb, ht⟩ := not_or.mp hn
  have hp' := (Nat.prime_of_mem_primesBelow hpz).pos
  have hlt : X / ((d*p : ℕ) : ℝ) < (p : ℝ)^2 := by
    apply (log_lt_log_iff (by positivity) (by positivity)).mp
    rw [log_child hx hd hp', log_pow, Nat.cast_ofNat]
    linarith
  rw [Bool.eq_false_iff.mpr hb]
  change -2 ≤ col X a (d*p) p - ref (X / ((d*p : ℕ) : ℝ)) true p
  linarith [col_nonneg X a (d*p) p, ref_true hlt]

private lemma signed_kids (a : ℤ) (hx : 0 < X) (h : Node X b d z) :
    ∑ p ∈ kids b (log (X/d)) z, signed X a (!b) (d*p) p ≤
      balance X a b d z + (2 + |∑ n ∈ seg (X/d), (ArithmeticFunction.liouville n : ℝ)|) := by
  have hsub : kids b (log (X/d)) z ⊆ Nat.primesBelow z := filter_subset _ _
  have hall := signed_full a hx h
  rw [← sum_sdiff hsub] at hall
  have homit : -fine b (log (X/d)) z ≤
      ∑ p ∈ Nat.primesBelow z \ kids b (log (X/d)) z, signed X a (!b) (d*p) p := by
    calc
      _ = ∑ _ ∈ Nat.primesBelow z \ kids b (log (X/d)) z, (-2 : ℝ) := by
        rw [sum_const, nsmul_eq_mul, fine]
        ring
      _ ≤ _ := sum_le_sum fun _ hp ↦ signed_omitted a hx h.pos hp
  unfold balance
  linarith

/-- The signed count with the omission charge propagates up the restricted tree,
with the sum of the constants for the two sources of error. -/
theorem recurrence (hd : Drop) (hr : Remainder) : Recurrence := by
  intro k
  obtain ⟨D, hD, hdrop⟩ := hd k
  obtain ⟨R, hR, hrem⟩ := hr k
  refine ⟨D + R, by linarith, ?_⟩
  intro X a b d z hx h ht
  have hy : 0 < X/d := div_pos hx (Nat.cast_pos.mpr h.pos)
  have herr := hrem b _ z hy h.live (by linarith)
  have hs := (signed_kids a hx h).trans (add_le_add_right herr _)
  have hf : ∑ p ∈ kids b (log (X/d)) z, fine (!b) (log (X / ((d*p : ℕ) : ℝ))) p ≤
      D * (X/d) * powW k b (log (X/d)) z := by
    cases b with
    | false =>
      -- Even children have no omissions.
      simp only [Bool.not_false, fine_true, sum_const_zero]
      have hD' : 0 < D := by linarith
      have ht' := h.live.pos
      have hz := h.live.log_pos
      unfold powW
      positivity
    | true =>
      have hcost := hdrop _ _ h.live (by linarith)
      rw [exp_log hy] at hcost
      refine le_trans (le_of_eq ?_) hcost
      refine sum_congr rfl fun p hp ↦ ?_
      rw [log_child hx h.pos (mem_kids.mp hp).2.1.pos]
      rfl
  unfold balance at hs ⊢
  rw [sum_add_distrib]
  exact (add_le_add hs hf).trans_eq (by ring)

end E970.Tree
