import Submission.ShaveReduction

/-!
# From the order saving to shaving an arbitrary polynomial window

Use an auxiliary integer scale `y`. Once the fixed factor in `budget_step`
is at most `y`, a step from budget `n * (y^(p+k+1))^p` lands below
`n * (y^(p+k))^p`. At most `2*p*M` such steps suffice when `y` is the
floor `(p*p)`-th root of `x`. Below a fixed threshold, use singles instead.
-/

namespace EG
open Finset
universe u

namespace ShaveTools

private theorem step_exponents {p : ℕ} (hp : 1 ≤ p) (k : ℕ) :
    (p+k+1)*(p-1)+1 ≤ (p+k)*p := by
  cases p with
  | zero => omega
  | succ p => simp only [Nat.add_sub_cancel]; nlinarith

/-- A fixed number of steps at scale `y`, with one unit of exponent of
`y` reserved to absorb the coefficient of the one-step remainder. -/
theorem budget_iterate {p C y : ℕ} (hp : 2 ≤ p) (hord : OrderShave.{u} p C)
    (hy : 2 ≤ y) (hlarge : 2*C*3^(p-1) ≤ y) {V : Type u} [DecidableEq V] [Fintype V]
    (k : ℕ) (S : Finset V) (E : Ed V) (hs : Simple E) (hon : On E S)
    (hb : E.card ≤ S.card * (y^(p+k))^p) :
    ∃ F ⊆ E, Pay (E \ F) ((k*(2*C+1))*S.card) ∧ F.card ≤ S.card * (y^p)^p := by
  induction k generalizing E with
  | zero => exact ⟨E,Subset.rfl,by simpa using (Pay.empty (V := V)),by simpa using hb⟩
  | succ k ih =>
    have ht : 2 ≤ y^(p+k+1) := hy.trans (Nat.le_pow (by omega))
    obtain ⟨G,hG,pg,hc⟩ := budget_step (by omega : 1 ≤ p) hord ht S E hs hon hb
    have hn : 2*C*3^(p-1) * (y^(p+k+1))^(p-1) ≤ (y^(p+k))^p := calc
      _ ≤ y * (y^(p+k+1))^(p-1) := Nat.mul_le_mul_right _ hlarge
      _ = y^((p+k+1)*(p-1)+1) := by rw [pow_succ y ((p+k+1)*(p-1)),pow_mul,Nat.mul_comm y]
      _ ≤ y^((p+k)*p) := Nat.pow_le_pow_right (by omega) (step_exponents (by omega) k)
      _ = _ := pow_mul ..
    obtain ⟨F,hF,pf,hrem⟩ := ih G (fun v h => hs v (hG h)) (fun v w h => hon v w (hG h))
      (hc.trans (Nat.mul_le_mul_left _ hn))
    exact ⟨F,hF.trans hG,(pay_chain hG hF pg pf).mono (le_of_eq (by ring)),hrem⟩

end ShaveTools

/-- An explicit uniform shaving coefficient for a fixed window `M`. -/
theorem shave_of_orderShave {p C : ℕ} (hp : 2 ≤ p) (hord : OrderShave.{u} p C) (M : ℕ) :
    Shave.{u} M ((2*p*M)*(2*C+1) + ((2*C*3^(p-1)+2)^(p*p))^M) := by
  intro V _ _ S E x _hx hs hon hb
  let A := 2*C*3^(p-1)+2
  by_cases hscale : A^(p*p) ≤ x
  · let y := Nat.nthRoot (p*p) x
    have hpos : p*p ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
    have hyA : A ≤ y := (Nat.le_nthRoot_iff hpos).mpr hscale
    have hy : 2 ≤ y := by dsimp [A] at hyA; omega
    have hupper : x ≤ (y^2)^(p*p) := (Nat.lt_pow_nthRoot_add_one hpos x).le.trans
      (Nat.pow_le_pow_left (by change y+1 ≤ y^2; rw [pow_two]; nlinarith) _)
    have hb' : x^M ≤ (y^(p+2*p*M))^p := calc
      _ ≤ ((y^2)^(p*p))^M := Nat.pow_le_pow_left hupper _
      _ = y^((2*(p*p))*M) := by simp only [←pow_mul,Nat.mul_assoc]
      _ ≤ y^((p+2*p*M)*p) := Nat.pow_le_pow_right (by omega) (by nlinarith)
      _ = _ := pow_mul ..
    obtain ⟨F,hF,pf,hrem⟩ := ShaveTools.budget_iterate hp hord hy (by dsimp [A] at hyA; omega)
      (2*p*M) S E hs hon (hb.trans (Nat.mul_le_mul_left _ hb'))
    refine ⟨F,hF,pf.mono (Nat.mul_le_mul_right _ (Nat.le_add_right ..)),hrem.trans (Nat.mul_le_mul_left _ ?_)⟩
    rw [←pow_mul]; exact Nat.pow_nthRoot_le_iff.mpr (.inl hpos)
  · refine ⟨∅,empty_subset _,?_,by simp⟩
    rw [sdiff_empty]; apply (Pay.singles E).mono
    calc
      E.card ≤ S.card*x^M := hb
      _ ≤ S.card*(A^(p*p))^M := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      _ ≤ _ := by rw [Nat.mul_comm S.card]; exact Nat.mul_le_mul_right _ (Nat.le_add_left ..)

/-- The polynomial saving by order suffices for every fixed polynomial
window in the edge budget, in the same vertex universe. -/
theorem exists_shave_of_exists_orderShave :
    (∃ p C : ℕ, 2 ≤ p ∧ OrderShave.{u} p C) → ∀ M : ℕ, ∃ C : ℕ, Shave.{u} M C := by
  rintro ⟨p,C,hp,hord⟩ M
  exact ⟨_,shave_of_orderShave hp hord M⟩

end EG
