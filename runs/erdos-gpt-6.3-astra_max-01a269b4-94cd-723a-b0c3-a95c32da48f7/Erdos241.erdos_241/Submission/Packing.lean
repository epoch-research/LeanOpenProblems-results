import Mathlib

/-!
# Integer certificates for signs of polynomials

For a trigonometric bound we will check some integer polynomials, after a
change of variables that reduces the sign test to nonnegativity of coefficients.
To avoid storing long coefficient lists, evaluate each polynomial at a large
natural number `B`. The coefficients can be recovered if we have a bound on
their absolute values. All the finite calculations are checked by the kernel.
-/

namespace Erdos241.Dual

/-- `Pack x z w M` means that there is an integer polynomial, with coefficients
bounded in absolute value by `M`, taking values `z` at `B` and `w` at `x`. -/
inductive Pack (B : ℕ) (x : ℝ) : ℤ → ℝ → ℕ → Prop where
  | zero {M : ℕ} : Pack B x 0 0 M
  | step {M : ℕ} {z a : ℤ} {w : ℝ} (ha : a.natAbs ≤ M) (p : Pack B x z w M) :
      Pack B x (a+B*z) (a+x*w) M

variable {B M M' : ℕ} {x w w' : ℝ} {z z' : ℤ}

lemma Pack.const {a : ℤ} (ha : a.natAbs ≤ M) : Pack B x a (a : ℝ) M := by
  simpa using Pack.step ha (Pack.zero (B := B) (x := x))

lemma Pack.mono (p : Pack B x z w M) (h : M ≤ M') : Pack B x z w M' := by
  induction p with
  | zero => exact zero
  | step ha _ ih => exact step (ha.trans h) (ih h)

lemma Pack.add (p : Pack B x z w M) (q : Pack B x z' w' M') :
    Pack B x (z+z') (w+w') (M+M') := by
  induction p generalizing z' w' with
  | zero => simpa using q.mono (Nat.le_add_left _ _)
  | @step m t a v ha h ih =>
    cases q with
    | zero => simpa using (step ha h).mono (Nat.le_add_right m _)
    | @step n u b r hb g =>
      have hl : (a+b).natAbs ≤ m+M' := (Int.natAbs_add_le _ _).trans (Nat.add_le_add ha hb)
      convert step hl (ih g) using 1 <;> push_cast <;> ring

lemma Pack.scale (p : Pack B x z w M) {k : ℤ} {r : ℕ} (hk : k.natAbs ≤ r) :
    Pack B x (k*z) (k*w) (r*M) := by
  induction p with
  | zero => simpa using (zero (B := B) (x := x) (M := r * _))
  | @step m t a v ha _ ih =>
    have hl : (k*a).natAbs ≤ r*m := by
      rw [Int.natAbs_mul]; exact Nat.mul_le_mul hk ha
    convert step hl ih using 1 <;> push_cast <;> ring

lemma Pack.aff (p : Pack B x z w M) {a b r : ℕ} (ha : a ≤ r) (hb : b ≤ r) :
    Pack B x ((a+b*(B:ℤ))*z) ((a+b*x)*w) ((r+r)*M) := by
  have q : Pack B x (B*z) (x*w) M := by
    simpa using step (a := 0) (Nat.zero_le M) p
  have p' := p.scale (k := a) (r := r) (by simpa using ha)
  have q' := q.scale (k := b) (r := r) (by simpa using hb)
  convert p'.add q' using 1 <;> push_cast <;> ring

/-- Check that `t` has at most `k` base-`B` digits, all strictly below `B/2`. -/
def checkDigits (B : ℕ) : ℕ → ℕ → Bool
  | 0, t => t == 0
  | k+1, t => decide (2*(t%B)<B) && checkDigits B k (t/B)

private lemma unpack {k t : ℕ} (hb : 0 < B) (h : checkDigits B k t = true) :
    ∃ a u l : ℕ, 2*a < B ∧ t = a+B*u ∧ checkDigits B l u = true := by
  cases k with
  | zero =>
    simp [checkDigits] at h
    exact ⟨0,0,0,by simpa,by simp [h],rfl⟩
  | succ k =>
    simp only [checkDigits, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨_,_,_,h.1,(Nat.mod_add_div _ _).symm,h.2⟩

lemma Pack.nonneg (p : Pack B x z w M) (hx : 0 ≤ x) (hM : 2*M < B)
    {k t : ℕ} (ht : z = t) (h : checkDigits B k t = true) : 0 ≤ w := by
  induction p generalizing k t with
  | zero => exact le_rfl
  | @step m z a w ha p ih =>
    have hb : 0 < B := by omega
    obtain ⟨b,u,l,hb',he,hu⟩ := unpack hb h
    rw [he] at ht
    push_cast at ht
    have hdiv : (B:ℤ) ∣ a-b := ⟨(u:ℤ)-z, by linarith⟩
    have heq : a = b := by
      apply sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdiv ?_)
      rw [sub_eq_add_neg]
      apply lt_of_le_of_lt (Int.natAbs_add_le _ _)
      simp only [Int.natAbs_natCast, Int.natAbs_neg]
      omega
    rw [heq] at ht ⊢
    have hz : z = (u:ℤ) := mul_left_cancel₀ (show (B:ℤ) ≠ 0 by positivity)
      (add_left_cancel ht)
    exact add_nonneg (by positivity) (mul_nonneg hx (ih hM hz hu))

end Erdos241.Dual
