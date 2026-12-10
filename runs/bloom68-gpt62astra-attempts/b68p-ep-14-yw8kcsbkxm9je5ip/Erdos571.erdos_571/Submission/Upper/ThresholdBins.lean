import Submission.Upper.FareyTemplate

/-! # Paying the largest interval fee at the sharp power-law scale

`d` is the reduced degree available for growing the tree and `D` is the
upper degree bound used in the interval fee. Only their bounded ratio is
used here. Even when the gap inequality is an equality, the positive
number of saved degrees makes the fee an arbitrarily small fraction.
-/

namespace Erdos571.Hub.Threshold
open Finset

/-- Turning an integer exponent comparison into a saving of a coefficient.
Positivity of `w` pays for `Q` also in the equality case `b*Y = p*w`. -/
theorem power_saving {n d b p w Y Q : ℕ} (hn : 0 < n) (hb : 0 < b) (hw : 0 < w)
    (hQ : 0 < Q) (gap : b * Y ≤ p * w)
    (scale : (Q : ℝ) * (n : ℝ)^((p : ℝ)/b) ≤ d) : Q * n^Y ≤ d^w := by
  have hexp : (Y : ℝ) ≤ (p : ℝ)/b * w := by
    rw [div_mul_eq_mul_div₀, le_div_iff₀ (by exact_mod_cast hb : (0 : ℝ) < b)]
    exact_mod_cast (Nat.mul_comm b Y ▸ gap : Y*b ≤ p*w)
  have power : (n : ℝ)^Y ≤ ((n : ℝ)^((p : ℝ)/b))^w := calc
    _ = (n : ℝ)^(Y : ℝ) := (Real.rpow_natCast ..).symm
    _ ≤ (n : ℝ)^((p : ℝ)/b * w) := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) hexp
    _ = _ := Real.rpow_mul_natCast (Nat.cast_nonneg _) _ _
  have pay : (Q : ℝ)*(n : ℝ)^Y ≤ (d : ℝ)^w := calc
    _ ≤ (Q : ℝ)^w * ((n : ℝ)^((p : ℝ)/b))^w :=
      mul_le_mul (le_self_pow₀ (by exact_mod_cast hQ) hw.ne') power (by positivity) (by positivity)
    _ = ((Q : ℝ)*(n : ℝ)^((p : ℝ)/b))^w := (mul_pow ..).symm
    _ ≤ _ := pow_le_pow_left₀ (by positivity) scale w
  exact_mod_cast pay

/-- A single numerical bin fee. Its saving exponent `w` lies in `[1,b]`;
there is no replacement of a truncated natural difference by a negative
power, nor any assumption of a strict gap inequality. -/
theorem bin_cost_le {n d D K b p w Y A : ℕ} (hn : 0 < n) (hb : 0 < b) (hw : 0 < w)
    (wb : w ≤ b) (hK : 0 < K) (hi : D ≤ K*d) (gap : b*Y ≤ p*w)
    (scale : ((A*K^b+1 : ℕ) : ℝ) * (n : ℝ)^((p : ℝ)/b) ≤ d) :
    A * (n^(1+Y)*D^(b-w)) ≤ n*d^b := by
  have saved := power_saving hn hb hw (Nat.succ_pos _) gap scale
  have coef : A*K^(b-w) ≤ A*K^b+1 :=
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hK (Nat.sub_le ..))).trans (Nat.le_succ _)
  calc A * (n^(1+Y)*D^(b-w)) ≤ A * (n^(1+Y)*(K*d)^(b-w)) :=
         Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hi _))
       _ = n * (((A*K^(b-w))*n^Y)*d^(b-w)) := by rw [pow_add, pow_one, mul_pow]; ac_rfl
       _ ≤ n * (d^w*d^(b-w)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
         ((Nat.mul_le_mul_right _ coef).trans saved))
       _ = _ := by rw [← pow_add, Nat.add_sub_of_le wb]

/-- One **host-dependent** maximum `L` for *all* intervals, with a
host-independent required power-law coefficient. -/
theorem interval_budget {h k p : ℕ} (a : Hubs h → ℕ) (hk : 2 ≤ k)
    (gap : ∀ B : Interval h, Interval.b a k * B.Y a ≤ p*(k*B.Y a+B.u))
    {n d D K : ℕ} (A : ℕ) (hn : 0 < n) (hK : 0 < K) (hi : D ≤ K*d)
    (scale : ((A*K^(Interval.b a k)+1 : ℕ) : ℝ) * (n : ℝ)^((p : ℝ)/Interval.b a k) ≤ d) :
    ∃ L : ℕ, (∀ B : Interval h, n^(1+B.Y a)*D^(Interval.b a k-(k*B.Y a+B.u)) ≤ L) ∧
      A*L ≤ n*d^(Interval.b a k) := by
  classical
  let := Fintype.ofInjective (fun B : Interval h ↦ (B.l,B.r)) (by
    rintro ⟨l,r,lr⟩ ⟨l',r',lr'⟩ eq
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    rfl)
  let fee (B : Interval h) := n^(1+B.Y a)*D^(Interval.b a k-(k*B.Y a+B.u))
  obtain ⟨B,_,largest⟩ := (univ : Finset (Interval h)).exists_max_image fee ⟨Interval.full h,mem_univ _⟩
  refine ⟨fee B,fun I ↦ largest I (mem_univ _),?_⟩
  have account := B.edge_account (a := a) hk
  have hu := B.internal_add_one
  apply bin_cost_le hn (by unfold Interval.b; omega) (by omega) (by omega) hK hi (gap B) scale

end Erdos571.Hub.Threshold
