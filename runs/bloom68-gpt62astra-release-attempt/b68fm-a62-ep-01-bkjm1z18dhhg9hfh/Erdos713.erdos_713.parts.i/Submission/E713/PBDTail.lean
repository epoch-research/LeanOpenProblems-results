import Submission.E713.PBDCounts

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Summing (6) on successive doubling intervals and absorbing the first
mass on the right of (7). The number of doublings and the starting cutoff
may both be taken to be `log₂(n) + 12`. -/
noncomputable section
open Finset SimpleGraph
open scoped Classical
namespace Erdos713Partial.Prism.PBD
variable {V : Type} [Fintype V] (G : SimpleGraph V)

private abbrev cost := 6*(Nat.card V : ℝ)^2 + 2*(highMass G : ℝ)

/-- The coefficient of `cost` sums geometrically; the flux error is paid
once per band. The inequality is multiplied through by the starting cutoff. -/
theorem dyadic_tail {B : ℝ}
    (bound : ∀ a : ℕ, 2 ≤ a → (flux G a : ℝ) ≤ a*B)
    (m s : ℕ) (hs : 4 ≤ s) (hstop : Nat.card V < 2^m*s) :
    (s:ℝ) * (tail G s : ℝ) ≤ 2 * cost G + 2*s*m*B := by
  induction m generalizing s with
  | zero =>
    simp only [pow_zero, one_mul] at hstop
    have he : above G s = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr; intro p hp
      have hd : code G p ≤ Nat.card V := Finite.card_subtype_le _
      exact hstop.not_ge ((mem_filter.mp hp).2.trans hd)
    simp only [tail, mass, he, sum_empty, Nat.cast_zero, mul_zero, zero_mul, add_zero]
    dsimp only [cost]; positivity
  | succ m ih =>
    have hstop' : Nat.card V < 2^m*(2*s) := by simpa only [pow_succ, mul_assoc] using hstop
    have ht := ih (2*s) (by omega) hstop'
    have hb : (s:ℝ) * (mass G (layer G s (2*s)) : ℝ) ≤ cost G + flux G (2*s) := by
      dsimp only [cost]; exact_mod_cast band_estimate G hs
    have hf := bound (2*s) (by omega)
    have he : tail G s = mass G (layer G s (2*s)) + tail G (2*s) := split_above G (by omega) _
    rw [he, Nat.cast_add]; simp only [Nat.cast_mul, Nat.cast_ofNat] at ht hf
    rw [Nat.cast_succ]; linarith only [ht,hb,hf]

def cutoff (n : ℕ) := Nat.log 2 n + 12

/-- Division form of the absorbed estimate. -/
theorem absorbed {B : ℝ}
    (bound : ∀ a : ℕ, 2 ≤ a → (flux G a : ℝ) ≤ a*B) :
    (highMass G : ℝ) ≤ 36*(Nat.card V : ℝ)^2 / cutoff (Nat.card V) + 7*cutoff (Nat.card V)*B := by
  let n := Nat.card V
  let a := cutoff n
  have ha : 12 ≤ a := by dsimp [a,cutoff]; omega
  have hstop : n < 2^a*a := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).trans_le
    ((Nat.pow_le_pow_right (by decide) (by dsimp [a,cutoff]; omega)).trans
      (Nat.le_mul_of_pos_right _ (by omega)))
  have ht := dyadic_tail G bound a a (by omega) hstop
  have hm : 3*(mass G (layer G 4 a) : ℝ) ≤ (highMass G : ℝ) + flux G a := by
    exact_mod_cast middle_estimate G (a := a) (by omega)
  have he : highMass G = mass G (layer G 4 a) + tail G a := split_above G (by omega) _
  have he' : (highMass G : ℝ) = (mass G (layer G 4 a) : ℝ) + tail G a := by exact_mod_cast he
  have hmid : 2*(highMass G : ℝ) ≤ 3*(tail G a : ℝ) + a*B := by
    linarith only [hm,he',bound a (by omega)]
  have ha' : (12:ℝ) ≤ a := by exact_mod_cast ha
  have hp : (0:ℝ) < a := by linarith only [ha']
  have habs : 12*(highMass G : ℝ) ≤ a*(highMass G : ℝ) := mul_le_mul_of_nonneg_right ha' (Nat.cast_nonneg _)
  change (highMass G : ℝ) ≤ 36*(n:ℝ)^2 / (a:ℝ) + 7*a*B
  calc
    _ ≤ (36*(n:ℝ)^2 + 7*a*B*a) / (a:ℝ) := by
      apply (le_div_iff₀ hp).mpr
      change (a:ℝ) * (tail G a : ℝ) ≤ 2*(6*(n:ℝ)^2+2*(highMass G : ℝ)) + 2*a*a*B at ht
      linarith only [ht,habs,mul_le_mul_of_nonneg_left hmid hp.le]
    _ = _ := by rw [add_div, mul_div_cancel_right₀ _ hp.ne']

end Erdos713Partial.Prism.PBD
