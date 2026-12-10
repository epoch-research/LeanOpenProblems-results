import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.Data.Real.Basic

/-!
# Arithmetic of the short-hub parameters

The step sends `(m, p)` to `(m + h*p, (h+1)*p + m)`. It produces exact
integer pairs, not just equivalent fractions. Thus an arbitrary predicate on
pairs needs a base case on the whole positive diagonal. For a predicate on the
ratio the diagonal is constant, so a single base case at `1` suffices.
-/

namespace Erdos571.Parameters

/-- Induction on positive pairs `a ≤ b`. The step may use the fact that its
input is again a positive pair in this range. -/
theorem induction_pairs (P : ℕ → ℕ → Prop) (diag : ∀ a, 0 < a → P a a)
    (step : ∀ m p h, 0 < m → m ≤ p → P m p → P (m + h * p) ((h + 1) * p + m)) :
    ∀ b, 1 ≤ b → ∀ a, 0 < a → a ≤ b → P a b := by
  intro b
  induction b using Nat.strong_induction_on with
  | h b ih =>
    intro hb a ha hab
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact diag _ ha
    · let p := b - a
      have hp : 0 < p := Nat.sub_pos_of_lt hlt
      have hpb : p < b := Nat.sub_lt hb ha
      have hpa : p + a = b := Nat.sub_add_cancel hab
      let h := (a - 1) / p
      let m := (a - 1) % p + 1
      have hm : 0 < m := Nat.succ_pos _
      have hmp : m ≤ p := Nat.succ_le_of_lt (Nat.mod_lt _ hp)
      have hfirst : m + h * p = a := by
        have := Nat.mod_add_div' (a - 1) p
        dsimp only [m, h]
        omega
      have hsecond : (h + 1) * p + m = b := by
        rw [Nat.add_mul, Nat.one_mul]
        omega
      simpa only [hfirst, hsecond] using step m p h hm hmp (ih p hpb hp m hm hmp)

/-- Exact-parameter induction for a predicate closed under every step. -/
theorem all_pairs (P : ℕ → ℕ → Prop) (diag : ∀ a, 0 < a → P a a)
    (step : ∀ m p h, P m p → P (m + h * p) ((h + 1) * p + m)) :
    ∀ b, 1 ≤ b → ∀ a, 0 < a → a ≤ b → P a b :=
  induction_pairs P diag (fun m p h _ _ => step m p h)

/-- For a predicate on the ratio, all positive diagonal pairs represent `1`. -/
theorem all_ratios {K : Type*} [DivisionRing K] [CharZero K] (Q : K → Prop) (one : Q 1)
    (step : ∀ m p h : ℕ, 0 < m → m ≤ p → Q ((m : K) / p) →
      Q (((m + h * p : ℕ) : K) / ((h + 1) * p + m : ℕ))) :
    ∀ b : ℕ, 1 ≤ b → ∀ a : ℕ, 0 < a → a ≤ b → Q ((a : K) / b) := by
  apply induction_pairs (fun a b => Q ((a : K) / b)) _ step
  intro a ha
  simpa only [div_self (Nat.cast_ne_zero.mpr ha.ne' : (a : K) ≠ 0)] using one

/-- Starting at `(1,1)` suffices for all *reduced* positive pairs, even when `P`
depends on the exact parameters. It does not suffice in general for unreduced
pairs: `Nat.Coprime` itself is preserved by the step and fails at `(2,2)`. -/
theorem coprime_pairs (P : ℕ → ℕ → Prop) (one : P 1 1)
    (step : ∀ m p h : ℕ, 0 < m → m ≤ p → m.Coprime p → P m p →
      P (m + h * p) ((h + 1) * p + m)) :
    ∀ b : ℕ, 1 ≤ b → ∀ a : ℕ, 0 < a → a ≤ b → a.Coprime b → P a b := by
  apply induction_pairs (fun m p => m.Coprime p → P m p)
  · intro a _ hcop
    simpa only [(Nat.coprime_self a).mp hcop] using one
  · intro m p h hm hmp ih hc
    have hs : (h + 1) * p + m = p + (m + h * p) := by
      rw [Nat.add_mul, Nat.one_mul]; ac_rfl
    rw [hs, Nat.coprime_add_self_right, Nat.coprime_add_mul_right_left] at hc
    exact step m p h hm hmp hc (ih hc)

/-- The reduced numerator and denominator of `2 - α` parametrize `α ∈ [1,2)`. -/
theorem exists_coprime_parameters (α : ℚ) (lo : 1 ≤ α) (hi : α < 2) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a ≤ b ∧ a.Coprime b ∧ (α : ℝ) = 2 - (a : ℝ) / b := by
  let q : ℚ := 2 - α
  have hnum : 0 < q.num := Rat.num_pos.mpr (sub_pos.mpr hi)
  have hle : q ≤ 1 := sub_le_iff_le_add.mpr (by
    simpa only [one_add_one_eq_two] using add_le_add (le_refl (1 : ℚ)) lo)
  have hcast := Int.natAbs_of_nonneg hnum.le
  refine ⟨q.num.natAbs, q.den, Int.natAbs_pos.mpr hnum.ne', q.den_pos, ?_, q.reduced, ?_⟩
  · exact_mod_cast hcast.le.trans (Rat.num_le_denom_iff.mpr hle)
  · rw [← Int.cast_natCast (R := ℝ) q.num.natAbs, hcast, ← Rat.cast_def q]
    simp [q]

/-- Every rational exponent in `[1,2)` has positive natural parameters `a ≤ b`. -/
theorem exists_parameters (α : ℚ) (lo : 1 ≤ α) (hi : α < 2) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a ≤ b ∧ (α : ℝ) = 2 - (a : ℝ) / b := by
  obtain ⟨a, b, ha, hb, hab, _, he⟩ := exists_coprime_parameters α lo hi
  exact ⟨a, b, ha, hb, hab, he⟩

/-- Integer form of the degree estimate. If a projected object of size `m ≤ K*d`
and count `e` satisfies the old polynomial bound, its witnesses give a bound
for `d` with the new denominator `(h+1)*b + a`. No positive-count or
nonzero-constant hypotheses are needed. -/
theorem degree_pow_le_of_counts {a b h d n m e A K C : ℕ} (hab : a ≤ b)
    (hm : m ≤ K * d) (hp : d ^ (h + 3) ≤ A * n * e) (he : e ^ b ≤ C * m ^ (2 * b - a)) :
    d ^ ((h + 1) * b + a) ≤ A ^ b * C * K ^ (2 * b - a) * n ^ b := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rcases Nat.eq_zero_or_pos b with rfl | hb
    · simpa [Nat.le_zero.mp hab] using he
    · rw [Nat.zero_pow (Nat.add_pos_left (Nat.mul_pos (Nat.succ_pos h) hb) a)]
      exact Nat.zero_le _
  let s := 2 * b - a
  have hs : (h + 1) * b + a + s = (h + 3) * b := by
    dsimp only [s]
    simp only [Nat.add_mul, Nat.one_mul]
    omega
  apply Nat.le_of_mul_le_mul_right (c := d ^ s) _ (Nat.pow_pos hd)
  calc
    d ^ ((h + 1) * b + a) * d ^ s = (d ^ (h + 3)) ^ b := by rw [← pow_add, hs, pow_mul]
    _ ≤ (A * n * e) ^ b := Nat.pow_le_pow_left hp b
    _ = (A ^ b * n ^ b) * e ^ b := by simp only [mul_pow]
    _ ≤ (A ^ b * n ^ b) * (C * (K * d) ^ s) :=
      Nat.mul_le_mul_left _ (he.trans (Nat.mul_le_mul_left C (Nat.pow_le_pow_left hm s)))
    _ = (A ^ b * C * K ^ s * n ^ b) * d ^ s := by
      simp only [mul_pow, mul_assoc, mul_comm, mul_left_comm]

end Erdos571.Parameters
