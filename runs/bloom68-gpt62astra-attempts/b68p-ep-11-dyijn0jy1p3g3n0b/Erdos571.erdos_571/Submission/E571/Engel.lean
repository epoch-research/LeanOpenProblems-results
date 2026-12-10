import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Finite greedy digits on a fixed denominator

`digits β hβ` is computed by natural-number ceiling division. The recursive
call keeps the denominator, and its numerator decreases strictly. `Greedy`
certifies the arithmetic without reference to this implementation, using the
two inequalities characterizing a ceiling. The *strict* one is used on cuts.
-/

namespace Erdos571.Upper.Engel

abbrev Digit := {s : ℕ // 2 ≤ s}

def step (R : ℚ) (s : Digit) : ℚ := s.val * R - 1

/-- Completed run in chronological order; there is no digit at remainder zero. -/
inductive Greedy : ℚ → List Digit → Prop
  | nil : Greedy 0 []
  | cons {R : ℚ} {s : Digit} {ds : List Digit} (pos : 0 < R)
      (below : (s.val - 1 : ℚ) * R < 1) (above : 1 ≤ (s.val : ℚ) * R)
      (tail : Greedy (step R s) ds) : Greedy R (s :: ds)

/-- `m/d ↦ (m*s-d)/d` with `s = ⌈d/m⌉`. The type records successful termination
at remainder zero, not merely a list of plausible digits. -/
def expandNat (d m : ℕ) (hm : m < d) : {ds : List Digit // Greedy ((m : ℚ) / d) ds} := by
  by_cases hz : m = 0
  · subst m; exact ⟨[], by simpa using Greedy.nil⟩
  have hmpos : 0 < m := Nat.pos_of_ne_zero hz
  let s := d ⌈/⌉ m
  have hhi : d ≤ m * s := (ceilDiv_le_iff_le_mul hmpos).1 (le_refl s)
  have hs : 2 ≤ s := by
    by_contra! hs
    have h := (ceilDiv_le_iff_le_mul hmpos).1 (show s ≤ 1 by omega)
    omega
  have hlo : m * (s - 1) < d := by
    by_contra! h
    have h' : s ≤ s - 1 := (ceilDiv_le_iff_le_mul hmpos).2 h
    omega
  have hsum : m * (s - 1) + m = m * s := by
    rw [← Nat.mul_succ, show (s - 1).succ = s by omega]
  have hdec : m * s - d < m := by omega
  let rest := expandNat d (m * s - d) (hdec.trans hm)
  have hd : (0 : ℚ) < d := by exact_mod_cast hmpos.trans hm
  have hqlo : (m : ℚ) * ((s - 1 : ℕ) : ℚ) < d := by exact_mod_cast hlo
  rw [Nat.cast_sub (by omega), Nat.cast_one] at hqlo
  have hqhi : (d : ℚ) ≤ m * (s : ℚ) := by exact_mod_cast hhi
  refine ⟨⟨s, hs⟩ :: rest.val, .cons (div_pos (by exact_mod_cast hmpos) hd) ?_ ?_ ?_⟩
  · rw [← mul_div_assoc, div_lt_one hd]; linarith only [hqlo]
  · rw [← mul_div_assoc, one_le_div hd]; linarith only [hqhi]
  · have he : step ((m : ℚ) / d) ⟨s,hs⟩ = ((m * s - d : ℕ) : ℚ) / d := by
      rw [Nat.cast_sub hhi, Nat.cast_mul, step]; field_simp
    rw [he]; exact rest.prop
termination_by m

/-- The natural numerator and positive denominator used for a rational remainder. -/
theorem num_toNat_div_den {R : ℚ} (hR : 0 ≤ R) : (R.num.toNat : ℚ) / R.den = R := by
  rw [← Int.cast_natCast, Int.toNat_of_nonneg (Rat.num_nonneg.mpr hR), Rat.num_div_den]

def expand (R : ℚ) (h₀ : 0 ≤ R) (h₁ : R < 1) : {ds : List Digit // Greedy R ds} := by
  have he := num_toNat_div_den h₀
  have hm : R.num.toNat < R.den := by
    have h := (div_lt_one (show (0 : ℚ) < R.den by exact_mod_cast R.pos)).1 (he.trans_lt h₁)
    exact_mod_cast h
  let ds := expandNat R.den R.num.toNat hm
  exact ⟨ds.val, (congrArg (fun q => Greedy q ds.val) he).mp ds.prop⟩

/-- Integer part of the reciprocal (bond length). -/
def k (β : ℚ) : ℕ := ⌊1 / β⌋₊

def start (β : ℚ) : ℚ := 1 / β - k β

theorem two_le_k {β : ℚ} (hβ : 0 < β) (hb : β ≤ 1/2) : 2 ≤ k β := by
  apply Nat.le_floor
  apply (le_div_iff₀ hβ).2
  norm_num at *
  linarith

theorem start_nonneg {β : ℚ} (hβ : 0 < β) : 0 ≤ start β :=
  sub_nonneg.mpr (Nat.floor_le (one_div_nonneg.mpr hβ.le))

theorem start_lt_one (β : ℚ) : start β < 1 := by
  unfold start k
  linarith only [Nat.lt_floor_add_one (1 / β)]

def digits (β : ℚ) (hβ : 0 < β) : List Digit := (expand (start β) (start_nonneg hβ) (start_lt_one β)).val

theorem digits_greedy (β : ℚ) (hβ : 0 < β) : Greedy (start β) (digits β hβ) :=
  (expand (start β) (start_nonneg hβ) (start_lt_one β)).prop

theorem Greedy.nonneg {R ds} (h : Greedy R ds) : 0 ≤ R := by cases h with
  | nil => rfl
  | cons h _ _ _ => exact h.le

theorem Greedy.head_pos {R s ds} (h : Greedy R (s :: ds)) : 0 < R := by cases h; assumption

theorem Greedy.digit_eq_ceil {R s ds} (h : Greedy R (s :: ds)) : s.val = ⌈1 / R⌉₊ := by
  cases h with
  | cons hr hlo hhi _ =>
    have hs := s.prop
    apply Eq.symm; apply (Nat.ceil_eq_iff (by omega)).2
    rw [lt_div_iff₀ hr, div_le_iff₀ hr, Nat.cast_sub (by omega), Nat.cast_one]
    exact ⟨hlo,hhi⟩

theorem Greedy.step_lt {R s ds} (h : Greedy R (s :: ds)) : step R s < R := by
  cases h with | cons _ hlo _ _ => unfold step; linarith only [hlo]

theorem Greedy.nondecreasing {R ds} (h : Greedy R ds) : ds.IsChain (· ≤ ·) := by
  induction h with
  | nil => simp
  | @cons R s ds hp hlo hhi tail ih =>
    cases ds with
    | nil => simp
    | cons t ts =>
      have hd := Greedy.cons hp hlo hhi tail
      refine List.isChain_cons_cons.mpr ⟨?_, ih⟩
      change s.val ≤ t.val
      rw [hd.digit_eq_ceil, tail.digit_eq_ceil]
      exact Nat.ceil_mono (one_div_le_one_div_of_le tail.head_pos hd.step_lt.le)

theorem Greedy.eq_nil_iff {R ds} (h : Greedy R ds) : ds = [] ↔ R = 0 := by
  cases h with
  | nil => simp
  | cons hp _ _ _ => simp [hp.ne']

@[simp] theorem digits_eq_nil_iff (β : ℚ) (hβ : 0 < β) : digits β hβ = [] ↔ start β = 0 :=
  (digits_greedy β hβ).eq_nil_iff

/-- Residual after a prefix (as opposed to the fractional part of a rounded approximation). -/
def remainder (R : ℚ) (ds : List Digit) : ℚ := ds.foldl step R

@[simp] theorem remainder_nil (R : ℚ) : remainder R [] = R := rfl
@[simp] theorem remainder_cons (R : ℚ) (s : Digit) (ds : List Digit) :
    remainder R (s :: ds) = remainder (step R s) ds := rfl

theorem Greedy.finish {R ds} (h : Greedy R ds) : remainder R ds = 0 := by
  induction h <;> simp_all

theorem Greedy.drop {R ds} (h : Greedy R ds) (n : ℕ) :
    Greedy (remainder R (ds.take n)) (ds.drop n) := by
  induction h generalizing n with
  | nil => simp [Greedy.nil]
  | cons hp hlo hhi tail ih => cases n with
    | zero => exact .cons hp hlo hhi tail
    | succ n => exact ih n

theorem Greedy.prefix_bounds {R ds} (h : Greedy R ds) (n : ℕ) :
    0 ≤ remainder R (ds.take n) ∧ remainder R (ds.take n) ≤ R := by
  refine ⟨(h.drop n).nonneg, ?_⟩
  induction h generalizing n with
  | nil => simp
  | cons hp hlo hhi tail ih => cases n with
    | zero => rfl
    | succ n => exact (ih n).trans (Greedy.cons hp hlo hhi tail).step_lt.le

/-- `1/s₁ + 1/(s₁ s₂) + ...`, parenthesized so that each cons is one division. -/
def value : List Digit → ℚ
  | [] => 0
  | s :: ds => (1 + value ds) / s.val

theorem Greedy.value_eq {R ds} (h : Greedy R ds) : value ds = R := by
  induction h with
  | nil => rfl
  | @cons R s ds _ _ _ _ ih =>
    have hs := s.prop
    have hp : 0 < (s.val : ℚ) := by exact_mod_cast (show 0 < s.val by omega)
    rw [value, ih, div_eq_iff hp.ne', step]; ring

theorem reciprocal_expansion (β : ℚ) (hβ : 0 < β) : 1 / β = k β + value (digits β hβ) := by
  rw [(digits_greedy β hβ).value_eq, start]; ring

/-- Normalization of the initial single bond at the *final* target ratio. -/
theorem start_identity {β : ℚ} (hβ : 0 < β) : 1 - β * k β = β * start β := by
  rw [start, mul_sub, mul_one_div_cancel hβ.ne']

/-- One prefix step of `P - β e = β R`. -/
theorem step_identity {β P e R : ℚ} (h : P - β * e = β * R) (s : Digit) :
    s.val * P - β * (s.val * e + 1) = β * step R s := by
  calc
    _ = s.val * (P - β * e) - β := by ring
    _ = _ := by rw [h, step]; ring

/-- The ceiling's strict inequality makes the change in excess on a hub side negative. -/
theorem Greedy.increment_neg {β P e R : ℚ} {s ds} (h : Greedy R (s :: ds))
    (hβ : 0 < β) (hi : P - β * e = β * R) :
    (s.val - 1 : ℚ) * (P - β * e) - β < 0 := by
  cases h with
  | cons _ hlo _ _ =>
    rw [hi]
    linarith only [mul_lt_mul_of_pos_left hlo hβ]

end Erdos571.Upper.Engel
