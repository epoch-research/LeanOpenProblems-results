import Submission.Carry
import FormalConjecturesUtil

/-! # An exact root sum for the ordinary carry kernel on shifted cells -/


namespace Erdos66.ShiftSmooth

open Finset

variable (p : ℕ) [NeZero p]

/-- The representative of `x` after a shift by `l * D`. -/
def shiftVal (D l : ℕ) (x : ZMod p) : ℕ := (x.val + l * D) % p

/-- Pack two shifted representatives as the low and high base-`p` digits. -/
def pack (D l m : ℕ) (z : ZMod p × ZMod p) : ℕ :=
  shiftVal p D l z.1 + p * shiftVal p D m z.2

/-- The set of packed digits of a shifted cell. -/
def cell (D l m : ℕ) (A : Finset (ZMod p × ZMod p)) : Finset ℕ :=
  A.image (pack p D l m)

/-- First operands whose unique additive partner for `(U,V)` belongs to `B`. -/
def roots {p : ℕ} (A B : Finset (ZMod p × ZMod p)) (U V : ZMod p) :
    Finset (ZMod p × ZMod p) :=
  A.filter (fun z => (U - z.1, V - z.2) ∈ B)

/-- Indicator of the side of the cutoff specified by the outgoing carry `e`. -/
def cut (D l w : ℕ) (e : Fin 2) (x : ZMod p) : ℝ :=
  if ((shiftVal p D l x < w) ↔ e = 0) then 1 else 0

/-- Exclusive threshold for a target digit `u` and an incoming carry `c`. -/
def cutoff (u : ℕ) (c : Fin 2) : ℕ := u + 1 - (c : ℕ)

lemma shiftVal_lt (D l : ℕ) (x : ZMod p) : shiftVal p D l x < p :=
  Nat.mod_lt _ (NeZero.pos p)

lemma natCast_shiftVal (D l : ℕ) (x : ZMod p) :
    (shiftVal p D l x : ZMod p) = x + ((l * D : ℕ) : ZMod p) := by
  simp only [shiftVal, ZMod.natCast_mod, Nat.cast_add, ZMod.natCast_zmod_val]

lemma shiftVal_injective (D l : ℕ) : Function.Injective (shiftVal p D l) := by
  intro x y h
  have h' := congrArg (fun n : ℕ => (n : ZMod p)) h
  simp only [natCast_shiftVal] at h'
  exact add_right_cancel h'

lemma pack_injective (D l m : ℕ) : Function.Injective (pack p D l m) := by
  have unpack (z : ZMod p × ZMod p) :
      pack p D l m z / p = shiftVal p D m z.2 ∧ pack p D l m z % p = shiftVal p D l z.1 :=
    (Nat.div_mod_unique (NeZero.pos p)).2 ⟨rfl, shiftVal_lt p D l z.1⟩
  intro z y h
  have hz := unpack z
  rw [h] at hz
  exact Prod.ext (shiftVal_injective p D l (hz.2.symm.trans (unpack y).2))
    (shiftVal_injective p D m (hz.1.symm.trans (unpack y).1))

omit [NeZero p] in
private lemma mod_eq_iff_of_lt_twice {t u : ℕ} (ht : t < 2 * p) (hu : u < p) :
    t % p = u ↔ t = u ∨ t = u + p := by
  constructor
  · by_cases h : t < p
    · rw [Nat.mod_eq_of_lt h]
      exact Or.inl
    · rw [Nat.mod_eq_sub_mod (Nat.le_of_not_gt h), Nat.mod_eq_of_lt (by omega : t - p < p)]
      omega
  · rintro (rfl | rfl) <;> simp [Nat.mod_eq_of_lt hu]

omit [NeZero p] in
/-- For two ordinary digits, congruence gives the two possible sums. The side of the
cutoff on which the first digit lies distinguishes them. -/
private lemma digit_eq_iff {a d u : ℕ} (ha : a < p) (hd : d < p) (hu : u < p) (c b : Fin 2) :
    a + d + (c : ℕ) = u + p * (b : ℕ) ↔
      (a + d + (c : ℕ)) % p = u ∧ ((a < cutoff u c) ↔ b = 0) := by
  have hc := c.isLt
  rw [mod_eq_iff_of_lt_twice p (by omega) hu]
  fin_cases b <;> simp [cutoff] <;> omega

/-- The digit equation in shifted coordinates fixes the second operand modulo `p`; the
remaining test is a cutoff on the first operand alone. -/
lemma shiftVal_add_iff (D l r : ℕ) {u : ℕ} (hu : u < p) (c b : Fin 2) (x y : ZMod p) :
    shiftVal p D l x + shiftVal p D r y + (c : ℕ) = u + p * (b : ℕ) ↔
      y = (u : ZMod p) - (c : ℕ) - (((l + r) * D : ℕ) : ZMod p) - x ∧
        ((shiftVal p D l x < cutoff u c) ↔ b = 0) := by
  rw [digit_eq_iff p (shiftVal_lt p D l x) (shiftVal_lt p D r y) hu c b]
  apply and_congr_left
  intro _
  calc
    _ ↔ ((shiftVal p D l x + shiftVal p D r y + (c : ℕ) : ℕ) : ZMod p) = (u : ZMod p) := by
      rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hu]
    _ ↔ _ := by
      simp only [Nat.cast_add, natCast_shiftVal, Nat.cast_mul, add_mul]
      constructor <;> intro h <;> linear_combination h

/-- Splitting a packed equation inserts the unique carry `t / p`, where `t` is the sum
of the two low digits and the incoming carry. -/
private lemma sum_carry_indicator (t h u v : ℕ) (ht : t < 2 * p) (hu : u < p) :
    (if t + p * h = u + p * v then (1 : ℝ) else 0) =
      ∑ b : Fin 2, if t = u + p * (b : ℕ) ∧ h + (b : ℕ) = v then 1 else 0 := by
  let q : Fin 2 := ⟨t / p, (Nat.div_lt_iff_lt_mul (NeZero.pos p)).2 ht⟩
  have hb (b : Fin 2) : (t = u + p * (b : ℕ) ∧ h + (b : ℕ) = v) ↔
      b = q ∧ t + p * h = u + p * v := by
    constructor
    · rintro ⟨hl, hh⟩
      have hq := (Nat.div_mod_unique (NeZero.pos p)).2 ⟨hl.symm, hu⟩
      exact ⟨Fin.ext hq.1.symm, by rw [hl, ← hh]; ring⟩
    · rintro ⟨rfl, heq⟩
      have hm := congrArg (· % p) heq
      have hd := congrArg (· / p) heq
      simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hu] at hm
      simp only [Nat.add_mul_div_left _ _ (NeZero.pos p), Nat.div_eq_of_lt hu, zero_add] at hd
      exact ⟨by rw [← hm]; exact (Nat.mod_add_div t p).symm, by simpa [q, add_comm] using hd⟩
  by_cases heq : t + p * h = u + p * v <;> simp [hb, heq]

/-- Resolve the contribution of a packed pair into a sum over its intermediate carry. -/
private lemma pack_indicator_eq (D l r m s : ℕ) {u v : ℕ} (hu : u < p) (hv : v < p)
    (c e : Fin 2) (z y : ZMod p × ZMod p) :
    (if pack p D l m z + pack p D r s y + (c : ℕ) = u + p * v + (p * p) * (e : ℕ)
      then (1 : ℝ) else 0) =
      ∑ b : Fin 2, if y = ((u : ZMod p) - (c : ℕ) - (((l + r) * D : ℕ) : ZMod p) - z.1,
        (v : ZMod p) - (b : ℕ) - (((m + s) * D : ℕ) : ZMod p) - z.2) then
          cut p D l (cutoff u c) b z.1 * cut p D m (cutoff v b) e z.2 else 0 := by
  have ht : shiftVal p D l z.1 + shiftVal p D r y.1 + (c : ℕ) < 2 * p := by
    have := shiftVal_lt p D l z.1
    have := shiftVal_lt p D r y.1
    have := c.isLt
    omega
  rw [show pack p D l m z + pack p D r s y + (c : ℕ) =
       (shiftVal p D l z.1 + shiftVal p D r y.1 + (c : ℕ)) +
         p * (shiftVal p D m z.2 + shiftVal p D s y.2) by unfold pack; ring,
      show u + p * v + (p * p) * (e : ℕ) = u + p * (v + p * (e : ℕ)) by ring,
      sum_carry_indicator p _ _ _ _ ht hu]
  refine sum_congr rfl fun b _ => ?_
  simp only [shiftVal_add_iff p D l r hu c b, shiftVal_add_iff p D m s hv b e]
  by_cases hl : (shiftVal p D l z.1 < cutoff u c) ↔ b = 0 <;>
    by_cases hh : (shiftVal p D m z.2 < cutoff v b) ↔ e = 0 <;>
    simp [cut, hl, hh, Prod.ext_iff]

/-- The ordinary kernel on two packed cells is an exact sum over the intermediate carry
and the first operands whose partners belong to `B`, with one cutoff test for each digit. -/
theorem kernel_cell_eq_sum_roots (D l r m s : ℕ) (A B : Finset (ZMod p × ZMod p))
    {u v : ℕ} (hu : u < p) (hv : v < p) (c e : Fin 2) :
    (Erdos66.Carry.kernel (p * p) (cell p D l m A) (cell p D r s B) (u + p * v) c e : ℝ) =
      ∑ b : Fin 2, ∑ z ∈ roots A B
        ((u : ZMod p) - (c : ℕ) - (((l + r) * D : ℕ) : ZMod p))
        ((v : ZMod p) - (b : ℕ) - (((m + s) * D : ℕ) : ZMod p)),
        cut p D l (cutoff u c) b z.1 * cut p D m (cutoff v b) e z.2 := by
  let U : ZMod p := (u : ZMod p) - (c : ℕ) - (((l + r) * D : ℕ) : ZMod p)
  let V (b : Fin 2) : ZMod p := (v : ZMod p) - (b : ℕ) - (((m + s) * D : ℕ) : ZMod p)
  let F (b : Fin 2) (z : ZMod p × ZMod p) : ℝ :=
    cut p D l (cutoff u c) b z.1 * cut p D m (cutoff v b) e z.2
  calc
    _ = ∑ z ∈ A, ∑ y ∈ B,
        if pack p D l m z + pack p D r s y + (c : ℕ) = u + p * v + (p * p) * (e : ℕ)
          then (1 : ℝ) else 0 := by
      simp only [Erdos66.Carry.kernel, cell, sum_image (pack_injective p D l m).injOn,
        sum_image (pack_injective p D r s).injOn, Nat.cast_sum, Nat.cast_ite,
        Nat.cast_one, Nat.cast_zero]
    _ = ∑ z ∈ A, ∑ y ∈ B, ∑ b : Fin 2, if y = (U - z.1, V b - z.2) then F b z else 0 := by
      exact sum_congr rfl fun z _ => sum_congr rfl fun y _ =>
        pack_indicator_eq p D l r m s hu hv c e z y
    _ = ∑ b : Fin 2, ∑ z ∈ A, ∑ y ∈ B, if y = (U - z.1, V b - z.2) then F b z else 0 := by
      simp_rw [sum_comm (s := B) (t := (univ : Finset (Fin 2)))]
      exact sum_comm
    _ = _ := by simp only [sum_ite_eq', roots, sum_filter, U, V, F]

end Erdos66.ShiftSmooth
