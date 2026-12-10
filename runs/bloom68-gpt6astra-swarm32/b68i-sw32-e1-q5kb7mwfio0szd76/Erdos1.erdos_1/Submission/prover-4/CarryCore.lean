import FormalConjecturesUtil

/-! Recursive binary codes with a controlled modular successor. -/

namespace Erdos1.Carry

open Finset

variable {I : Type*} [Fintype I]

def value (w : I → ℕ) (x : I → Bool) : ℕ := ∑ i, (x i).toNat * w i

def grade (x : I → Bool) : ℕ := ∑ i, (x i).toNat

abbrev Next (I : Type*) := Option (Bool × I)

def left (x : Next I → Bool) : I → Bool := fun i => x (some (false, i))
def right (x : Next I → Bool) : I → Bool := fun i => x (some (true, i))

def nextWeight (w : I → ℕ) (q r : ℕ) : Next I → ℕ
  | none => q * (q + 2 * r)
  | some (false, i) => 2 * r * w i
  | some (true, i) => 2 * (q + r) * w i

lemma value_next (w : I → ℕ) (q r : ℕ) (x : Next I → Bool) :
    value (nextWeight w q r) x =
      2 * r * value w (left x) + (x none).toNat * (q * (q + 2 * r)) +
        2 * (q + r) * value w (right x) := by
  simp only [value, Fintype.sum_option, Fintype.sum_prod_type, Fintype.sum_bool,
    nextWeight, left, right]
  simp_rw [show ∀ b a k : ℕ, b * (k * a) = k * (b * a) from fun b a k => by ring]
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  ring

lemma grade_next (x : Next I → Bool) :
    grade x = grade (left x) + (x none).toNat + grade (right x) := by
  simp only [grade, Fintype.sum_option, Fintype.sum_prod_type, Fintype.sum_bool,
    left, right]
  omega

structure Certificate (I : Type*) [Fintype I] where
  q : ℕ
  r : ℕ
  q_pos : 0 < q
  r_pos : 0 < r
  q_odd : Odd q
  r_odd : Odd r
  length_eq : q + r = 2 ^ Fintype.card I
  weights : I → ℕ
  advance : (I → Bool) → (I → Bool)
  wrap : (I → Bool) → Bool
  injective_mod : Function.Injective (fun x => value weights x % (q + r))
  advance_value : ∀ x, value weights (advance x) + (q + r) * (wrap x).toNat =
    value weights x + q
  advance_grade : ∀ x, wrap x = false → grade (advance x) = grade x + 1

namespace Certificate

variable (C : Certificate I)

lemma coprime_r : Nat.Coprime C.r (C.q + C.r) := by
  rw [C.length_eq]
  exact (Nat.coprime_two_right.mpr C.r_odd).pow_right _

lemma total_pos : 0 < C.q + C.r := by have := C.q_pos; omega

lemma new_length :
    C.q * (C.q + 2 * C.r) + ((C.q + C.r)^2 + C.r^2) =
      2 ^ Fintype.card (Next I) := by
  rw [Fintype.card_option, Fintype.card_prod]
  simp only [Fintype.card_bool]
  rw [pow_add, mul_comm 2 (Fintype.card I), pow_mul]
  simp only [pow_one]
  rw [← C.length_eq]
  ring

lemma new_q_odd : Odd (C.q * (C.q + 2 * C.r)) :=
  C.q_odd.mul (C.q_odd.add_even (even_two_mul C.r))

lemma new_r_odd : Odd ((C.q + C.r)^2 + C.r^2) := by
  rcases C.q_odd with ⟨a, ha⟩
  rcases C.r_odd with ⟨b, hb⟩
  rw [ha, hb]
  use 2 * (a + b + 1)^2 + 2*b^2 + 2*b
  ring


def nextAdvance (x : Next I → Bool) : Next I → Bool
  | none => !(x none)
  | some (false, i) => if x none then C.advance (left x) i else left x i
  | some (true, i) => if x none && !(C.wrap (left x)) then C.advance (right x) i else right x i

def nextWrap (x : Next I → Bool) : Bool :=
  x none && (C.wrap (left x) || C.wrap (right x))

lemma left_nextAdvance (x : Next I → Bool) :
    left (C.nextAdvance x) = if x none then C.advance (left x) else left x := by
  funext i
  simp only [left, nextAdvance]
  split <;> rfl

lemma right_nextAdvance (x : Next I → Bool) :
    right (C.nextAdvance x) =
      if x none && !(C.wrap (left x)) then C.advance (right x) else right x := by
  funext i
  simp only [right, nextAdvance]
  split <;> rfl

lemma nextAdvance_none (x : Next I → Bool) : C.nextAdvance x none = !(x none) := rfl

lemma next_advance_value (x : Next I → Bool) :
    value (nextWeight C.weights C.q C.r) (C.nextAdvance x) +
      (C.q * (C.q + 2 * C.r) + ((C.q + C.r)^2 + C.r^2)) *
        (C.nextWrap x).toNat =
      value (nextWeight C.weights C.q C.r) x + C.q * (C.q + 2 * C.r) := by
  rw [value_next, value_next, C.left_nextAdvance, C.right_nextAdvance, C.nextAdvance_none]
  have hs := C.advance_value (left x)
  have ht := C.advance_value (right x)
  cases hc : x none <;> cases hl : C.wrap (left x) <;> cases hr : C.wrap (right x) <;>
    simp [nextWrap, hc, hl, hr] at hs ht ⊢
  all_goals first
    | (solve | ring)
    | (solve | linear_combination (2 * C.r) * hs + (2 * (C.q + C.r)) * ht)
    | (solve | linear_combination (2 * C.r) * hs)

lemma next_advance_grade (x : Next I → Bool) (hx : C.nextWrap x = false) :
    grade (C.nextAdvance x) = grade x + 1 := by
  rw [grade_next, grade_next, C.left_nextAdvance, C.right_nextAdvance, C.nextAdvance_none]
  cases hc : x none <;> cases hl : C.wrap (left x) <;> cases hr : C.wrap (right x) <;>
    simp [nextWrap, hc, hl, hr] at hx ⊢
  all_goals first
    | omega
    | (have hs := C.advance_grade (left x) hl
       have ht := C.advance_grade (right x) hr
       omega)


lemma next_injective_mod : Function.Injective (fun x : Next I → Bool =>
    value (nextWeight C.weights C.q C.r) x %
      (C.q * (C.q + 2 * C.r) + ((C.q + C.r)^2 + C.r^2))) := by
  intro x y h
  change Nat.ModEq _ _ _ at h
  have hL : C.q * (C.q + 2 * C.r) + ((C.q + C.r)^2 + C.r^2) =
      2 * (C.q + C.r)^2 := by ring
  rw [hL] at h
  have hodd : (C.q * (C.q + 2 * C.r)) % 2 = 1 := Nat.odd_iff.mp C.new_q_odd
  have hb : x none = y none := by
    have ht := h.of_dvd (show 2 ∣ 2 * (C.q + C.r)^2 from dvd_mul_right _ _)
    rw [value_next, value_next] at ht
    cases hx : x none <;> cases hy : y none <;>
      simp [Nat.ModEq, Nat.add_mod, Nat.mul_mod, hodd, hx, hy] at ht ⊢
  let u (z : Next I → Bool) := C.r * value C.weights (left z) +
    (C.q + C.r) * value C.weights (right z)
  have hh : Nat.ModEq (2 * (C.q + C.r)^2)
      ((x none).toNat * (C.q * (C.q + 2 * C.r)) + 2 * u x)
      ((x none).toNat * (C.q * (C.q + 2 * C.r)) + 2 * u y) := by
    convert h using 1 <;> rw [value_next] <;> dsimp [u] <;> rw [hb] <;> ring
  have hu : Nat.ModEq ((C.q + C.r)^2) (u x) (u y) :=
    Nat.ModEq.mul_left_cancel' (by decide : (2 : ℕ) ≠ 0)
      (Nat.ModEq.add_left_cancel' _ hh)
  have hlm : Nat.ModEq (C.q + C.r)
      (C.r * value C.weights (left x)) (C.r * value C.weights (left y)) := by
    have ht := hu.of_dvd (dvd_pow_self (C.q + C.r) (by decide : 2 ≠ 0))
    simpa [u, Nat.ModEq, Nat.add_mod, Nat.mul_mod] using ht
  have hl : left x = left y := C.injective_mod
    (Nat.ModEq.cancel_left_of_coprime C.coprime_r.symm hlm)
  dsimp [u] at hu
  rw [hl] at hu
  have hrm := Nat.ModEq.add_left_cancel' (C.r * value C.weights (left y)) hu
  have hr : right x = right y := C.injective_mod
    (Nat.ModEq.mul_left_cancel' (ne_of_gt C.total_pos)
      (by simpa [pow_two] using hrm))
  funext i
  cases i with
  | none => exact hb
  | some p =>
    rcases p with ⟨b, i⟩
    cases b
    · exact congrFun hl i
    · exact congrFun hr i

noncomputable def next : Certificate (Next I) where
  q := C.q * (C.q + 2 * C.r)
  r := (C.q + C.r)^2 + C.r^2
  q_pos := by have := C.q_pos; have := C.r_pos; positivity
  r_pos := by have := C.q_pos; have := C.r_pos; positivity
  q_odd := C.new_q_odd
  r_odd := C.new_r_odd
  length_eq := C.new_length
  weights := nextWeight C.weights C.q C.r
  advance := C.nextAdvance
  wrap := C.nextWrap
  injective_mod := C.next_injective_mod
  advance_value := C.next_advance_value
  advance_grade := C.next_advance_grade

end Certificate


noncomputable def base : Certificate Unit where
  q := 1
  r := 1
  q_pos := by decide
  r_pos := by decide
  q_odd := by decide
  r_odd := by decide
  length_eq := by simp
  weights := fun _ => 1
  advance := fun x _ => !(x ())
  wrap := fun x => x ()
  injective_mod := by
    intro x y h
    funext i
    cases i
    cases hx : x () <;> cases hy : y () <;> simp [value, hx, hy] at h ⊢
  advance_value := by
    intro x
    cases hx : x () <;> simp [value, hx]
  advance_grade := by
    intro x hx
    simp [grade, hx]

lemma growth_step {h q r : ℕ} (hq : 0 < q) (hr : 0 < r)
    (hh : h * q ≤ 2 * (q + r)) :
    (h + 1) * (q * (q + 2 * r)) ≤
      2 * (q * (q + 2 * r) + ((q + r)^2 + r^2)) := by
  have hprod := Nat.mul_le_mul_right (q + 2*r) hh
  nlinarith

/-- The modulus-to-cube-size ratio can be made arbitrarily small. -/
theorem certificates (h : ℕ) :
    ∃ (I : Type) (_ : Fintype I), ∃ C : Certificate I,
      0 < Fintype.card I ∧ h * C.q ≤ 2 * (C.q + C.r) := by
  induction h with
  | zero =>
    refine ⟨Unit, inferInstance, base, ?_, ?_⟩
    · simp
    · simp
  | succ h ih =>
    rcases ih with ⟨I, fi, C, hcard, hbound⟩
    letI : Fintype I := fi
    refine ⟨Next I, inferInstance, C.next, ?_, ?_⟩
    · simp only [Next, Fintype.card_option, Fintype.card_prod, Fintype.card_bool]
      omega
    · exact growth_step C.q_pos C.r_pos hbound

#print axioms Erdos1.Carry.certificates

end Erdos1.Carry
