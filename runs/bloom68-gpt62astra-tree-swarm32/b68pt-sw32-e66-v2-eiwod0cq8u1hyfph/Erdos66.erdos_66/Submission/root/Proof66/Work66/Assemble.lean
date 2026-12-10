import Submission.Proof66.Work66.Transport
import Submission.Proof66.Work66.Radix
/-! Reconstruction of a representation from a compatible list of slot words. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

open Finset
namespace E66.Layout
variable (L : Layout)

def buildLow (w : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => buildLow w k + L.M k * w k

theorem buildLow_lt {w : ℕ → ℕ} (hw : ∀ s, w s < (L.slot s).size) (i : ℕ) : L.buildLow w i < L.M i := by
  induction i with
  | zero => simp [buildLow,Nat.mod_one]
  | succ i ih =>
    rw [buildLow,L.M_succ]
    calc L.buildLow w i + L.M i*w i < L.M i*(w i+1) := by rw [Nat.mul_add_one]; omega
         _ ≤ _ := Nat.mul_le_mul_left _ (hw i)

theorem buildLow_mod {w : ℕ → ℕ} (hw : ∀ s, w s < (L.slot s).size) {s i : ℕ} (h : s ≤ i) :
    L.buildLow w i % L.M s = L.buildLow w s := by
  induction i, h using Nat.le_induction with
  | base => exact Nat.mod_eq_of_lt (L.buildLow_lt hw _)
  | succ i hi ih =>
    rw [buildLow,Nat.add_mod,ih, Nat.mod_eq_zero_of_dvd ((L.M_dvd_M hi).trans (dvd_mul_right ..)),add_zero]
    exact Nat.mod_eq_of_lt (L.buildLow_lt hw _)

theorem buildLow_dig (a i : ℕ) : L.buildLow (fun s => L.dig s a) i = a % L.M i := by
  induction i with
  | zero => simp [buildLow,Nat.mod_one]
  | succ i ih => rw [buildLow,ih,L.M_succ, Nat.mod_mul]; rfl

theorem buildLow_congr {w v : ℕ → ℕ} {i : ℕ} (h : ∀ s < i, w s=v s) : L.buildLow w i = L.buildLow v i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [buildLow,buildLow,ih (fun s hs => h s (by omega)),h i (by omega)]

def glueWords (w : ℕ → ℕ) (i a : ℕ) := L.buildLow w i + L.M i*(a/L.M i)

theorem glue_div {w : ℕ → ℕ} (hw : ∀ s, w s < (L.slot s).size) (i a : ℕ) :
    L.glueWords w i a /L.M i = a/L.M i := by
  simp [glueWords,Nat.add_mul_div_left _ _ (L.M_pos i), Nat.div_eq_of_lt (L.buildLow_lt hw i)]

theorem glue_mod {w : ℕ → ℕ} (hw : ∀ s, w s < (L.slot s).size) {s i : ℕ} (h : s ≤ i) (a : ℕ) :
    L.glueWords w i a % L.M s = L.buildLow w s := by
  rw [glueWords,Nat.add_mod, L.buildLow_mod hw h,
    Nat.mod_eq_zero_of_dvd ((L.M_dvd_M h).trans (dvd_mul_right ..)),add_zero,Nat.mod_eq_of_lt (L.buildLow_lt hw _)]

theorem dig_eq_mod_div (s a : ℕ) : L.dig s a = a%L.M (s+1)/L.M s := by
  rw [L.M_succ,Nat.mod_mul_right_div_self]; rfl

theorem glue_dig {w : ℕ → ℕ} (hw : ∀ s, w s < (L.slot s).size) {s i : ℕ} (h : s < i) (a : ℕ) :
    L.dig s (L.glueWords w i a) = w s := by
  rw [dig_eq_mod_div,L.glue_mod hw h,buildLow,Nat.add_mul_div_left _ _ (L.M_pos s),Nat.div_eq_of_lt (L.buildLow_lt hw s),zero_add]

theorem div_eq_above {i j a b : ℕ} (h : i ≤ j) (he : a/L.M i=b/L.M i) : a/L.M j=b/L.M j := by
  rw [←L.M_mul_span h, ←Nat.div_div_eq_div_mul, ←Nat.div_div_eq_div_mul,he]

theorem dig_eq_above {i j a b : ℕ} (h : i ≤ j) (he : a/L.M i=b/L.M i) : L.dig j a=L.dig j b := by
  simp only [dig,L.div_eq_above h he]

theorem dig_eq_below {i s a b : ℕ} (h : s < i) (he : a % L.M i=b % L.M i) : L.dig s a=L.dig s b := by
  rw [dig_eq_mod_div,dig_eq_mod_div,←Nat.mod_mod_of_dvd a (L.M_dvd_M h),he,Nat.mod_mod_of_dvd _ (L.M_dvd_M h)]

/-- Local word balances with a common carry sequence give a genuine integer representation. -/
theorem glue_add {A B : ℕ → ℕ} {i a b n' : ℕ}
    (hhigh : n'/L.M i = (a+b)/L.M i)
    (h : ∀ s < i, A s+B s+Radix.carry (L.M s) a b=L.dig s n'+(L.slot s).size*Radix.carry (L.M (s+1)) a b) :
    L.glueWords A i a + L.glueWords B i b = n' := by
  have hi : ∀ s ≤ i, L.buildLow A s + L.buildLow B s = n'%L.M s + L.M s * Radix.carry (L.M s) a b := by
    intro s; induction s with
    | zero => simp [buildLow,Radix.carry,Nat.mod_one]
    | succ s ih =>
      intro hs
      calc L.buildLow A (s+1) + L.buildLow B (s+1) =
             (L.buildLow A s+L.buildLow B s)+L.M s*(A s+B s) := by simp only [buildLow]; ring
           _ = n'%L.M s + L.M s*(A s+B s+Radix.carry (L.M s) a b) := by rw [ih (by omega)]; ring
           _ = _ := by rw [h s hs,L.M_succ,Nat.mod_mul]; simp only [dig]; ring
  have hQ := hhigh.trans (Radix.add_div (L.M_pos i) a b)
  unfold glueWords
  nlinarith only [Nat.mod_add_div n' (L.M i),congrArg (fun x => L.M i*x) hQ,hi i le_rfl]
end E66.Layout
