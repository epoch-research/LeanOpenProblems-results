import Submission.Proof66.Work66.Base
/-! Mixed-radix digit equations for integer addition and their converse. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

open Finset
namespace E66.RadixSum
/-- Overflow from adding the `d`-digits of `a` and `b`, with an incoming bit `e`. -/
def overflow (d a b e : ℕ) := (a % d + b % d + e) / d

theorem digit_decomp (d a b e : ℕ) : a+b+e = (a%d + b%d+e)+d*(a/d+b/d) := by
  calc _ = (a%d+d*(a/d))+(b%d+d*(b/d))+e := by rw [Nat.mod_add_div,Nat.mod_add_div]
       _ = _ := by ring
theorem digit_lo (d a b e : ℕ) : (a+b+e)%d = (a%d + b%d + e)%d := by
  rw [digit_decomp d a b e, Nat.add_mul_mod_self_left]
theorem digit_hi {d : ℕ} (hd : 0<d) (a b e : ℕ) :
    (a+b+e)/d = a/d+b/d+overflow d a b e := by
  rw [digit_decomp d a b e, Nat.add_mul_div_left _ _ hd, add_comm]; rfl
theorem over_le_one {d e : ℕ} (hd : 0<d) (he : e ≤ 1) (a b : ℕ) : overflow d a b e ≤ 1 := by
  have ha := Nat.mod_lt a hd; have hb := Nat.mod_lt b hd
  have hh : (a%d+b%d+e)/d < 2 := (Nat.div_lt_iff_lt_mul hd).2 (by omega)
  exact Nat.le_of_lt_succ hh

theorem digit_balance (d a b e : ℕ) :
    a%d + b%d + e = (a+b+e)%d + d*overflow d a b e := by
  rw [digit_lo]; exact (Nat.mod_add_div ..).symm

theorem mod_eq_shift {d a e c : ℕ} (hd : e ≤ d) (hc : c < d) :
    (a+e)%d=c ↔ a%d = E66.Slot.shift d e c := by
  have h : c+d-e+e=c+d := Nat.sub_add_cancel (by omega)
  have h₂ : c+d ≡ c [MOD d] := Nat.add_modulus_modEq_iff.mpr Nat.ModEq.rfl
  constructor
  · intro hh
    apply Nat.ModEq.add_right_cancel' e
    change _ % d = _ % d
    rw [h, Nat.add_mod_right, Nat.mod_eq_of_lt hc]; exact hh
  · intro hh
    have h₁ := Nat.ModEq.add_right e (show a ≡ c+d-e [MOD d] from hh)
    rw [h] at h₁
    exact (show (a+e)%d=c%d from h₁.trans h₂).trans (Nat.mod_eq_of_lt hc)
end E66.RadixSum

namespace E66.Slot
variable (l : Slot)
/-- The slot word built from horizontal coordinate, guard, vertical coordinate and guard. -/
def word (x g y h : ℕ) := x + l.p*(g+l.S*(y+l.p*h))

theorem word_lt {x g y h : ℕ} (hx : x<l.p) (hg : g<l.S) (hy : y<l.p) (hh : h<l.S) :
    l.word x g y h < l.size := by
  have h₁ : y+l.p*h < l.p*(h+1) := by rw [Nat.mul_add_one]; omega
  have h₂ : y+l.p*h < l.p*l.S := h₁.trans_le (Nat.mul_le_mul_left _ hh)
  have h₃ : g+l.S*(y+l.p*h)<l.S*(y+l.p*h+1) := by rw [Nat.mul_add_one]; omega
  have h₄ := h₃.trans_le (Nat.mul_le_mul_left _ h₂)
  have h₅ : x + l.p*(g+l.S*(y+l.p*h)) < l.p*(g+l.S*(y+l.p*h)+1) := by rw [Nat.mul_add_one]; omega
  exact (h₅.trans_le (Nat.mul_le_mul_left _ h₄)).trans_eq (by simp [size,Nat.mul_assoc])

@[simp] theorem x_word {x : ℕ} (g y h : ℕ) (hx : x < l.p) : l.x (l.word x g y h) = x := by
  simp [Slot.x,word,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hx]
@[simp] theorem gx_word {x g : ℕ} (y h : ℕ) (hx : x < l.p) (hg : g < l.S) : l.gx (l.word x g y h) = g := by
  have hp := Nat.zero_lt_one.trans l.hp
  simp [gx,word,Nat.add_mul_div_left _ _ hp,Nat.div_eq_of_lt hx,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hg]
@[simp] theorem y_word {x g y : ℕ} (h : ℕ) (hx : x < l.p) (hg : g < l.S) (hy : y < l.p) : l.y (l.word x g y h) = y := by
  have hp := Nat.zero_lt_one.trans l.hp; have hs := Nat.zero_lt_one.trans l.hS
  simp [Slot.y,word,Nat.add_mul_div_left _ _ hp,Nat.div_eq_of_lt hx,Nat.add_mul_div_left _ _ hs,Nat.div_eq_of_lt hg,Nat.mod_eq_of_lt hy]
@[simp] theorem gy_word {x g y h : ℕ} (hx : x < l.p) (hg : g < l.S) (hy : y < l.p) (hh : h < l.S) : l.gy (l.word x g y h) = h := by
  have hp := Nat.zero_lt_one.trans l.hp; have hs := Nat.zero_lt_one.trans l.hS
  simp [gy,word,Nat.add_mul_div_left _ _ hp,Nat.add_mul_div_left _ _ hs,Nat.div_eq_of_lt hx,Nat.div_eq_of_lt hg,Nat.div_eq_of_lt hy,Nat.mod_eq_of_lt hh]
end E66.Slot

namespace E66.Slot
variable (l : Slot)
theorem word_of_lt {z : ℕ} (hz : z<l.size) :
    l.word (l.x z) (l.gx z) (l.y z) (l.gy z) = z := by
  have hp := Nat.zero_lt_one.trans l.hp; have hs := Nat.zero_lt_one.trans l.hS
  have h₁ : z / l.p / l.S / l.p < l.S := by
    simpa [Nat.div_lt_iff_lt_mul hp, Nat.div_lt_iff_lt_mul hs,size,Nat.mul_comm,Nat.mul_assoc,Nat.mul_left_comm] using hz
  simp [word,x,y,gx,gy, Nat.mod_eq_of_lt h₁,Nat.mod_add_div]

theorem word_balance {x₁ g₁ y₁ h₁ x₂ g₂ y₂ h₂ x g y h e f a b c : ℕ}
    (hx : x₁+x₂+e=x+l.p*a) (hg : g₁+g₂+a=g+l.S*b)
    (hy : y₁+y₂+b=y+l.p*c) (hh : h₁+h₂+c=h+l.S*f) :
    l.word x₁ g₁ y₁ h₁ + l.word x₂ g₂ y₂ h₂ + e = l.word x g y h + l.size*f := by
  unfold word size
  linear_combination hx + l.p * hg + (l.p*l.S) * hy + (l.p*l.S*l.p) * hh

theorem slot_digits_balance {z₁ z₂ z e f : ℕ} (h₁ : z₁ < l.size) (h₂ : z₂ < l.size) (hz : z<l.size)
    (h : z₁+z₂+e=z+l.size*f) :
    ∃ dx ey dy : ℕ,
      l.x z₁+l.x z₂+e=l.x z+l.p*dx ∧ l.gx z₁+l.gx z₂+dx=l.gx z+l.S*ey ∧
      l.y z₁+l.y z₂+ey=l.y z+l.p*dy ∧ l.gy z₁+l.gy z₂+dy=l.gy z+l.S*f := by
  let ax := l.x z₁+l.x z₂+e
  let a := ax/l.p
  let ag := l.gx z₁+l.gx z₂+a
  let b := ag/l.S
  let ay := l.y z₁+l.y z₂+b
  let c := ay/l.p
  let ah := l.gy z₁+l.gy z₂+c
  let F := ah/l.S
  have hp := Nat.zero_lt_one.trans l.hp; have hs := Nat.zero_lt_one.trans l.hS
  have hx := Nat.mod_add_div ax l.p
  have hg := Nat.mod_add_div ag l.S
  have hy := Nat.mod_add_div ay l.p
  have hh := Nat.mod_add_div ah l.S
  obtain hv := l.word_balance hx.symm hg.symm hy.symm hh.symm
  rw [l.word_of_lt h₁,l.word_of_lt h₂,h] at hv
  have hl := l.word_lt (Nat.mod_lt ax hp) (Nat.mod_lt ag hs) (Nat.mod_lt ay hp) (Nat.mod_lt ah hs)
  have hsize := Nat.zero_lt_one.trans l.size_gt_one
  have hf := congrArg (·/l.size) hv
  simp only [Nat.add_mul_div_left _ _ hsize, Nat.div_eq_of_lt hz, Nat.div_eq_of_lt hl,zero_add] at hf
  change f = F at hf
  have hw := congrArg (·%l.size) hv
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hz, Nat.mod_eq_of_lt hl] at hw
  refine ⟨a,b,c, ?_, ?_, ?_, ?_⟩
  · rw [hw]; rw [l.x_word _ _ _ (Nat.mod_lt ax hp)]; exact hx.symm
  · rw [hw]; rw [l.gx_word _ _ (Nat.mod_lt ax hp) (Nat.mod_lt ag hs)]; exact hg.symm
  · rw [hw]; rw [l.y_word _ (Nat.mod_lt ax hp) (Nat.mod_lt ag hs) (Nat.mod_lt ay hp)]; exact hy.symm
  · rw [hw]; rw [l.gy_word (Nat.mod_lt ax hp) (Nat.mod_lt ag hs) (Nat.mod_lt ay hp) (Nat.mod_lt ah hs),hf]; exact hh.symm
end E66.Slot
