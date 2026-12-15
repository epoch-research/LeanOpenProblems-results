import Submission.Selection
import Submission.BSG

/-! Parameters for the inverse estimate and notation for its local lists. -/
noncomputable section
namespace Moat
open Finset
open scoped BigOperators Pointwise

/-- Amount of mass lost by capping a translation average. -/
def waste {b : ℕ} (c : ℕ) {i : SP} (f : Test i b) (v : F i → ℝ) : ℝ :=
  (∑ a, max (mix v f a - E c) 0) / i.p

variable {b : ℕ} {i : SP}

theorem waste_nn (c : ℕ) (f : Test i b) (v : F i → ℝ) : 0 ≤ waste c f v :=
  div_nonneg (sum_nonneg (fun _ _ ↦ le_max_right ..)) (Nat.cast_nonneg _)

theorem waste_le (c : ℕ) (f : Test i b) {v : F i → ℝ} (hv : ∀ a, 0 ≤ v a)
    (h1 : ∑ a, v a ≤ 1) : waste c f v ≤ 1 := by
  refine div_le_one_of_le₀ (le_trans (sum_le_sum ?_) (mix_mass hv h1 f)) (Nat.cast_nonneg _)
  exact fun _ _ ↦ max_le (sub_le_self _ (E_nonneg _)) (mix_nn hv f _)

theorem waste_mono (c : ℕ) (f : Test i b) {v v' : F i → ℝ} (hv : ∀ a, v a ≤ v' a) :
    waste c f v ≤ waste c f v' := by
  refine div_le_div_of_nonneg_right (sum_le_sum ?_) (Nat.cast_nonneg _)
  intro a _
  suffices mix v f a ≤ mix v' f a by gcongr
  exact sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_right (hv _) (f.lo _)

theorem waste_trim (c k : ℕ) (f : Test i b) {v : F i → ℝ} (hv : ∀ a, 0 ≤ v a) :
    waste c f v ≤ waste c f (trim k v) + heavy k v := by
  have hp := i.prime.pos
  have hp' : 0 < (i.p:ℝ) := Nat.cast_pos.mpr hp
  unfold waste
  rw [← mul_div_cancel_right₀ (heavy k v) hp'.ne', ← add_div]
  refine div_le_div_of_nonneg_right ?_ hp'.le
  have H : ∑ x, max (mix v f x - E c) 0 ≤
      ∑ x, (max (mix (trim k v) f x - E c) 0 + (mix v f x - mix (trim k v) f x)) := by
    apply sum_le_sum; intro a _
    have le' : mix (trim k v) f a ≤ mix v f a :=
      sum_le_sum fun _ _ ↦ mul_le_mul_of_nonneg_right (trim_le k hv _) (f.lo _)
    apply max_le
    · linarith [le_max_left (mix (trim k v) f a - E c) 0]
    · linarith [le_max_right (mix (trim k v) f a - E c) 0]
  rw [sum_add_distrib, sum_sub_distrib, mix_sum, mix_sum, ← sub_mul, ← trim_sum k v,
    add_sub_cancel_left] at H
  exact H.trans (add_le_add_right (mul_le_mul_of_nonneg_left f.mass (heavy_nn k hv)) _)

theorem waste_predict (l : ℕ) (z : Path) (M : Mask) (D : Pref) (t c : ℕ) (f : Test i b) :
    waste c f (predict l z M D i t) ≤ waste c f (freq (part l z M (D i) t) z i) := by
  let v := raw l z M (D i) i t
  let y := pos z i t
  have he (x : F i) : mix (predict l z M D i t) f x = mix v f (x + (-y)) := by
    unfold mix
    conv_rhs => rw [← shift_sum y (fun a ↦ v a * f (a+(x + -y)))]
    apply sum_congr rfl; intro a _
    rw [show a + y + (x + -y) = a+x by abel]; rfl
  have eq : waste c f (predict l z M D i t) = waste c f v := by
    unfold waste; simp_rw [he]; rw [shift_sum (-y) (fun x ↦ max (mix v f x - E c) 0)]
  rw [eq]; exact waste_mono c f (raw_le l z M (D i) i t)

theorem crop_mean (c : ℕ) (f : Test i b) (v : F i → ℝ) (hv : ∀ a, 0 ≤ v a) (hv' : ∑ a, v a ≤ 1) :
    (crop c f v hv hv').mean = (∑ a, v a) * f.mean - waste c f v := by
  have h (x : ℝ) : min x (E c) = x - max (x - E c) 0 := by grind
  simp only [Test.mean, crop, waste, h, sum_sub_distrib, mix_sum, sub_div, mul_div_assoc]

namespace Inv

/-- A typical height reduction uses these scales. -/
structure Params (K j h b d : ℕ) : Prop extends Scale K j h where
  dh : 100*h ≤ d
  dlo : 500000000000*d ≤ b
  dhi : b ≤ 1000000000000*d
  bj : 1000*b ≤ 502*j

def slope (A : Finset (F i)) (m : ℕ) : Finset (F i) :=
  (A ×ˢ A).image (fun e ↦ e.1 + (m:F i)*e.2)

def fiber (A : Finset (F i)) (m : ℕ) (a : F i) :=
  A.filter (fun v ↦ a - (m:F i)*v ∈ A)

structure Short (b j d : ℕ) (A : Finset (F i)) : Prop where
  lo : E ((j:ℤ)-b-1000000000*d) ≤ (A.card:ℝ)
  hi : ((A+A).card:ℝ) ≤ E ((j:ℤ)-b+1000000000*d)
  hi3 : ((A+A+A).card:ℝ) ≤ E ((j:ℤ)-b+1000000000*d)

end Inv
end Moat
