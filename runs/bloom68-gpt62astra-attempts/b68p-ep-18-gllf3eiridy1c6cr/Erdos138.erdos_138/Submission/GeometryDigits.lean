import Submission.GeometryCarry

/-! # Base digits and lockstep on the progression chart -/

namespace VDW.DigitGeometry

/-- The fine coordinate associated to two adjacent quotient coordinates. -/
def digit (b x i : ℕ) : ℕ := x / b^i % b

private lemma split_digit (b x i : ℕ) : digit b x i + b * (x / b^(i+1)) = x / b^i := by
  simpa only [digit, pow_succ, ← Nat.div_div_eq_div_mul] using Nat.mod_add_div (x / b^i) b

private lemma digit_sub (b x i : ℕ) : (digit b x i : ℤ) =
    (x : ℤ) / ↑(b^i) - (b : ℤ) * ((x : ℤ) / ↑(b^(i+1))) := by
  have h := congrArg (fun z : ℕ ↦ (z : ℤ)) (split_digit b x i)
  simp only [Nat.cast_add, Nat.cast_mul, Int.natCast_ediv] at h
  omega

/-- Reconstruct the input from the top quotient and all digits below it. -/
private lemma reconstruct {b x y d : ℕ} (ht : x / b^d = y / b^d)
    (hd : ∀ i < d, digit b x i = digit b y i) : x = y := by
  induction d with
  | zero => simpa using ht
  | succ d ih =>
    apply ih _ (fun i hi ↦ hd i (by omega))
    calc
      x / b^d = digit b x d + b * (x / b^(d+1)) := (split_digit ..).symm
      _ = digit b y d + b * (y / b^(d+1)) := by rw [ht, hd d (by omega)]
      _ = y / b^d := split_digit ..

def digits (C n : ℕ) (x : Fin (N C n)) (i : Fin (D n)) : ℕ := digit (Base C n) x.val i.val

lemma digits_le {C n : ℕ} (hb : 0 < Base C n) (x : Fin (N C n)) (i : Fin (D n)) :
    digits C n x i ≤ Base C n := (Nat.mod_lt _ hb).le

lemma digits_injective (C n : ℕ) : Function.Injective (digits C n) := by
  intro x y he
  have htop : (Base C n)^(D n) = N C n := by
    unfold Base D N K
    rw [← pow_mul, ← pow_add]
  apply Fin.ext
  apply reconstruct (d := D n) (b := Base C n)
  · rw [htop, Nat.div_eq_of_lt x.isLt, Nat.div_eq_of_lt y.isLt]
  · intro i hi
    exact congrFun he ⟨i, hi⟩

lemma point_injective {C n : ℕ} (v : Row C n) : Function.Injective (point C n v) := by
  intro s t he
  apply Fin.ext
  apply Nat.eq_of_mul_eq_mul_right v.property.1
  apply Nat.add_left_cancel (n := v.val.1.val)
  exact congrArg Fin.val he

private lemma key_mod {C n : ℕ} {x y : Fin (N C n)} (he : key C n y = key C n x)
    (a : ℕ) (ha : a ≤ D n) :
    (y.val : ℤ) / ↑((Base C n)^a) % ↑(Q n) = (x.val : ℤ) / ↑((Base C n)^a) % ↑(Q n) := by
  have h := congrArg Fin.val (congrFun he ⟨a, by omega⟩)
  change y.val / (Base C n)^a % Q n = x.val / (Base C n)^a % Q n at h
  simpa only [Int.natCast_emod, Int.natCast_ediv] using congrArg (fun z : ℕ ↦ (z : ℤ)) h

private lemma point_shift {C n : ℕ} (v : Row C n) (s t : Fin (K n)) :
    ((point C n v s).val : ℤ) + ((t.val : ℤ) - s.val) * v.val.2.val = (point C n v t).val := by
  simp only [point, Nat.cast_add, Nat.cast_mul]
  ring

/-- For any two ordered collision pairs, possibly in different key fibers, the
cross-multiplied displacement identity holds for every digit. -/
lemma digits_lockstep {C n : ℕ} (hb : 0 < Base C n) (v : Row C n)
    {s t r j : Fin (K n)} (hst : s < t) (hrj : r < j)
    (h₁ : key C n (point C n v t) = key C n (point C n v s))
    (h₂ : key C n (point C n v j) = key C n (point C n v r)) (i : Fin (D n)) :
    ((t.val : ℤ) - s.val) * ((digits C n (point C n v j) i : ℤ) - digits C n (point C n v r) i) =
      ((j.val : ℤ) - r.val) * ((digits C n (point C n v t) i : ℤ) - digits C n (point C n v s) i) := by
  let Y (l : Fin (K n)) (a : ℕ) : ℤ := ((point C n v l).val : ℤ) / ↑((Base C n)^a)
  have quot_cross (a : ℕ) (ha : a ≤ D n) :
      ((t.val : ℤ) - s.val) * (Y j a - Y r a) = ((j.val : ℤ) - r.val) * (Y t a - Y s a) := by
    have hh : 0 < (j.val : ℤ) - r.val := by omega
    have hg : 0 < (t.val : ℤ) - s.val := by omega
    have hq : ((j.val : ℤ) - r.val) + ((t.val : ℤ) - s.val) ≤ (Q n : ℤ) := by
      unfold Q
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat]
      omega
    have he := lockstep (a := ((point C n v r).val : ℤ)) (b := ((point C n v s).val : ℤ))
      (d := (v.val.2.val : ℤ)) (m := (↑((Base C n)^a) : ℤ))
      (by exact_mod_cast pow_pos hb a) hh hg hq
      (by rw [point_shift]; exact key_mod h₂ a ha) (by rw [point_shift]; exact key_mod h₁ a ha)
    simpa only [gap, point_shift, Y] using he
  have hd (l : Fin (K n)) : (digits C n (point C n v l) i : ℤ) =
      Y l i.val - (Base C n : ℤ) * Y l (i.val+1) := digit_sub ..
  simp only [hd]
  linear_combination quot_cross i.val i.isLt.le - (Base C n : ℤ) * quot_cross (i.val+1) (by omega)

end VDW.DigitGeometry
