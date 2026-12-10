import FormalConjecturesUtil

/-! A fixed sign bank and a norm for two square-root adjunctions. -/

namespace Erdos104.Radical
noncomputable section
open SignType
variable {R L : Type*} [CommRing R] [CommRing L]

abbrev Root (u : R) := QuadraticAlgebra R u 0
abbrev Twin (u v : R) := Root (algebraMap R (Root u) v)

/-- The two coefficients and their quadratic norm. -/
def disc {u : R} (z : Root u) : R := z.re ^ 2 - u * z.im ^ 2

def bank1 {u : R} (z : Root u) : Fin 3 → R := ![z.re, z.im, disc z]

def bank {u v : R} (z : Twin u v) (i : Fin 3 × Fin 3) : R := bank1 (bank1 z i.1) i.2

def norm {u v : R} (z : Twin u v) : R := disc (disc z)

/-- Evaluate with any chosen root in a commutative target ring. -/
def evalRoot {u : R} (f : R →+* L) (r : L) (hr : r*r = f u) : Root u →+* L where
  toFun z := f z.re + f z.im * r
  map_zero' := by simp
  map_one' := by simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  map_add' z w := by simp; ring
  map_mul' z w := by simp [← hr]; ring

@[simp] theorem evalRoot_apply {u : R} (f : R →+* L) (r : L) (hr : r*r = f u) (z : Root u) :
    evalRoot f r hr z = f z.re + f z.im * r := rfl

@[simp] theorem evalRoot_base {u : R} (f : R →+* L) (r : L) (hr : r*r = f u) (a : R) :
    evalRoot f r hr (algebraMap R (Root u) a) = f a := by simp

def evalTwin {u v : R} (f : R →+* L) (r t : L) (hr : r*r = f u) (ht : t*t = f v) :
    Twin u v →+* L := evalRoot (evalRoot f r hr) t (by simpa using ht)

@[simp] theorem evalTwin_apply {u v : R} (f : R →+* L) (r t : L) (hr : r*r = f u) (ht : t*t = f v)
    (z : Twin u v) : evalTwin f r t hr ht z =
      (f z.re.re + f z.re.im*r) + (f z.im.re + f z.im.im*r)*t := rfl

theorem disc_eval {u : R} (f : R →+* L) (r : L) (hr : r*r = f u) (z : Root u) :
    f (disc z) = evalRoot f r hr z * evalRoot f (-r) (by simpa using hr) z := by
  simp [disc, ← hr]; ring

/-- The norm is exactly the product over the four signs, even if some roots coincide. -/
theorem normEval {u v : R} (f : R →+* L) (r t : L) (hr : r*r = f u) (ht : t*t = f v)
    (z : Twin u v) : f (norm z) =
      (evalTwin f r t hr ht z * evalTwin f r (-t) hr (by simpa using ht) z) *
      (evalTwin f (-r) t (by simpa using hr) ht z *
       evalTwin f (-r) (-t) (by simpa using hr) (by simpa using ht) z) := by
  rw [norm, disc_eval f r hr, disc_eval (evalRoot f r hr) t (by simpa using ht),
    disc_eval (evalRoot f (-r) (by simpa using hr)) t (by simpa using ht)]
  rfl

/-- Sign of a sum from operand signs and sign of their square difference. -/
def blend (a b n : SignType) := if a = 0 then b else if b = 0 ∨ b = a then a else n*a

theorem sign_add (a b : ℝ) : sign (a+b) = blend (sign a) (sign b) (sign (a^2-b^2)) := by
  rw [show a^2-b^2=(a+b)*(a-b) by ring, sign_mul]
  rcases lt_trichotomy a 0 with ha|rfl|ha <;> rcases lt_trichotomy b 0 with hb|rfl|hb
  all_goals simp [blend, *, add_neg, add_pos] <;>
    first | rfl | simp [show a-b<0 by linarith] | simp [show 0<a-b by linarith]

def decode1 (s : SignType) (q : Fin 3 → SignType) : SignType := blend (q 0) (q 1*s) (q 2)

def decode (s t : SignType) (q : Fin 3 × Fin 3 → SignType) : SignType :=
  decode1 t fun i => decode1 s fun j => q (i,j)

theorem sign_evalRoot {u : R} (f : R →+* ℝ) (r : ℝ) (hr : r*r = f u) (z : Root u) :
    sign (evalRoot f r hr z) = decode1 (sign r) (fun i => sign (f (bank1 z i))) := by
  rw [evalRoot_apply, sign_add, sign_mul]
  change blend _ _ _ = blend _ _ (sign (f (z.re^2 - u*z.im^2)))
  congr 2
  rw [map_sub, map_mul, map_pow, map_pow, ← hr]
  ring

theorem sign_evalTwin {u v : R} (f : R →+* ℝ) (r t : ℝ) (hr : r*r = f u) (ht : t*t = f v)
    (z : Twin u v) : sign (evalTwin f r t hr ht z) =
      decode (sign r) (sign t) (fun i => sign (f (bank z i))) := by
  unfold evalTwin
  rw [sign_evalRoot]
  simp only [sign_evalRoot, decode, bank]

end
end Erdos104.Radical
