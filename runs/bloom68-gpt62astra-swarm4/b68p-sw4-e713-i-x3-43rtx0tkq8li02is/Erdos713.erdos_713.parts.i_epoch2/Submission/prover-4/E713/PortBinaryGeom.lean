import Mathlib
import Submission.E713.PortF

/-! # The binary affine incidence obstruction

The seven lines of the rectangle tester cannot be realized in characteristic two with
all eight hubs distinct, except when all seven lines coincide. We include the degenerate
case explicitly: a corner on the reference line forces every line to be the reference
line. Off that line we use coordinates `(x / z, 1 / z)`, where `z` is height above it.
In this chart the rows and columns have constant directions. The opposite diagonal
increments of a parallelogram coincide in characteristic two.
-/

namespace E713.Port

variable {Q : Type*} [Field Q]

/-- Incidence with an affine line in the coordinate chart of the polarity graph. -/
def BinaryInc (a l : Q × Q) : Prop := a.1 * l.1 = a.2 + l.2

theorem binaryInc_symm {a l : Q × Q} (h : BinaryInc a l) : BinaryInc l a := by
  simpa only [BinaryInc, mul_comm l.1, add_comm l.2] using h

/-- A point on a fixed nonvertical line is determined by its abscissa. -/
theorem binaryInc_eq_of_fst_eq {a b l : Q × Q} (ha : BinaryInc a l) (hb : BinaryInc b l)
    (h : a.1 = b.1) : a = b := by
  apply Prod.ext h
  apply add_right_cancel (b := l.2)
  rw [← ha, ← hb, h]

/-- Two distinct points determine at most one line (without assuming any joins exist). -/
theorem binaryInc_unique {a b s t : Q × Q} (hab : a ≠ b)
    (has : BinaryInc a s) (hbs : BinaryInc b s) (hat : BinaryInc a t) (hbt : BinaryInc b t) :
    s = t := by
  have hx : a.1 ≠ b.1 := fun e ↦ hab (binaryInc_eq_of_fst_eq has hbs e)
  have hr : (a.1 - b.1) * (s.1 - t.1) = 0 := by
    unfold BinaryInc at *
    linear_combination has - hbs - hat + hbt
  exact binaryInc_eq_of_fst_eq (binaryInc_symm has) (binaryInc_symm hat)
    (sub_eq_zero.mp ((mul_eq_zero.mp hr).resolve_left (sub_ne_zero.mpr hx)))

private def altitude (l a : Q × Q) : Q := a.2 + l.2 - a.1*l.1

private theorem altitude_ne {l a : Q × Q} (h : ¬BinaryInc a l) : altitude l a ≠ 0 :=
  fun h₀ ↦ h (sub_eq_zero.mp h₀).symm

/-- Sending the reference line to infinity sends every line through a reference point `d`
into a line with slope determined by `d`. -/
private theorem chart_direction {l r d a b : Q × Q} (hd : BinaryInc d l) (hd' : BinaryInc d r)
    (ha : BinaryInc a r) (hb : BinaryInc b r) (hna : altitude l a ≠ 0) (hnb : altitude l b ≠ 0) :
    a.1*(altitude l a)⁻¹ - b.1*(altitude l b)⁻¹ =
      d.1*((altitude l a)⁻¹ - (altitude l b)⁻¹) := by
  have factor {p : Q × Q} (hp : BinaryInc p r) : altitude l p = (p.1-d.1)*(r.1-l.1) := by
    unfold BinaryInc at hp hd hd'
    unfold altitude
    linear_combination -hp + hd' - hd
  have e : (a.1-d.1) / altitude l a = (b.1-d.1) / altitude l b := by
    apply (div_eq_div_iff hna hnb).2
    rw [factor ha, factor hb]
    ring
  rw [div_eq_mul_inv, div_eq_mul_inv] at e
  linear_combination e

/-- In the chart, distinct row and column directions give the parallelogram law.
Characteristic two makes the two diagonal increments equal rather than merely related. -/
private theorem binary_grid [CharP Q 2] {xa xb xc xd wa wb wc wd h v s t : Q}
    (hhv : h ≠ v) (hst : s ≠ t)
    (r₁ : xa - xb = h*(wa-wb)) (r₂ : xc - xd = h*(wc-wd))
    (c₁ : xa - xc = v*(wa-wc)) (c₂ : xb - xd = v*(wb-wd))
    (du : xa - xd = s*(wa-wd)) (dv : xb - xc = t*(wb-wc)) : wa = wd ∧ xa = xd := by
  have m : (h-v)*((wa+wd)-(wb+wc)) = 0 := by linear_combination -r₁ + r₂ + c₁ - c₂
  have w := (mul_eq_zero.mp m).resolve_left (sub_ne_zero.mpr hhv)
  have x : xa+xd = xb+xc := by linear_combination r₁ - r₂ + h*w
  have w' : wa-wd = wb-wc := by simpa only [CharTwo.sub_eq_add] using sub_eq_zero.mp w
  have x' : xa-xd = xb-xc := by simpa only [CharTwo.sub_eq_add] using x
  have n : (s-t)*(wa-wd) = 0 := by rw [sub_mul, ← du, w', ← dv, x', sub_self]
  have e := (mul_eq_zero.mp n).resolve_left (sub_ne_zero.mpr hst)
  exact ⟨sub_eq_zero.mp e, sub_eq_zero.mp (by simpa only [e, mul_zero] using du)⟩

/-- Non-Fano rectangle obstruction, including coincident lines. No finiteness or
injectivity assumption on the lines is needed. -/
theorem no_J_binary [CharP Q 2] (p : Hub → Q × Q) (r : Root → Q × Q)
    (hp : Function.Injective p) (hr : ¬∀ L, r L = r .l)
    (inc : ∀ h L, IsFlag h L → (p h).1*(r L).1 = (p h).2+(r L).2) : False := by
  let onL (h : Hub) : Prop := BinaryInc (p h) (r .l)
  have H : onL .H := inc _ _ (by decide)
  have V : onL .V := inc _ _ (by decide)
  have S : onL .S := inc _ _ (by decide)
  have T : onL .T := inc _ _ (by decide)
  have join (j k : Hub) (L : Root) (hne : j ≠ k) (hj : IsFlag j L) (hk : IsFlag k L)
      (ej : onL j) (ek : onL k) : r L = r .l :=
    binaryInc_unique (hp.ne hne) (inc _ _ hj) (inc _ _ hk) ej ek
  have place (j : Hub) (L : Root) (hj : IsFlag j L) (e : r L = r .l) : onL j :=
    show BinaryInc (p j) (r .l) from e ▸ (show BinaryInc (p j) (r L) from inc _ _ hj)
  have offA : ¬ onL .A := by
    intro k
    have r₁ := join .H .A .r1 (by decide) (by decide) (by decide) H k
    have c₁ := join .V .A .c1 (by decide) (by decide) (by decide) V k
    have B := place .B .r1 (by decide) r₁
    have C := place .C .c1 (by decide) c₁
    have r₂ := join .H .C .r2 (by decide) (by decide) (by decide) H C
    have c₂ := join .V .B .c2 (by decide) (by decide) (by decide) V B
    have u := join .S .A .u (by decide) (by decide) (by decide) S k
    have v := join .T .B .v (by decide) (by decide) (by decide) T B
    apply hr
    intro L
    cases L <;> first | rfl | assumption
  have offB : ¬ onL .B := fun k ↦ offA <| place .A .r1 (by decide) <|
    join .H .B .r1 (by decide) (by decide) (by decide) H k
  have offC : ¬ onL .C := fun k ↦ offA <| place .A .c1 (by decide) <|
    join .V .C .c1 (by decide) (by decide) (by decide) V k
  have offD : ¬ onL .D := fun k ↦ offC <| place .C .r2 (by decide) <|
    join .H .D .r2 (by decide) (by decide) (by decide) H k
  let w (j : Hub) := (altitude (r .l) (p j))⁻¹
  let x (j : Hub) := (p j).1 * w j
  have dir (d j k : Hub) (L : Root) (hd : onL d) (hj : ¬onL j) (hk : ¬onL k)
      (h₀ : IsFlag d L) (h₁ : IsFlag j L) (h₂ : IsFlag k L) :
      x j - x k = (p d).1*(w j-w k) :=
    chart_direction hd (inc _ _ h₀) (inc _ _ h₁) (inc _ _ h₂) (altitude_ne hj) (altitude_ne hk)
  have ne (j k : Hub) (hj : onL j) (hk : onL k) (e : j ≠ k) : (p j).1 ≠ (p k).1 :=
    fun eq ↦ e (hp (binaryInc_eq_of_fst_eq hj hk eq))
  obtain ⟨ew,ex⟩ := binary_grid (ne .H .V H V (by decide)) (ne .S .T S T (by decide))
    (dir .H .A .B .r1 H offA offB (by decide) (by decide) (by decide))
    (dir .H .C .D .r2 H offC offD (by decide) (by decide) (by decide))
    (dir .V .A .C .c1 V offA offC (by decide) (by decide) (by decide))
    (dir .V .B .D .c2 V offB offD (by decide) (by decide) (by decide))
    (dir .S .A .D .u S offA offD (by decide) (by decide) (by decide))
    (dir .T .B .C .v T offB offC (by decide) (by decide) (by decide))
  have ez : altitude (r .l) (p .A) = altitude (r .l) (p .D) := inv_inj.mp ew
  change (p .A).1 * w .A = (p .D).1 * w .D at ex
  rw [ew] at ex
  have e₁ := mul_right_cancel₀ (inv_ne_zero (altitude_ne offD)) ex
  have e₂ : (p .A).2 = (p .D).2 := by
    unfold altitude at ez
    rw [e₁] at ez
    exact add_right_cancel (sub_left_inj.mp ez)
  exact (show Hub.A ≠ .D by decide) (hp (Prod.ext e₁ e₂))

end E713.Port
