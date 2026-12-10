import FormalConjecturesUtil

/-!
# Horizontal phases of the common-lattice Gram model

The radial character is kept on the genuine integer `z.1 ^ 2 + z.2 ^ 2`.
After freezing an integer row and a residue class, only the two rotated
anisotropic residuals change the horizontal quadratic coefficient from the
radial difference. `gram_projected` and `single_projected` are the interfaces
for a residue-slice estimate. Any nonperiodic geometric window restricts the
summation set; it is *not* included in the periodic factors here.
-/

namespace E773.Model31Phase

noncomputable section

open scoped ComplexConjugate

/-- Positive, period-one character (the same definition as `E773.Weyl25.E`). -/
def E (t : ℝ) : ℂ := Complex.exp (Complex.I * ((2 * Real.pi * t : ℝ) : ℂ))

@[simp] theorem E_zero : E 0 = 1 := by simp [E]

@[simp] theorem norm_E (t : ℝ) : ‖E t‖ = 1 := Complex.norm_exp_I_mul_ofReal _

theorem E_add (t u : ℝ) : E (t + u) = E t * E u := by
  simp only [E, mul_add, Complex.ofReal_add, Complex.exp_add]

theorem conj_E (t : ℝ) : conj (E t) = E (-t) := by
  simp only [E, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal,
    mul_neg, Complex.ofReal_neg, neg_mul]

theorem E_sub (t u : ℝ) : E (t - u) = E t * conj (E u) := by
  rw [sub_eq_add_neg, E_add, conj_E]

/-- Integral multiples in the frequency are integer powers of the character. -/
theorem E_int_mul (k : ℤ) (t : ℝ) : E ((k : ℝ) * t) = E t ^ k := by
  rw [E, E, ← Complex.exp_int_mul]
  congr 1
  push_cast
  ring

@[simp] theorem E_int (k : ℤ) : E (k : ℝ) = 1 := by
  calc
    E (k : ℝ) = (Circle.exp (2 * Real.pi * k) : ℂ) := by rw [Circle.coe_exp, E, mul_comm]
    _ = 1 := by rw [Circle.exp_two_pi_mul_int, Circle.coe_one]

theorem E_add_int (t : ℝ) (k : ℤ) : E (t + k) = E t := by rw [E_add, E_int, mul_one]

/-- The torus character used by the integer-lattice model. -/
def char1 (t : AddCircle (1 : ℝ)) : ℂ := AddCircle.toCircle_addChar t

@[simp] theorem norm_char1 (t : AddCircle (1 : ℝ)) : ‖char1 t‖ = 1 := Circle.norm_coe _

theorem char1_add (t u : AddCircle (1 : ℝ)) : char1 (t + u) = char1 t * char1 u := by
  simp only [char1, AddChar.map_add_eq_mul, Circle.coe_mul]

@[simp] theorem char1_coe (t : ℝ) : char1 (t : AddCircle (1 : ℝ)) = E t := by
  change (AddCircle.toCircle (t : AddCircle (1 : ℝ)) : ℂ) = E t
  rw [AddCircle.toCircle_apply_mk, div_one, Circle.coe_exp, E, mul_comm]

theorem char1_zsmul_coe (k : ℤ) (t : ℝ) :
    char1 (k • (t : AddCircle (1 : ℝ))) = E ((k : ℝ) * t) := by
  rw [← AddCircle.coe_zsmul, zsmul_eq_mul, char1_coe]

section Periodic

variable {α β : Type*} {q d : ℤ} {χ : ℤ × ℤ → α}

/-- Constancy under integer multiples of the horizontal period. No restriction on `y`. -/
def XPeriodic (q : ℤ) (χ : ℤ × ℤ → α) : Prop :=
  ∀ y r n : ℤ, χ (r + q * n, y) = χ (r, y)

theorem XPeriodic.of_periodic (h : ∀ y : ℤ, Function.Periodic (fun x => χ (x, y)) q) :
    XPeriodic q χ := by
  intro y r n
  simpa only [Int.cast_id, mul_comm n q] using (h y).int_mul n r

theorem XPeriodic.of_modEq (h : ∀ y x r : ℤ, x ≡ r [ZMOD q] → χ (x, y) = χ (r, y)) :
    XPeriodic q χ := fun y r n => h y _ _ (Int.add_mul_emod_self_left r q n)

theorem XPeriodic.of_dvd (hχ : XPeriodic d χ) (hdq : d ∣ q) : XPeriodic q χ := by
  obtain ⟨k, rfl⟩ := hdq
  intro y r n
  simpa only [mul_assoc] using hχ y r (k * n)

theorem XPeriodic.comp (hχ : XPeriodic q χ) (f : α → β) : XPeriodic q (f ∘ χ) :=
  fun y r n => congrArg f (hχ y r n)

theorem XPeriodic.eq_of_dvd_sub (hχ : XPeriodic q χ) {x r : ℤ} (y : ℤ) (hx : q ∣ x - r) :
    χ (x, y) = χ (r, y) := by
  obtain ⟨n, hn⟩ := hx
  rw [show x = r + q * n by omega]
  exact hχ y r n

/-- Pullback along `(x,y) ↦ (x % q,y)`. In particular an arbitrary residue phase is allowed. -/
def residueX (q : ℤ) (φ : ℤ × ℤ → α) (z : ℤ × ℤ) : α := φ (z.1 % q, z.2)

theorem xPeriodic_residueX (q : ℤ) (φ : ℤ × ℤ → α) : XPeriodic q (residueX q φ) := by
  intro y r n
  simp only [residueX, Int.add_mul_emod_self_left]

end Periodic

/-- Real-lift data of one selected, rotated atom. In the notation `(α,c,β,γ)` for the
original torus pair, `theta` lifts its radial `c`, `g` is the residual of `α-c`,
and `b1,b2` are the two linear residuals. The fields `c,s` here are rotation entries. -/
structure Atom where
  theta : ℝ
  g : ℝ
  c : ℝ
  s : ℝ
  b1 : ℝ
  b2 : ℝ

def Atom.smooth (p : Atom) (x y : ℝ) : ℝ :=
  p.g * (p.c * x + p.s * y) ^ 2 + p.b1 * (p.c * x + p.s * y) + p.b2 * (-p.s * x + p.c * y)

def Atom.phase (p : Atom) (x y : ℝ) : ℝ := p.theta * (x ^ 2 + y ^ 2) + p.smooth x y

/-- Torus form before pulling the character of the rational residue out as a factor.
The real `theta` field of `p` is ignored here; the radial frequency is `rad`. -/
def Atom.torusValue (p : Atom) (rad : AddCircle (1 : ℝ)) (ρ : ℤ × ℤ → AddCircle (1 : ℝ))
    (z : ℤ × ℤ) : ℂ :=
  char1 ((z.1 ^ 2 + z.2 ^ 2) • rad + ρ z + (p.smooth z.1 z.2 : ℝ))

def Atom.value (p : Atom) (χ : ℤ × ℤ → ℂ) (z : ℤ × ℤ) : ℂ := χ z * E (p.phase z.1 z.2)

/-- Bridge for a torus `modelPhase`: `t` is the residue contribution, `rad` the
original (possibly minor) radial frequency, and only its real lift is needed. -/
theorem Atom.char1_phase (p : Atom) {rad : AddCircle (1 : ℝ)}
    (hlift : (p.theta : AddCircle (1 : ℝ)) = rad) (t : AddCircle (1 : ℝ)) (z : ℤ × ℤ) :
    char1 ((z.1 ^ 2 + z.2 ^ 2) • rad + t + (p.smooth z.1 z.2 : ℝ)) =
      char1 t * E (p.phase z.1 z.2) := by
  rw [← hlift, char1_add, char1_add, char1_coe, char1_zsmul_coe, Atom.phase, E_add]
  push_cast
  rw [mul_comm ((z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2)]
  ac_rfl

theorem Atom.torusValue_eq (p : Atom) {rad : AddCircle (1 : ℝ)}
    (hlift : (p.theta : AddCircle (1 : ℝ)) = rad) (ρ : ℤ × ℤ → AddCircle (1 : ℝ)) :
    p.torusValue rad ρ = p.value (char1 ∘ ρ) := funext fun z => p.char1_phase hlift (ρ z) z

/-- The signed linear and constant coefficients on the unreindexed horizontal row. -/
def Atom.rowLin (p : Atom) (y : ℝ) : ℝ := 2 * p.g * p.c * p.s * y + p.b1 * p.c - p.b2 * p.s

def Atom.rowConst (p : Atom) (y : ℝ) : ℝ :=
  (p.theta + p.g * p.s ^ 2) * y ^ 2 + (p.b1 * p.s + p.b2 * p.c) * y

theorem Atom.phase_row (p : Atom) (x y : ℝ) :
    p.phase x y = (p.theta + p.g * p.c ^ 2) * x ^ 2 + p.rowLin y * x + p.rowConst y := by
  unfold Atom.phase Atom.smooth Atom.rowLin Atom.rowConst
  ring

/-- Signed perturbation of the radial difference in a horizontal leading coefficient. -/
def xi (p p' : Atom) : ℝ := p.g * p.c ^ 2 - p'.g * p'.c ^ 2

theorem phase_sub_row (p p' : Atom) (x y : ℝ) :
    p.phase x y - p'.phase x y = (p.theta - p'.theta + xi p p') * x ^ 2 +
      (p.rowLin y - p'.rowLin y) * x + (p.rowConst y - p'.rowConst y) := by
  rw [p.phase_row, p'.phase_row, xi]
  ring

theorem Atom.abs_quad_le (p : Atom) (hc : |p.c| ≤ 1) : |p.g * p.c ^ 2| ≤ |p.g| := by
  rw [abs_mul, abs_sq]
  exact mul_le_of_le_one_right (abs_nonneg _) ((sq_le_one_iff_abs_le_one _).2 hc)

/-- Only the bounds on the two horizontal entries `c` are required, not even orthogonality. -/
theorem abs_xi_le (p p' : Atom) (hc : |p.c| ≤ 1) (hc' : |p'.c| ≤ 1) :
    |xi p p'| ≤ |p.g| + |p'.g| :=
  (abs_sub _ _).trans (add_le_add (p.abs_quad_le hc) (p'.abs_quad_le hc'))

def gram (p p' : Atom) (χ χ' : ℤ × ℤ → ℂ) (z : ℤ × ℤ) : ℂ := p.value χ z * conj (p'.value χ' z)

@[simp] theorem Atom.norm_value (p : Atom) (χ : ℤ × ℤ → ℂ) (z : ℤ × ℤ) :
    ‖p.value χ z‖ = ‖χ z‖ := by rw [Atom.value, norm_mul, norm_E, mul_one]

@[simp] theorem norm_gram (p p' : Atom) (χ χ' : ℤ × ℤ → ℂ) (z : ℤ × ℤ) :
    ‖gram p p' χ χ' z‖ = ‖χ z‖ * ‖χ' z‖ := by
  simp only [gram, norm_mul, Complex.norm_conj, Atom.norm_value]

theorem norm_gram_le_one (p p' : Atom) {χ χ' : ℤ × ℤ → ℂ} {z : ℤ × ℤ}
    (h : ‖χ z‖ ≤ 1) (h' : ‖χ' z‖ ≤ 1) : ‖gram p p' χ χ' z‖ ≤ 1 := by
  rw [norm_gram]
  exact mul_le_one₀ h (norm_nonneg _) h'

theorem gram_phase_sub (p p' : Atom) (χ χ' : ℤ × ℤ → ℂ) (z : ℤ × ℤ) :
    gram p p' χ χ' z = (χ z * conj (χ' z)) * E (p.phase z.1 z.2 - p'.phase z.1 z.2) := by
  rw [gram, Atom.value, Atom.value, map_mul, E_sub]
  ac_rfl

/-- Exact row/residue identity, valid for all integer steps, without a sign or size condition. -/
theorem gram_on_progression (p p' : Atom) {q : ℤ} {χ χ' : ℤ × ℤ → ℂ}
    (hχ : XPeriodic q χ) (hχ' : XPeriodic q χ') (y r n : ℤ) :
    gram p p' χ χ' (r + q * n, y) = (χ (r, y) * conj (χ' (r, y))) *
      E ((p.theta - p'.theta + xi p p') * ((r + q * n : ℤ) : ℝ) ^ 2 +
        (p.rowLin y - p'.rowLin y) * ((r + q * n : ℤ) : ℝ) + (p.rowConst y - p'.rowConst y)) := by
  rw [gram_phase_sub, hχ y r n, hχ' y r n, phase_sub_row]

/-- Horizontal row law in physical `x` (not the step variable `n`). -/
def Projected (q : ℤ) (H δ : ℝ) (F : ℤ × ℤ → ℂ) : Prop :=
  ∀ y r : ℤ, ∃ a b c : ℝ, ∃ w : ℂ, |a - H| ≤ δ ∧ ‖w‖ ≤ 1 ∧
    ∀ n : ℤ, F (r + q * n, y) =
      w * E (a * ((r + q * n : ℤ) : ℝ) ^ 2 + b * ((r + q * n : ℤ) : ℝ) + c)

/-- Parameterized Gram-pair version: for example, take `δ = 2*A/N²` when
both rotated residual quadratic coefficients are at most `A/N²` in absolute value. -/
theorem gram_projected (p p' : Atom) {q : ℤ} {χ χ' : ℤ × ℤ → ℂ} {δ : ℝ}
    (hχ : XPeriodic q χ) (hχ' : XPeriodic q χ')
    (h1 : ∀ z, ‖χ z‖ ≤ 1) (h1' : ∀ z, ‖χ' z‖ ≤ 1)
    (hc : |p.c| ≤ 1) (hc' : |p'.c| ≤ 1) (hg : |p.g| + |p'.g| ≤ δ) :
    Projected q (p.theta - p'.theta) δ (gram p p' χ χ') := by
  intro y r
  refine ⟨p.theta - p'.theta + xi p p', p.rowLin y - p'.rowLin y, p.rowConst y - p'.rowConst y,
    χ (r, y) * conj (χ' (r, y)), ?_, ?_, gram_on_progression p p' hχ hχ' y r⟩
  · rw [add_sub_cancel_left]
    exact (abs_xi_le p p' hc hc').trans hg
  · rw [norm_mul, Complex.norm_conj]
    exact mul_le_one₀ (h1 _) (norm_nonneg _) (h1' _)

/-- Singleton version for testing a mean: the distinguished coefficient is `p.theta`. -/
theorem single_projected (p : Atom) {q : ℤ} {χ : ℤ × ℤ → ℂ} {δ : ℝ}
    (hχ : XPeriodic q χ) (h1 : ∀ z, ‖χ z‖ ≤ 1) (hc : |p.c| ≤ 1) (hg : |p.g| ≤ δ) :
    Projected q p.theta δ (p.value χ) := by
  intro y r
  refine ⟨p.theta + p.g * p.c ^ 2, p.rowLin y, p.rowConst y, χ (r, y), ?_, h1 _, ?_⟩
  · rw [add_sub_cancel_left]
    exact (p.abs_quad_le hc).trans hg
  · intro n
    rw [Atom.value, hχ y r n, p.phase_row]

/-- Gram row law directly for the additive torus model, using *any* prescribed real
lift `H` of the radial **difference**. No rational approximation to either radial
frequency, and no global choice of compatible lifts of the atoms, is assumed. -/
theorem torus_gram_projected (p p' : Atom) {q : ℤ} {rad rad' : AddCircle (1 : ℝ)}
    {ρ ρ' : ℤ × ℤ → AddCircle (1 : ℝ)} {H δ : ℝ} (hH : (H : AddCircle (1 : ℝ)) = rad - rad')
    (hρ : XPeriodic q ρ) (hρ' : XPeriodic q ρ') (hc : |p.c| ≤ 1) (hc' : |p'.c| ≤ 1)
    (hg : |p.g| + |p'.g| ≤ δ) :
    Projected q H δ (fun z => p.torusValue rad ρ z * conj (p'.torusValue rad' ρ' z)) := by
  obtain ⟨t, ht⟩ := QuotientAddGroup.mk_surjective rad'
  let u := {p with theta := H + t}
  let v := {p' with theta := t}
  have hu : (u.theta : AddCircle (1 : ℝ)) = rad := by
    change ((H + t : ℝ) : AddCircle (1 : ℝ)) = rad
    rw [AddCircle.coe_add, hH, show (t : AddCircle (1 : ℝ)) = rad' from ht, sub_add_cancel]
  have hv : (v.theta : AddCircle (1 : ℝ)) = rad' := ht
  change Projected q H δ (fun z => u.torusValue rad ρ z * conj (v.torusValue rad' ρ' z))
  rw [u.torusValue_eq hu, v.torusValue_eq hv]
  change Projected q H δ (gram u v (char1 ∘ ρ) (char1 ∘ ρ'))
  simpa only [u, v, add_sub_cancel_right] using
    gram_projected u v (hρ.comp char1) (hρ'.comp char1)
      (fun z => (norm_char1 (ρ z)).le) (fun z => (norm_char1 (ρ' z)).le) hc hc' hg

/-- Singleton torus model at any chosen real lift of `rad`. -/
theorem torus_single_projected (p : Atom) {q : ℤ} {rad : AddCircle (1 : ℝ)}
    {ρ : ℤ × ℤ → AddCircle (1 : ℝ)} {H δ : ℝ} (hH : (H : AddCircle (1 : ℝ)) = rad)
    (hρ : XPeriodic q ρ) (hc : |p.c| ≤ 1) (hg : |p.g| ≤ δ) :
    Projected q H δ (p.torusValue rad ρ) := by
  let u := {p with theta := H}
  change Projected q u.theta δ (u.torusValue rad ρ)
  rw [u.torusValue_eq hH]
  exact single_projected u (hρ.comp char1) (fun z => (norm_char1 (ρ z)).le) hc hg

/-- Extract the same witnesses if the slicer uses congruence rather than a step index. -/
theorem Projected.on_residue {q : ℤ} {H δ : ℝ} {F : ℤ × ℤ → ℂ} (h : Projected q H δ F)
    (y r : ℤ) : ∃ a b c : ℝ, ∃ w : ℂ, |a - H| ≤ δ ∧ ‖w‖ ≤ 1 ∧
      ∀ x : ℤ, x ≡ r [ZMOD q] → F (x, y) = w * E (a * (x : ℝ) ^ 2 + b * x + c) := by
  obtain ⟨a, b, c, w, ha, hw, hf⟩ := h y r
  refine ⟨a, b, c, w, ha, hw, ?_⟩
  intro x hx
  obtain ⟨n, hn⟩ := Int.modEq_iff_dvd.mp hx.symm
  rw [show x = r + q * n by omega]
  exact hf n

/-- Normalized frequency-error form, e.g. with `scale = N²`. -/
theorem Projected.on_residue_scaled {q : ℤ} {H δ scale budget : ℝ} {F : ℤ × ℤ → ℂ}
    (h : Projected q H δ F) (hscale : 0 ≤ scale) (hbudget : δ * scale ≤ budget) (y r : ℤ) :
    ∃ a b c : ℝ, ∃ w : ℂ, |a - H| * scale ≤ budget ∧ ‖w‖ ≤ 1 ∧
      ∀ x : ℤ, x ≡ r [ZMOD q] → F (x, y) = w * E (a * (x : ℝ) ^ 2 + b * x + c) := by
  obtain ⟨a, b, c, w, ha, hw, hf⟩ := h.on_residue y r
  exact ⟨a, b, c, w, (mul_le_mul_of_nonneg_right ha hscale).trans hbudget, hw, hf⟩

/-- After reindexing, it is `q²*a` (not `a` or `q*a`) to which the interval inverse applies. -/
theorem Projected.on_steps {q : ℤ} {H δ : ℝ} {F : ℤ × ℤ → ℂ} (h : Projected q H δ F)
    (y r : ℤ) : ∃ a b c : ℝ, ∃ w : ℂ, |a - H| ≤ δ ∧ ‖w‖ ≤ 1 ∧
      ∀ n : ℤ, F (r + q * n, y) = w * E ((q : ℝ) ^ 2 * a * (n : ℝ) ^ 2 + b * n + c) := by
  obtain ⟨a, b, c, w, ha, hw, hf⟩ := h y r
  refine ⟨a, (2 * a * r + b) * q, a * (r : ℝ) ^ 2 + b * r + c, w, ha, hw, ?_⟩
  intro n
  rw [hf n]
  congr 2
  push_cast
  ring

end

end E773.Model31Phase
