import Mathlib

/-!
# Quadratic gauges in lab coordinates

The coefficient chart is the finite product ordered `1,t,y,t²,ty,y²` (no
factorials). In particular its topology, Borel structure and vector space
structure are the ordinary coefficientwise ones. No type of wires is fixed.
-/

namespace E101.Gauge
open MeasureTheory Matrix
noncomputable section

abbrev Vec (b : ℕ) := Fin b → ℝ
abbrev Plane := ℝ × ℝ
abbrev QPoly (b : ℕ) := Fin 6 → Vec b

namespace QPoly
variable {b : ℕ}

/-- The six vector coefficients in lab order. -/
def mk (c t y tt ty yy : Vec b) : QPoly b := ![c,t,y,tt,ty,yy]

/-- Homogeneous quadratic part; `P 4` multiplies `ty`, not `2ty`. -/
def quad (P : QPoly b) (q : Plane) : Vec b :=
  q.1^2 • P 3 + (q.1*q.2) • P 4 + q.2^2 • P 5

def eval (P : QPoly b) (q : Plane) : Vec b := P 0 + q.1 • P 1 + q.2 • P 2 + P.quad q

@[fun_prop] theorem continuous_eval : Continuous (fun u : QPoly b × Plane => u.1.eval u.2) := by
  unfold eval quad; fun_prop

/-- Half the second directional derivative after applying the named feature. -/
def symbol (P : QPoly b) (v : ℝ) (z : Vec b) : ℝ :=
  z ⬝ᵥ P 3 + v*(z ⬝ᵥ P 4) + v^2*(z ⬝ᵥ P 5)

theorem symbol_eq (P : QPoly b) (v : ℝ) (z : Vec b) : P.symbol v z = z ⬝ᵥ P.quad (1,v) := by
  simp [symbol, quad, dotProduct_add, dotProduct_smul]

@[fun_prop] theorem continuous_symbol :
    Continuous (fun u : QPoly b × (ℝ × Vec b) => u.1.symbol u.2.1 u.2.2) := by
  unfold symbol dotProduct; fun_prop

theorem isClosed_symbol (P : QPoly b) : IsClosed {c : ℝ × Vec b | P.symbol c.1 c.2 = 0} :=
  isClosed_eq (continuous_symbol.comp (continuous_const.prodMk continuous_id)) continuous_const

/-- A deterministic coefficient space, testing every code in `C`, possibly uncountably many. -/
def symbolSpace (C : Set (ℝ × Vec b)) : Submodule ℝ (QPoly b) where
  carrier := {P | ∀ c ∈ C, P.symbol c.1 c.2 = 0}
  zero_mem' := by simp [symbol]
  add_mem' := by
    intro P Q hP hQ c hc
    calc
      _ = P.symbol c.1 c.2 + Q.symbol c.1 c.2 := by simp [symbol,dotProduct_add]; ring
      _ = _ := by rw [hP c hc,hQ c hc,add_zero]
  smul_mem' := by
    intro a P hP c hc
    calc
      _ = a * P.symbol c.1 c.2 := by simp [symbol,dotProduct_smul]; ring
      _ = _ := by rw [hP c hc,mul_zero]

@[simp] theorem mem_symbolSpace (P : QPoly b) (C : Set (ℝ × Vec b)) :
    P ∈ symbolSpace C ↔ ∀ c ∈ C, P.symbol c.1 c.2 = 0 := Iff.rfl

theorem measurableSet_symbolSpace (C : Set (ℝ × Vec b)) :
    MeasurableSet (symbolSpace C : Set (QPoly b)) := (symbolSpace C).closed_of_finiteDimensional.measurableSet

/-- The a.e. test at a fixed polynomial is exactly the support test, not an
assertion about an uncountable intersection of probability-one events. -/
theorem symbol_support_iff (P : QPoly b) (μ : Measure (ℝ × Vec b)) :
    P ∈ symbolSpace μ.support ↔ ∀ᵐ c ∂μ, P.symbol c.1 c.2 = 0 :=
  ⟨fun h => (show ∀ᵐ x ∂μ, x ∈ μ.support from μ.support_mem_ae).mono fun c hc => h c hc,
    Measure.support_subset_of_isClosed P.isClosed_symbol⟩

/-- Pull back by `q ↦ g+q` (the sign convention for moving the lab origin). -/
def translate (P : QPoly b) (g : Plane) : QPoly b := mk (P.eval g)
  (P 1 + (2*g.1) • P 3 + g.2 • P 4) (P 2 + g.1 • P 4 + (2*g.2) • P 5) (P 3) (P 4) (P 5)

def dilate (P : QPoly b) (r : ℝ) : QPoly b :=
  mk (P 0) (r • P 1) (r • P 2) (r^2 • P 3) (r^2 • P 4) (r^2 • P 5)

@[simp] theorem eval_translate (P : QPoly b) (g q : Plane) : (P.translate g).eval q = P.eval (g+q) := by
  funext i
  dsimp [translate,mk,eval,quad]; ring

@[simp] theorem eval_dilate (P : QPoly b) (r : ℝ) (q : Plane) : (P.dilate r).eval q = P.eval (r • q) := by
  funext i; dsimp [dilate,mk,eval,quad]; ring

@[simp] theorem symbol_translate (P : QPoly b) (g : Plane) (v : ℝ) (z : Vec b) :
    (P.translate g).symbol v z = P.symbol v z := rfl

@[simp] theorem symbol_dilate (P : QPoly b) (r v : ℝ) (z : Vec b) :
    (P.dilate r).symbol v z = r^2 * P.symbol v z := by
  change z ⬝ᵥ (r^2 • P 3) + v*(z ⬝ᵥ (r^2 • P 4)) + v^2*(z ⬝ᵥ (r^2 • P 5)) = _
  simp only [symbol,dotProduct_smul,smul_eq_mul]; ring

/-- Canonical covector on a wire. On a fourfold row this is the shared row
covector. Reading it from the coefficients avoids choosing an incident site. -/
def wireL (P : QPoly b) (v : ℝ) (z : Vec b) : Plane :=
  (z ⬝ᵥ P 4 + v*(z ⬝ᵥ P 5), z ⬝ᵥ P 5)

def offset (P : QPoly b) (h : ℝ) (z : Vec b) : ℝ := z ⬝ᵥ P 0 + h*(z ⬝ᵥ P 2) + h^2*(z ⬝ᵥ P 5)

def slope (P : QPoly b) (h v : ℝ) (z : Vec b) : ℝ :=
  z ⬝ᵥ P 1 + v*(z ⬝ᵥ P 2) + h*((P.wireL v z).1 + v*(P.wireL v z).2)

/-- Actual restriction of the polynomial, not just values at the marks. -/
theorem eval_wire (P : QPoly b) (h v : ℝ) (z : Vec b) (t : ℝ) :
    z ⬝ᵥ P.eval (t,h+v*t) = P.offset h z + t*P.slope h v z + t^2*P.symbol v z := by
  simp only [eval,quad,dotProduct_add,dotProduct_smul,smul_eq_mul,offset,slope,wireL,symbol]; ring

theorem affine_on_wire (P : QPoly b) (h v : ℝ) (z : Vec b) (hs : P.symbol v z = 0) (t : ℝ) :
    z ⬝ᵥ P.eval (t,h+v*t) = P.offset h z + t*P.slope h v z := by simp [P.eval_wire,hs]

/-- In the usual derivative convention the symbol is multiplied by two. The
identity is at *every* time on *every* parallel translate, not only at a mark. -/
theorem secondDeriv_wire (P : QPoly b) (h v : ℝ) (z : Vec b) (t : ℝ) :
    deriv (deriv (fun u : ℝ => z ⬝ᵥ P.eval (u,h+v*u))) t = 2*P.symbol v z := by
  simp_rw [P.eval_wire]
  have d (u : ℝ) : HasDerivAt (fun x : ℝ => P.offset h z + x*P.slope h v z + x^2*P.symbol v z)
      (P.slope h v z + (2*u)*P.symbol v z) u := by
    simpa using! (((hasDerivAt_id u).mul_const (P.slope h v z)).const_add (P.offset h z)).add
      (((hasDerivAt_id u).pow 2).mul_const (P.symbol v z))
  rw [show deriv (fun x : ℝ => P.offset h z + x*P.slope h v z + x^2*P.symbol v z) = _ from funext fun u => (d u).deriv]
  simp

end QPoly
end
end E101.Gauge
