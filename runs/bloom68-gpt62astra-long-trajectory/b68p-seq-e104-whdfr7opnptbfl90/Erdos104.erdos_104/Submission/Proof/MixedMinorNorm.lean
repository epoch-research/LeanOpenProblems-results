import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Tactic

/-! # Filtered quadratic descent on the free plane

`Separates` tests ring elements by actual row evaluations. Adjoining a square
root of weight two divides the available test degree by two. The injectivity
input for the norm is *only on the free coefficient ring*, never on the rows.
-/

namespace MixedMinor
noncomputable section

abbrev Quad {R : Type*} [CommRing R] (a : R) := QuadraticAlgebra R a 0

/-- `a` is not a ratio of squares, in denominator-cleared form. -/
def Aniso {R : Type*} [CommRing R] (a : R) : Prop :=
  ∀ x y : R, x ^ 2 = a * y ^ 2 → x = 0 ∧ y = 0

variable {R : Type*} [CommRing R]

theorem norm_faithful {a : R} (ha : Aniso a) (v : Quad a) (h : v.norm = 0) : v = 0 := by
  rw [QuadraticAlgebra.norm_def] at h
  obtain ⟨hx,hy⟩ := ha v.re v.im (by linear_combination h)
  exact QuadraticAlgebra.ext hx hy

theorem quad_domain [IsDomain R] {a : R} (ha : Aniso a) : IsDomain (Quad a) := by
  let _ : NoZeroDivisors (Quad a) := ⟨fun {x y} h ↦ by
    have hz := congrArg QuadraticAlgebra.norm h
    rw [map_mul, QuadraticAlgebra.norm_zero, mul_eq_zero] at hz
    exact hz.imp (norm_faithful ha x) (norm_faithful ha y)⟩
  exact NoZeroDivisors.to_isDomain _

/-- Clearing the quadratic denominator by its conjugate gives a pure-real
or pure-imaginary numerator. This proves independence through a tower. -/
theorem aniso_lift [IsDomain R] [CharZero R] {a q : R}
    (ha : Aniso a) (hq : Aniso q) (haq : Aniso (a*q)) :
    Aniso (algebraMap R (Quad a) q) := by
  intro x y h
  let u := x * star y
  have hu : u ^ 2 = algebraMap R (Quad a) (q * y.norm ^ 2) := by
    rw [map_mul, map_pow, QuadraticAlgebra.algebraMap_norm_eq_mul_star]
    dsimp [u]; rw [mul_pow, h, mul_pow]; ring
  have him := congrArg QuadraticAlgebra.im hu
  simp only [pow_two, QuadraticAlgebra.im_mul, zero_mul, add_zero,
    QuadraticAlgebra.algebraMap_im] at him
  have hprod : (2:R)*u.re*u.im = 0 := by linear_combination him
  have hre := congrArg QuadraticAlgebra.re hu
  simp only [pow_two, QuadraticAlgebra.re_mul, QuadraticAlgebra.algebraMap_re] at hre
  have hn : y.norm = 0 := by
    rcases mul_eq_zero.mp hprod with h₁ | h₂
    · have h₃ := (mul_eq_zero.mp h₁).resolve_left (by norm_num)
      exact (haq (a*u.im) y.norm (by linear_combination a * hre - a * u.re * h₃)).2
    · exact (hq u.re y.norm (by linear_combination hre - a * u.im * h₂)).2
  have hy := norm_faithful ha y hn
  let _ := quad_domain ha
  rw [hy] at h
  exact ⟨by simpa using h, hy⟩

/-- Independence of the square classes (including all nonempty products). -/
def Independent {J : Type*} (q : J → R) : Prop :=
  ∀ s : Finset J, s.Nonempty → Aniso (∏ j ∈ s, q j)

theorem Independent.head {n : ℕ} {q : Fin (n+1) → R} (h : Independent q) : Aniso (q 0) := by
  simpa using h {0} (Finset.singleton_nonempty _)

theorem Independent.next [IsDomain R] [CharZero R] {n : ℕ} {q : Fin (n+1) → R}
    (h : Independent q) : Independent (fun j : Fin n ↦ algebraMap R (Quad (q 0)) (q j.succ)) := by
  intro s hs
  let e : Fin n ↪ Fin (n+1) := Fin.succEmb n
  let t := s.map e
  have ht : t.Nonempty := hs.map
  have hn : 0 ∉ t := by simp [t,e]
  rw [← map_prod]
  apply aniso_lift h.head
  · simpa [t,e,Finset.prod_map] using h t ht
  · simpa [Finset.prod_insert hn,t,e,Finset.prod_map] using h (insert 0 t) (Finset.insert_nonempty ..)

/-- Integer indices let zero have every degree bound, including negative ones. -/
structure Filtration (R : Type*) [CommRing R] where
  B : ℤ → R → Prop
  zero : ∀ d, B d 0
  mono : ∀ {d e p}, d ≤ e → B d p → B e p
  add : ∀ {d p q}, B d p → B d q → B d (p+q)
  neg : ∀ {d p}, B d p → B d (-p)
  mul : ∀ {d e p q}, B d p → B e q → B (d+e) (p*q)

theorem Filtration.sub (f : Filtration R) {d p q} (hp : f.B d p) (hq : f.B d q) :
    f.B d (p-q) := sub_eq_add_neg p q ▸ f.add hp (f.neg hq)

def Filtration.lift (f : Filtration R) {a : R} (ha : f.B 4 a) : Filtration (Quad a) where
  B d z := f.B d z.re ∧ f.B (d-2) z.im
  zero d := ⟨f.zero d,f.zero _⟩
  mono h hz := ⟨f.mono h hz.1, f.mono (by omega) hz.2⟩
  add hx hy := ⟨f.add hx.1 hy.1,f.add hx.2 hy.2⟩
  neg hx := ⟨f.neg hx.1,f.neg hx.2⟩
  mul {d e p q} hp hq := by
    simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, zero_mul, add_zero]
    exact ⟨f.add (f.mul hp.1 hq.1) (f.mono (by omega) (f.mul (f.mul ha hp.2) hq.2)),
      f.add (f.mono (by omega) (f.mul hp.1 hq.2)) (f.mono (by omega) (f.mul hp.2 hq.1))⟩

abbrev Plane (K : Type*) [CommRing K] := MvPolynomial (Fin 2) K

def planeFiltration (K : Type*) [CommRing K] : Filtration (Plane K) where
  B d p := p = 0 ∨ (p.totalDegree : ℤ) ≤ d
  zero _ := Or.inl rfl
  mono h := Or.imp_right (fun t ↦ t.trans h)
  add {d p q} hp hq := by
    rcases hp with rfl | hp; · simpa using hq
    rcases hq with rfl | hq; · simpa using (Or.inr hp : p = 0 ∨ _)
    right; have := MvPolynomial.totalDegree_add p q; omega
  neg {d p} hp := by
    rcases hp with rfl | hp; · simp
    exact Or.inr (by simpa only [MvPolynomial.totalDegree_neg] using hp)
  mul {d e p q} hp hq := by
    rcases hp with rfl | hp; · simp
    rcases hq with rfl | hq; · simp
    right; have := MvPolynomial.totalDegree_mul p q; omega

variable {K I : Type*} [Field K]

def rootEval {a : R} (v : R →+* K) (g : K) (hg : g^2 = v a) : Quad a →+* K where
  toFun p := v p.re + g * v p.im
  map_zero' := by change v 0 + g * v 0 = 0; simp
  map_one' := by change v 1 + g * v 0 = 1; simp
  map_add' p q := by simp; ring
  map_mul' p q := by simp; linear_combination -(v p.im)*(v q.im)*hg

/-- The actual branches at different rows need not be related. -/
def Separates (f : Filtration R) (v : I → R →+* K) (d : ℤ) : Prop :=
  ∀ p, f.B d p → (∀ i, v i p = 0) → p = 0

theorem Separates.up {f : Filtration R} {v : I → R →+* K} {d : ℤ} {a : R}
    (h : Separates f v (d+d)) (ha : Aniso a) (hb : f.B 4 a)
    (g : I → K) (hg : ∀ i, g i ^ 2 = v i a) :
    Separates (f.lift hb) (fun i ↦ rootEval (v i) (g i) (hg i)) d := by
  intro p hp hz
  apply norm_faithful ha
  apply h
  · simp only [QuadraticAlgebra.norm_def, zero_mul, add_zero]
    exact f.sub (f.mul hp.1 hp.1) (f.mono (by omega) (f.mul (f.mul hb hp.2) hp.2))
  · intro i
    have he : v i p.re + g i * v i p.im = 0 := hz i
    simp only [QuadraticAlgebra.norm_def, zero_mul, add_zero, map_sub, map_mul, ← hg i]
    linear_combination (v i p.re - g i * v i p.im) * he

end
end MixedMinor
