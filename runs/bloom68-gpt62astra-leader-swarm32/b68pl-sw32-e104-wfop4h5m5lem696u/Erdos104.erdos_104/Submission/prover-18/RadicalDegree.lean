import Submission.Radical

/-! Denominator clearing and a degree budget for bivariate radical substitutions. -/

namespace Erdos104.Radical
noncomputable section
open SignType MvPolynomial
variable {R : Type*} [CommRing R]

/-- A degree with an additive charge per multiplication; suitable for tracking all
coefficients in a finite-rank algebra, without a domain or squarefreeness condition. -/
structure Budget (R : Type*) [CommRing R] where
  deg : R → ℕ
  charge : ℕ
  zero : deg 0 = 0
  one : deg 1 = 0
  add : ∀ x y, deg (x+y) ≤ max (deg x) (deg y)
  sub : ∀ x y, deg (x-y) ≤ max (deg x) (deg y)
  mul : ∀ x y, deg (x*y) ≤ deg x + deg y + charge

namespace Budget

def quad (G : Budget R) (u : R) : Budget (Root u) where
  deg z := max (G.deg z.re) (G.deg z.im)
  charge := G.deg u + 2*G.charge
  zero := by simp [G.zero]
  one := by simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one, G.one, G.zero]
  add x y := by
    have h1 := G.add x.re y.re
    have h2 := G.add x.im y.im
    simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add]; omega
  sub x y := by
    have h1 := G.sub x.re y.re
    have h2 := G.sub x.im y.im
    simp only [QuadraticAlgebra.re_sub, QuadraticAlgebra.im_sub]; omega
  mul x y := by
    simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, zero_mul, add_zero]
    have h1 := G.add (x.re*y.re) (u*x.im*y.im)
    have h2 := G.add (x.re*y.im) (x.im*y.re)
    have h3 := G.mul x.re y.re
    have h4 := G.mul (u*x.im) y.im
    have h5 := G.mul u x.im
    have h6 := G.mul x.re y.im
    have h7 := G.mul x.im y.re
    omega

@[simp] theorem quad_base (G : Budget R) (u x : R) :
    (G.quad u).deg (algebraMap R (Root u) x) = G.deg x := by simp [quad, G.zero]

theorem pow_deg (G : Budget R) (x : R) (n : ℕ) : G.deg (x^n) ≤ n*(G.deg x + G.charge) := by
  induction n with
  | zero => simp [G.one]
  | succ n ih => rw [pow_succ, Nat.succ_mul]; exact (G.mul _ _).trans (by omega)

theorem sum_deg {I : Type*} (G : Budget R) (S : Finset I) (x : I → R) (d : ℕ)
    (hx : ∀ i ∈ S, G.deg (x i) ≤ d) : G.deg (∑ i ∈ S, x i) ≤ d := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [G.zero]
  | insert i S hi ih =>
    rw [Finset.sum_insert hi]
    apply (G.add ..).trans
    exact max_le (hx i (by simp)) (ih fun j hj => hx j (by simp [hj]))

theorem disc_deg (G : Budget R) {u : R} (z : Root u) :
    G.deg (disc z) ≤ 2*(G.quad u).deg z + (G.quad u).charge := by
  simp only [disc, quad, pow_two]
  have h1 := G.sub (z.re*z.re) (u*(z.im*z.im))
  have h2 := G.mul z.re z.re
  have h3 := G.mul u (z.im*z.im)
  have h4 := G.mul z.im z.im
  omega

theorem bank1_deg (G : Budget R) {u : R} (z : Root u) (i : Fin 3) :
    G.deg (bank1 z i) ≤ 2*(G.quad u).deg z + (G.quad u).charge := by
  fin_cases i
  · change G.deg z.re ≤ 2*max (G.deg z.re) (G.deg z.im) + _; omega
  · change G.deg z.im ≤ 2*max (G.deg z.re) (G.deg z.im) + _; omega
  · exact disc_deg ..

def twin (G : Budget R) (u v : R) : Budget (Twin u v) :=
  (G.quad u).quad (algebraMap _ _ v)

@[simp] theorem twin_charge (G : Budget R) (u v : R) :
    (G.twin u v).charge = G.deg v + 2 * (G.quad u).charge := by
  change (G.quad u).deg _ + _ = _; simp

theorem bank_deg (G : Budget R) {u v : R} (z : Twin u v) (i : Fin 3 × Fin 3) :
    G.deg (bank z i) ≤ 4*(G.twin u v).deg z + 2*(G.twin u v).charge + (G.quad u).charge := by
  have h1 := G.bank1_deg (bank1 z i.1) i.2
  have h2 := (G.quad u).bank1_deg z i.1
  change _ ≤ 2*(G.twin u v).deg z + (G.twin u v).charge at h2
  unfold bank
  omega

theorem norm_deg (G : Budget R) {u v : R} (z : Twin u v) :
    G.deg (norm z) ≤ 4*(G.twin u v).deg z + 2*(G.twin u v).charge + (G.quad u).charge :=
  G.bank_deg z (2,2)
end Budget

abbrev P := MvPolynomial (Fin 2) ℝ

def polyBudget : Budget P where
  deg := totalDegree
  charge := 0
  zero := totalDegree_zero
  one := totalDegree_one
  add := totalDegree_add
  sub := totalDegree_sub
  mul x y := (totalDegree_mul x y).trans (by simp)

/-- Embed a scalar as constant in both quadratic adjunctions. -/
def scalar {u v : R} (a : R) : Twin u v :=
  algebraMap (Root u) (Twin u v) (algebraMap _ _ a)

@[simp] theorem evalTwin_scalar {L : Type*} [CommRing L] {u v : R} (f : R →+* L)
    (r t : L) (hr : r*r = f u) (ht : t*t = f v) (a : R) :
    evalTwin f r t hr ht (scalar a) = f a := by simp [scalar]

@[simp] theorem budget_scalar (G : Budget R) {u v : R} (a : R) :
    (G.twin u v).deg (scalar a) = G.deg a := by simp [scalar, Budget.twin]

/-- Clear a single positive denominator from a bivariate test of arbitrary degree. -/
def pull {u v : P} (den : P) (coord : Fin 2 → Twin u v) (p : P) : Twin u v :=
  ∑ m ∈ p.support, scalar (C (p.coeff m)* den^(p.totalDegree-(m 0 + m 1))) *
    (coord 0)^(m 0) * (coord 1)^(m 1)

theorem pairDegree_le {p : P} {m : Fin 2 →₀ ℕ} (hm : m ∈ p.support) : m 0 + m 1 ≤ p.totalDegree := by
  have h : Finsupp.degree m ≤ p.totalDegree := le_totalDegree hm
  simpa [Finsupp.degree_eq_sum, Fin.sum_univ_two] using h

theorem evalPull {L : Type*} [Field L] {u v : P} (f : P →+* L) (r t : L) (hr : r*r = f u)
    (ht : t*t = f v) (den : P) (hd : f den ≠ 0) (coord : Fin 2 → Twin u v) (p : P) :
    evalTwin f r t hr ht (pull den coord p) =
      (f den)^p.totalDegree * eval₂ (f.comp C) (fun i => evalTwin f r t hr ht (coord i) / f den) p := by
  rw [pull, map_sum, eval₂_eq', Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  simp only [map_mul, map_pow, evalTwin_scalar, Fin.prod_univ_two, RingHom.comp_apply]
  have hdeg := pairDegree_le hm
  have heq : (f den)^p.totalDegree = (f den)^(p.totalDegree-(m 0+m 1))*(f den)^(m 0)*(f den)^(m 1) := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  rw [heq, div_pow, div_pow]
  field_simp

def chartSize {u v : P} (den : P) (coord : Fin 2 → Twin u v) : ℕ :=
  max den.totalDegree (max ((polyBudget.twin u v).deg (coord 0)) ((polyBudget.twin u v).deg (coord 1))) +
    (polyBudget.twin u v).charge

theorem pull_deg {u v : P} (den : P) (coord : Fin 2 → Twin u v) (p : P) :
    (polyBudget.twin u v).deg (pull den coord p) ≤ chartSize den coord * p.totalDegree +
      2*(polyBudget.twin u v).charge := by
  let G := polyBudget.twin u v
  apply G.sum_deg
  intro m hm
  let n := p.totalDegree
  let d := chartSize den coord
  have hd : den.totalDegree ≤ d := by dsimp [d, chartSize]; omega
  have h0 : G.deg (coord 0) + G.charge ≤ d := by dsimp only [G,d,chartSize]; omega
  have h1 : G.deg (coord 1) + G.charge ≤ d := by dsimp only [G,d,chartSize]; omega
  have hc : (C (p.coeff m) * den^(n-(m 0+m 1))).totalDegree ≤ (n-(m 0+m 1)) * d := by
    apply (totalDegree_mul ..).trans
    simp only [totalDegree_C, zero_add]
    exact (totalDegree_pow ..).trans (Nat.mul_le_mul_left _ hd)
  let c : Twin u v := scalar (C (p.coeff m) * den^(n-(m 0+m 1)))
  have hsc : G.deg c ≤ (n-(m 0+m 1)) * d := by
    change (polyBudget.twin u v).deg (scalar _) ≤ _
    rw [budget_scalar]
    exact hc
  have h0' := (G.pow_deg (coord 0) (m 0)).trans (Nat.mul_le_mul_left _ h0)
  have h1' := (G.pow_deg (coord 1) (m 1)).trans (Nat.mul_le_mul_left _ h1)
  have hh0 := G.mul c ((coord 0)^(m 0))
  have hh1 := G.mul (c*(coord 0)^(m 0)) ((coord 1)^(m 1))
  have hdeg : m 0 + m 1 ≤ n := pairDegree_le hm
  have hz : (n-(m 0+m 1))*d + (m 0)*d + (m 1)*d = d*n := by
    rw [← Nat.add_mul, ← Nat.add_mul, Nat.mul_comm d]; congr 1; omega
  change _ ≤ d*n+2*G.charge
  exact hh1.trans (by omega)

@[simp] theorem pull_C {u v : P} (den : P) (coord : Fin 2 → Twin u v) (a : ℝ) :
    pull den coord (C a) = scalar (C a) := by
  classical
  by_cases h : a = 0
  · simp [h, pull, scalar]
  · simp [pull, support_C, h, coeff_C]

@[simp] theorem disc_base {u : R} (a : R) : disc (algebraMap R (Root u) a) = a^2 := by
  simp [disc]

@[simp] theorem disc_zero {u : R} : disc (0 : Root u) = 0 := by simp [disc]

private theorem bank_base_eq {u : R} (a : R) :
    bank1 (algebraMap R (Root u) a) = ![a, 0, a^2] := by
  funext i; fin_cases i <;> simp [bank1]

private theorem bank_const_deg (u v : P) (c : ℝ) (i : Fin 3 × Fin 3) :
    (bank (scalar (u:=u) (v:=v) (C c)) i).totalDegree = 0 := by
  rcases i with ⟨i,j⟩
  fin_cases i <;> fin_cases j <;>
    simp [bank, scalar, bank1, disc]
  all_goals simp only [← map_pow (algebraMap P (Root u)), QuadraticAlgebra.algebraMap_re,
    QuadraticAlgebra.algebraMap_im, zero_pow (by decide : 2 ≠ 0), mul_zero, sub_zero,
    ← map_pow (C : ℝ →+* P), totalDegree_C, totalDegree_zero]

/-- A uniform constant multiplying the original test degree at each sign slot. -/
def cost {u v : P} (den : P) (coord : Fin 2 → Twin u v) : ℕ :=
  4*chartSize den coord + 10*(polyBudget.twin u v).charge + (polyBudget.quad u).charge

theorem bankPull_degree {u v : P} (den : P) (coord : Fin 2 → Twin u v) (p : P)
    (i : Fin 3 × Fin 3) : (bank (pull den coord p) i).totalDegree ≤ cost den coord * p.totalDegree := by
  by_cases hp : p.totalDegree = 0
  · rw [hp, Nat.mul_zero]
    rw [totalDegree_eq_zero_iff_eq_C.mp hp, pull_C, bank_const_deg]
  · have h1 := polyBudget.bank_deg (pull den coord p) i
    have h2 := pull_deg den coord p
    have h3 : (10*(polyBudget.twin u v).charge + (polyBudget.quad u).charge)*1 ≤
        (10*(polyBudget.twin u v).charge + (polyBudget.quad u).charge)*p.totalDegree :=
      Nat.mul_le_mul_left _ (by omega)
    simp only [Nat.mul_one] at h3
    change polyBudget.deg _ ≤ _
    rw [cost, Nat.add_mul, Nat.add_mul, Nat.mul_assoc]
    rw [Nat.add_mul] at h3
    omega

theorem normPull_degree {u v : P} (den : P) (coord : Fin 2 → Twin u v) (p : P) :
    (norm (pull den coord p)).totalDegree ≤ cost den coord * p.totalDegree :=
  bankPull_degree den coord p (2,2)

/-- The same nine polynomial tests serve any of the four choices of signed roots.
At a zero radicand the root sign is simply zero and the formula still applies. -/
theorem signPull {u v : P} (f : P →+* ℝ) (r t : ℝ) (hr : r*r=f u) (ht : t*t=f v)
    (den : P) (hd : 0 < f den) (coord : Fin 2 → Twin u v) (p : P) :
    sign (eval₂ (f.comp C) (fun i => evalTwin f r t hr ht (coord i)/f den) p) =
      decode (sign r) (sign t) (fun i => sign (f (bank (pull den coord p) i))) := by
  have h := sign_evalTwin f r t hr ht (pull den coord p)
  rwa [evalPull f r t hr ht den hd.ne' coord p, sign_mul, sign_pos (pow_pos hd _), one_mul] at h

/-- A zero of the test at an outgoing point produces a zero of a single polynomial in the inputs. -/
theorem normPull_zero {L : Type*} [Field L] {u v : P} (f : P →+* L)
    (r t : L) (hr : r*r=f u) (ht : t*t=f v) (den : P) (hd : f den ≠ 0)
    (coord : Fin 2 → Twin u v) (p : P)
    (hp : eval₂ (f.comp C) (fun i => evalTwin f r t hr ht (coord i)/f den) p = 0) :
    f (norm (pull den coord p)) = 0 := by
  rw [normEval f r t hr ht, evalPull f r t hr ht den hd coord p, hp]; simp

/-- At a generic input, all four outgoing tests being nonzero ensures the norm is not the zero polynomial. -/
theorem normPull_ne_zero {L : Type*} [Field L] {u v : P} (f : P →+* L)
    (r t : L) (hr : r*r=f u) (ht : t*t=f v) (den : P) (hd : f den ≠ 0)
    (coord : Fin 2 → Twin u v) (p : P)
    (hp : ∀ (s t' : L) (hs : s*s=f u) (ht' : t'*t'=f v),
      eval₂ (f.comp C) (fun i => evalTwin f s t' hs ht' (coord i)/f den) p ≠ 0) :
    norm (pull den coord p) ≠ 0 := by
  have H (s t' : L) (hs : s*s=f u) (ht' : t'*t'=f v) :
      evalTwin f s t' hs ht' (pull den coord p) ≠ 0 := by
    rw [evalPull f s t' hs ht' den hd coord p]
    exact mul_ne_zero (pow_ne_zero _ hd) (hp s t' hs ht')
  have Hn : f (norm (pull den coord p)) ≠ 0 := by
    rw [normEval f r t hr ht]
    exact mul_ne_zero (mul_ne_zero (H _ _ _ _) (H _ _ _ _)) (mul_ne_zero (H _ _ _ _) (H _ _ _ _))
  exact fun h => Hn (by rw [h, map_zero])

end
end Erdos104.Radical
