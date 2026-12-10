import FormalConjecturesUtil

/-!
# A single exceptional polynomial for an algebraic slope

For an irreducible mixed bivariate polynomial over a characteristic-zero field,
the principal part and the two resultants with its partial derivatives give an
exceptional abscissa polynomial of degree at most `(4*b+1)*a`. The two partials
have explicit polynomial inverses times this same exceptional polynomial on the
curve. Thus one can bound the slope *and its reciprocal* without forming a
resultant polynomial for the slope variable.
-/

noncomputable section
namespace Erdos104.SlopeCertificate
open Polynomial
open scoped Polynomial NNReal

variable {k : Type*} [Field k]

/-- Degree in the inner variable `W`, for a polynomial in `U` over `k[W]`. -/
def wdeg (P : k[X][X]) := (Bivariate.swap P).natDegree

/-- Partial derivative in the inner variable `W`. -/
def dx (P : k[X][X]) := Bivariate.swap (Bivariate.swap P).derivative

private theorem swap_coeff (P : k[X][X]) (i j : ℕ) :
    ((Bivariate.swap P).coeff i).coeff j = (P.coeff j).coeff i := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => simp [hP,hQ]
  | monomial n a =>
    induction a using Polynomial.induction_on' with
    | add p q hp hq => simpa only [map_add,coeff_add] using congrArg₂ (·+·) hp hq
    | monomial m c =>
      rw [Bivariate.swap_monomial_monomial]
      by_cases h : m=i <;> by_cases h' : n=j <;> simp [coeff_monomial,h,h']

@[simp] theorem coeff_dx (P : k[X][X]) (i : ℕ) : (dx P).coeff i = (P.coeff i).derivative := by
  ext j
  simp only [dx,swap_coeff,coeff_derivative,← Nat.cast_succ]
  simp only [← C_eq_natCast,coeff_mul_C,swap_coeff]

theorem coeff_deg (P : k[X][X]) (i : ℕ) : (P.coeff i).natDegree ≤ wdeg P := by
  apply natDegree_le_iff_coeff_eq_zero.mpr; intro j hj
  rw [← swap_coeff, coeff_eq_zero_of_natDegree_lt hj,coeff_zero]

private theorem dxdeg (P : k[X][X]) : (dx P).natDegree ≤ P.natDegree := by
  apply natDegree_le_iff_coeff_eq_zero.mpr; intro i hi
  simp [coeff_eq_zero_of_natDegree_lt hi]

private theorem dybound (P : k[X][X]) (i : ℕ) : (P.derivative.coeff i).natDegree ≤ wdeg P := by
  rw [coeff_derivative,show (i : k[X])+1=C ((i:k)+1) by simp]
  exact natDegree_mul_le.trans (by simpa only [natDegree_C,add_zero] using coeff_deg P (i+1))

/-- Degree bound without any irreducibility or root-splitting assumption. -/
theorem resultant_degree {a : ℕ} (P Q : k[X][X]) (m n : ℕ)
    (hp : ∀ i, (P.coeff i).natDegree ≤ a) (hq : ∀ i, (Q.coeff i).natDegree ≤ a) :
    (P.resultant Q m n).natDegree ≤ (m+n)*a := by
  let M := P.sylvester Q m n
  have hM (i j : Fin (m+n)) : (M i j).natDegree ≤ a := by
    induction j using Fin.addCases <;> simp only [M,sylvester,Matrix.of_apply,Fin.addCases_left,Fin.addCases_right] <;>
      split_ifs <;> first | exact hp _ | exact hq _ | simp
  change M.det.natDegree ≤ _
  rw [Matrix.det_apply']; apply natDegree_sum_le_of_forall_le
  intro σ _
  apply natDegree_mul_le.trans
  rw [natDegree_intCast,zero_add]; apply (natDegree_prod_le _ _).trans
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hM (σ i) i)

/-- The three factors needed at every `W`-position in a safe sheet disk. -/
def exception (P : k[X][X]) := P.leadingCoeff * P.resultant P.derivative * P.resultant (dx P)

theorem exceptional_degree (P : k[X][X]) : (exception P).natDegree ≤ (4*P.natDegree+1)*wdeg P := by
  let a := wdeg P; let b := P.natDegree
  have hr := resultant_degree P P.derivative P.natDegree P.derivative.natDegree (coeff_deg P) (dybound P)
  have hs := resultant_degree P (dx P) P.natDegree (dx P).natDegree (coeff_deg P)
    (fun i => by rw [coeff_dx]; exact (natDegree_derivative_le _).trans ((Nat.sub_le ..).trans (coeff_deg ..)))
  have hu : P.derivative.natDegree ≤ P.natDegree := (natDegree_derivative_le _).trans (Nat.sub_le ..)
  have hw := dxdeg P
  have hl : P.leadingCoeff.natDegree ≤ wdeg P := coeff_deg P P.natDegree
  unfold exception
  apply natDegree_mul_le.trans
  calc
    _ ≤ (P.leadingCoeff.natDegree + (P.resultant P.derivative).natDegree) + _ := by gcongr; exact natDegree_mul_le
    _ ≤ (wdeg P + ((P.natDegree+P.natDegree)*wdeg P)) + ((P.natDegree+P.natDegree)*wdeg P) :=
      Nat.add_le_add (Nat.add_le_add hl (hr.trans (by gcongr))) (hs.trans (by gcongr))
    _ = _ := by ring

private lemma irreducible_resultant_ne {P Q : k[X][X]} (H : Irreducible P) (hn : P.natDegree ≠ 0)
    (hQ : ¬ P ∣ Q) : P.resultant Q ≠ 0 := by
  let F := RatFunc k
  let i : k[X] →+* F := algebraMap _ _
  have inj : Function.Injective i := IsFractionRing.injective _ F
  have prim := H.isPrimitive hn
  have H' : Irreducible (P.map i) := prim.irreducible_iff_irreducible_map_fraction_map.mp H
  have hd : ¬ P.map i ∣ Q.map i := fun h => hQ ((prim.dvd_iff_fraction_map_dvd_fraction_map F).mpr h)
  have hr := resultant_ne_zero _ _ (H'.coprime_iff_not_dvd.mpr hd)
  intro h
  apply hr
  simp only [natDegree_map_eq_of_injective inj,resultant_map_map,h,map_zero]

/-- For an irreducible polynomial genuinely involving both variables, neither
partial has a component in common with it, so the exceptional set is finite. -/
theorem exceptional_ne [CharZero k] {P : k[X][X]} (H : Irreducible P) (hu : P.natDegree ≠ 0)
    (hw : wdeg P ≠ 0) : exception P ≠ 0 := by
  have hnd (A : k[X][X]) (h : A.natDegree ≠ 0) : ¬ A ∣ A.derivative := fun t =>
    (not_le_of_gt (natDegree_derivative_lt h)) (natDegree_le_of_dvd t (derivative_ne_zero.mpr h))
  have hx : ¬ P ∣ dx P := by
    intro h
    have hh := map_dvd Bivariate.swap h
    rw [dx,Bivariate.swap_swap_apply] at hh
    exact hnd _ hw hh
  exact mul_ne_zero (mul_ne_zero (leadingCoeff_ne_zero.mpr H.ne_zero) (irreducible_resultant_ne H hu (hnd _ hu)))
    (irreducible_resultant_ne H hu hx)

private lemma dx_add (P Q : k[X][X]) : dx (P+Q) = dx P+dx Q := by ext i; simp [coeff_dx]

private lemma dx_monomial (i : ℕ) (p : k[X]) : dx (monomial i p) = monomial i p.derivative := by
  ext j; simp only [coeff_dx,coeff_monomial]; split_ifs <;> simp

theorem eval_dx (P : k[X][X]) (w u : k) : (dx P).evalEval w u = (P.eval (C u)).derivative.eval w := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp [dx_add,hp,hq]
  | monomial i p => simp only [dx_monomial,evalEval,eval_monomial,← C_pow,derivative_mul,
      derivative_C,mul_zero,add_zero,eval_mul,eval_C]

/-- Polynomial Bézout identities with a *common* exceptional polynomial. Thus
at any specialization where `P(w,u)=0` and `E(w)≠0`, both tangent partials
are nonzero. The identities also explicitly discount the cost of dividing by
either partial, whatever the size of the resultants' coefficients. -/
theorem certificates {P : k[X][X]} (hu : P.natDegree ≠ 0) :
    ∃ A B D F : k[X][X], P*A + dx P*B = C (exception P) ∧
      P*D + P.derivative*F = C (exception P) := by
  let E₁ := P.resultant P.derivative; let E₂ := P.resultant (dx P)
  obtain ⟨p,q,_,_,eq₁⟩ := exists_mul_add_mul_eq_C_resultant P P.derivative le_rfl le_rfl (Or.inl hu)
  obtain ⟨r,s,_,_,eq₂⟩ := exists_mul_add_mul_eq_C_resultant P (dx P) le_rfl le_rfl (Or.inl hu)
  let L := P.leadingCoeff
  use r*C (L*E₁), s*C (L*E₁), p*C (L*E₂), q*C (L*E₂)
  constructor
  · rw [← mul_assoc,← mul_assoc,← add_mul,eq₂,← map_mul]; unfold exception; dsimp [L,E₁]; congr 1; ring
  · rw [← mul_assoc,← mul_assoc,← add_mul,eq₁,← map_mul]; unfold exception; dsimp [L,E₂]; congr 1; ring

/-- Specialized identities on a root, including the exact relation with the
ordinary partial in the parameter variable. -/
theorem inverse_partials {P : k[X][X]} (hu : P.natDegree ≠ 0) :
    ∃ B F : k[X][X], ∀ w u, P.evalEval w u = 0 →
      ((P.eval (C u)).derivative.eval w)*(B.evalEval w u) = (exception P).eval w ∧
      (P.derivative.evalEval w u)*(F.evalEval w u) = (exception P).eval w := by
  obtain ⟨A,B,D,F,hx,hy⟩ := certificates hu
  refine ⟨B,F,?_⟩; intro w u h
  exact ⟨by simpa [h,eval_dx,evalEval_C] using congrArg (evalEval w u) hx,
    by simpa [h,evalEval_C] using congrArg (evalEval w u) hy⟩

section Complex

/-- Uniformly bounded coefficient size and degree after evaluating the
parameter at an ordinary point. -/
structure Budget (p : ℂ[X]) (d : ℕ) (M : ℝ) : Prop where
  deg : p.natDegree ≤ d
  coeff : ∀ i, ‖p.coeff i‖ ≤ M

private lemma root_size {p : ℂ[X]} {d : ℕ} {M : ℝ} (big : 2 ≤ M) (hp : Budget p d M)
    (hn : p ≠ 0) (hl : ‖p.leadingCoeff⁻¹‖ ≤ M) {u : ℂ} (hu : p.IsRoot u) : ‖u‖ ≤ M^3 := by
  let m : ℝ≥0 := ⟨M,by linarith⟩
  have hc : (Finset.range p.natDegree).sup (‖p.coeff ·‖₊) ≤ m :=
    Finset.sup_le fun i _ => NNReal.coe_le_coe.mp (hp.coeff i)
  have hi : ‖p.leadingCoeff‖₊⁻¹ ≤ m := by
    rw [← nnnorm_inv]; exact NNReal.coe_le_coe.mp hl
  have h := hu.norm_lt_cauchyBound hn
  rw [cauchyBound,div_eq_mul_inv] at h
  have hh : ‖u‖₊ ≤ m*m+1 := h.le.trans (by gcongr)
  have hh' := NNReal.coe_le_coe.mpr hh
  change ‖u‖ ≤ M*M+1 at hh'
  exact hh'.trans (by nlinarith [mul_nonneg (show 0 ≤ M-2 by linarith) (sq_nonneg M)])

private lemma eval_size {p : ℂ[X]} {d : ℕ} {M : ℝ} (big : 2 ≤ M) (hp : Budget p d M)
    {u : ℂ} (hu : ‖u‖ ≤ M^3) : ‖p.eval u‖ ≤ (d+1:ℕ)*M*(M^3)^d := by
  rw [eval_eq_sum_range]; apply (norm_sum_le ..).trans
  have hM : 0 ≤ M := by linarith
  have hM' : (1:ℝ) ≤ M^3 := one_le_pow₀ (by linarith)
  calc
    _ ≤ ∑ _i ∈ Finset.range (p.natDegree + 1), M*(M^3)^d :=
      Finset.sum_le_sum fun i hi => by
        rw [norm_mul,norm_pow]
        exact mul_le_mul (hp.coeff _) ((pow_le_pow_left₀ (norm_nonneg _) hu i).trans
          (pow_le_pow_right₀ hM' (by have := Finset.mem_range.mp hi; have := hp.deg; omega)))
          (by positivity) hM
    _ ≤ _ := by
      simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_assoc]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_succ hp.deg) (by positivity)

private lemma div_cert {s t z e : ℂ} {Q M : ℝ} (ht : t*z = e) (he : e ≠ 0)
    (hs : ‖s‖ ≤ Q) (hz : ‖z‖ ≤ Q) (hi : ‖e⁻¹‖ ≤ M) : ‖s/t‖ ≤ Q^2*M := by
  have htn : t ≠ 0 := left_ne_zero_of_mul (ht ▸ he)
  have hzn : z ≠ 0 := right_ne_zero_of_mul (ht ▸ he)
  have eq : s/t = s*z*e⁻¹ := by rw [← ht]; field_simp
  have hQ : 0 ≤ Q := (norm_nonneg _).trans hs
  rw [eq,norm_mul,norm_mul,pow_two]
  gcongr

/-- Pointwise power bound which can be used at each small nonzero time. Here
`p,X,Y,B,F` are the specialized polynomials in the fiber coordinate, with
`X,Y` the two partials. `X*B=Y*F=e` along the marked root, where `e` is the
value of the exceptional polynomial. Uniform `M`-bounds for the coefficient
lists, the inverse leading coefficient, and `1/e` produce polynomial (not
exponential) growth in `M`, simultaneously for the tangent slope and inverse. -/
theorem ratio_budget {p X Y B F : ℂ[X]} {d : ℕ} {M : ℝ} (big : 2 ≤ M)
    (hp : Budget p d M) (hX : Budget X d M) (hY : Budget Y d M) (hB : Budget B d M)
    (hF : Budget F d M) (hn : p ≠ 0) (hl : ‖p.leadingCoeff⁻¹‖ ≤ M) {e u : ℂ}
    (hu : p.IsRoot u) (hx : X.eval u * B.eval u = e) (hy : Y.eval u * F.eval u = e)
    (he : e ≠ 0) (hi : ‖e⁻¹‖ ≤ M) :
    ‖X.eval u / Y.eval u‖ ≤ (d+1:ℕ)^2*M^(6*d+3) ∧
    ‖Y.eval u / X.eval u‖ ≤ (d+1:ℕ)^2*M^(6*d+3) := by
  have h := root_size big hp hn hl hu
  have h1 := div_cert hy he (eval_size big hX h) (eval_size big hF h) hi
  have h2 := div_cert hx he (eval_size big hY h) (eval_size big hB h) hi
  have hQ : (((d+1:ℕ):ℝ)*M*(M^3)^d)^2*M = (d+1:ℕ)^2*M^(6*d+3) := by
    push_cast; rw [pow_add,show 6*d= (3*d)*2 by omega,pow_mul,← pow_mul]; ring
  exact ⟨h1.trans_eq hQ,h2.trans_eq hQ⟩

end Complex
end Erdos104.SlopeCertificate
