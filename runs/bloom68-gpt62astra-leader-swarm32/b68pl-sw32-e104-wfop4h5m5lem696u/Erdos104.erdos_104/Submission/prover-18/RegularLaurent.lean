import FormalConjecturesUtil

/-! # Regularity of a scalar Laurent vector field preserving an affine ring

In residue characteristic zero, `γ d/dT` has no vector-field pole above an affine
subring `A` when it preserves `A` and the fraction field of `A` has full value
group. The proof iterates the order-lowering operation and uses well-foundedness.
-/

open HahnSeries
open scoped LaurentSeries

namespace Erdos104.LocalDeriv
variable {k : Type*} [Field k] [CharZero k]

omit [CharZero k] in
/-- Coefficient description of the ordinary formal derivative with integral exponents. -/
theorem coeff_diff (f : LaurentSeries k) (m : ℤ) :
    ((LaurentSeries.derivative k) f).coeff m = ((m+1:ℤ):k) * f.coeff (m+1) := by
  simp [zsmul_eq_mul]

/-- The coefficient of the derivative at the expected order is nonzero
provided the original order is nonzero. -/
theorem diff_coeff_ne {f : LaurentSeries k} (hm : f.order ≠ 0) :
    ((LaurentSeries.derivative k) f).coeff (f.order-1) ≠ 0 := by
  have hf : f ≠ 0 := by rintro rfl; exact hm (by simp)
  rw [coeff_diff,sub_add_cancel]
  exact mul_ne_zero (Int.cast_ne_zero.mpr hm) (coeff_order_eq_zero.not.mpr hf)

theorem order_diff {f : LaurentSeries k} (hm : f.order ≠ 0) :
    ((LaurentSeries.derivative k) f).order = f.order - 1 := by
  have hd := diff_coeff_ne hm
  apply le_antisymm (order_le_of_coeff_ne_zero hd)
  apply (le_order_iff_forall (ne_zero_of_coeff_ne_zero hd)).mpr
  intro m h
  rw [coeff_diff,coeff_eq_zero_of_lt_order (show m+1 < f.order by omega),mul_zero]

/-- The logarithmic derivative `T·f'` has coefficient `m·fₘ` at every `m`. -/
noncomputable def euler (f : LaurentSeries k) : LaurentSeries k := single (1:ℤ) 1 * LaurentSeries.derivative k f

omit [CharZero k] in
theorem coeff_euler (f : LaurentSeries k) (m : ℤ) :
    (euler f).coeff m = (m : k)*f.coeff m := by
  simp only [euler,coeff_single_mul,one_mul,coeff_diff,sub_add_cancel]

omit [CharZero k] in
/-- Precise additive leading-form version of the Euler secant formula, valid
also at order 0 (`h.order = 0` alone does not give a nonzero leading derivative). -/
theorem euler_cancellation (h : LaurentSeries k) (m : ℤ) (hm : m ≤ h.order) :
    (m : WithTop ℤ) < (euler h - single (0:ℤ) (m:k)*h).orderTop := by
  apply lt_of_lt_of_le (b := (((m+1:ℤ) : WithTop ℤ))) (WithTop.coe_lt_coe.mpr (by omega))
  rw [le_orderTop_iff_forall]
  intro j hj
  have hle : j ≤ m := by have := WithTop.coe_lt_coe.mp hj; omega
  rw [coeff_sub',Pi.sub_apply,coeff_euler,coeff_single_mul,sub_zero,sub_eq_zero]
  rcases hle.lt_or_eq with hlt|rfl
  · rw [coeff_eq_zero_of_lt_order (hlt.trans_le hm)]; simp
  · rfl

omit [CharZero k] in
lemma support_euler_subset (f : LaurentSeries k) : (euler f).support ⊆ f.support := by
  intro i h hi
  exact h (by rw [coeff_euler,hi,mul_zero])

omit [CharZero k] in
/-- Formal product rule for the Euler operator, via the convolution antidiagonal. -/
theorem euler_mul (f g : LaurentSeries k) : euler (f*g) = f*euler g + g*euler f := by
  ext m
  rw [coeff_euler,mul_comm g (euler f),coeff_add',Pi.add_apply,
    coeff_mul_right' g.isPWO_support (support_euler_subset g),
    coeff_mul_left' f.isPWO_support (support_euler_subset f), coeff_mul,
    Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro ⟨i,j⟩ hij
  obtain ⟨_,_,rfl⟩ := Finset.mem_antidiagonal.mp hij
  simp only [Int.cast_add,coeff_euler]; ring

attribute [local instance 2000] Algebra.toModule
attribute [local instance 2000] Algebra.toSMul

omit [CharZero k] in
/-- Ordinary Laurent differentiation really is a derivation. -/
noncomputable def derivation : Derivation k (LaurentSeries k) (LaurentSeries k) where
  toFun f := (LaurentSeries.derivative k) f
  map_add' f g := map_add _ _ _
  map_smul' c f := by
    ext i
    simp [Algebra.smul_def, LaurentSeries.algebraMap_apply, C_apply]
  map_one_eq_zero' := by
    change LaurentSeries.derivative k (1 : LaurentSeries k) = 0
    ext i
    rw [coeff_diff]
    by_cases hj : i+1=0
    · rw [hj]; simp
    · rw [← single_zero_one,coeff_single_of_ne hj,mul_zero,coeff_zero]
  leibniz' f g := by
    have he := euler_mul f g
    simp only [euler] at he
    apply mul_left_cancel₀ (single_ne_zero (one_ne_zero : (1:k) ≠ 0) (a := (1:ℤ)))
    change _ * (LaurentSeries.derivative k) (f*g) = _ *
      (f * (LaurentSeries.derivative k) g + g * (LaurentSeries.derivative k) f)
    linear_combination he

omit [CharZero k] in
/-- The Euler secant at two distinct Laurent jets has residue exactly their
contact order: after subtracting that constant it has strictly positive order. -/
theorem euler_secant (f g : LaurentSeries k) (hfg : f ≠ g) :
    0 < ((euler f - euler g)/(f-g) - single (0:ℤ) ((f-g).order:k)).orderTop := by
  let m := (f-g).order
  let z := (euler f - euler g)/(f-g) - single (0:ℤ) (m:k)
  change 0 < z.orderTop
  rcases eq_or_ne z 0 with hz|hz
  · simp [hz]
  have hr : euler (f-g) = euler f-euler g := by simp [euler,mul_sub]
  have h := euler_cancellation (f-g) m le_rfl
  have hfgn := sub_ne_zero.mpr hfg
  have hz' : z * (f-g) = euler (f-g) - single (0:ℤ) (m:k)*(f-g) := by
    dsimp only [z]; rw [sub_mul,div_mul_cancel₀ _ hfgn,hr]
  rw [← hz',←order_eq_orderTop_of_ne_zero (mul_ne_zero hz hfgn),WithTop.coe_lt_coe,
    order_mul hz hfgn] at h
  rw [← order_eq_orderTop_of_ne_zero hz,←WithTop.coe_zero,WithTop.coe_lt_coe]
  change (f-g).order < z.order + (f-g).order at h
  omega

/-- A derivation into a vector space that vanishes on some generators also
vanishes on their relative algebraic closure (in characteristic zero). -/
theorem vanish_algebraic {E M : Type*} [Field E] [CharZero E] [Algebra k E]
    [AddCommGroup M] [Module k M] [Module E M]
    {D : Derivation k E M} {S : Set E} (hS : ∀ x ∈ S, D x = 0)
    {y : E} (hy : IsAlgebraic (IntermediateField.adjoin k S) y) : D y = 0 := by
  let F := IntermediateField.adjoin k S
  have hc (c : F) : D (algebraMap F E c) = 0 := by
    change D (c:E) = 0
    apply IntermediateField.adjoin_induction k (p := fun x _ => D x = 0) hS D.map_algebraMap
      (fun a b _ _ ha hb => by simp [ha,hb]) _ (fun a b _ _ ha hb => by simp [ha,hb]) c.property
    intro x _ hx
    rcases eq_or_ne x 0 with rfl|hn
    · simp
    have hi := D.leibniz x x⁻¹
    rw [mul_inv_cancel₀ hn,D.map_one_eq_zero,hx,smul_zero,add_zero] at hi
    exact (smul_eq_zero.mp hi.symm).resolve_left hn
  have chain (p : Polynomial F) : D (Polynomial.aeval y p) = Polynomial.aeval y p.derivative • D y := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp [hp,hq,add_smul]
    | monomial n c => simp [Polynomial.derivative_monomial,Polynomial.aeval_monomial,
        ← Nat.cast_smul_eq_nsmul E,mul_smul]
                      exact Or.inr (hc _)
  have h := chain (minpoly F y)
  rw [minpoly.aeval,map_zero] at h
  exact (smul_eq_zero.mp h.symm).resolve_left
    ((minpoly.irreducible hy.isIntegral).separable.aeval_derivative_ne_zero (minpoly.aeval F y))

/-- Derivations of an algebraic curve field are scalar Laurent differentiation
on germs. Here `x` is any separating parameter whose formal derivative is nonzero. -/
theorem scalar_laurent {E : Type*} [Field E] [CharZero E] [Algebra k E]
    [Algebra E (LaurentSeries k)] [IsScalarTower k E (LaurentSeries k)]
    (D : Derivation k E (LaurentSeries k)) (x : E)
    (hx : LaurentSeries.derivative k (algebraMap E (LaurentSeries k) x) ≠ 0)
    (hdim : ∀ y : E, IsAlgebraic (IntermediateField.adjoin k ({x}:Set E)) y) :
    ∃ γ : LaurentSeries k, ∀ y : E,
      D y = γ * LaurentSeries.derivative k (algebraMap E (LaurentSeries k) y) := by
  let d₀ := (derivation (k:=k)).compAlgebraMap E
  let γ : LaurentSeries k := D x / (d₀ x)
  refine ⟨γ, fun y => ?_⟩
  have hx' : d₀ x ≠ 0 := hx
  have hγ : γ * d₀ x = D x := div_mul_cancel₀ _ hx'
  let V := D - γ • d₀
  have hV (a) (ha : a ∈ ({x}:Set E)) : V a = 0 := by
    rw [Set.mem_singleton_iff] at ha
    subst a
    change D x - γ * d₀ x = 0
    rw [hγ,sub_self]
  exact sub_eq_zero.mp (vanish_algebraic hV (hdim y))

/-- For a negative-order multiplier `γ`, all orders occurring in a regular
`γ d/dT`-stable subring must be multiples of the order drop `1 - ord γ`.
The result even holds for an arbitrary invariant subset. -/
theorem dvd_order_of_stable (A : Set (LaurentSeries k))
    (hA : ∀ f ∈ A, 0 ≤ f.order) (γ : LaurentSeries k) (hγ : γ.order < 0)
    (hstable : ∀ f ∈ A, γ * LaurentSeries.derivative k f ∈ A) :
    ∀ f ∈ A, 1 - γ.order ∣ f.order := by
  have hnz : γ ≠ 0 := by rintro rfl; simp at hγ
  intro f hAf
  generalize hn : f.order.toNat = n
  induction n using Nat.strong_induction_on generalizing f with
  | h n ih =>
    by_contra hm
    have ho : f.order ≠ 0 := fun h => hm (h ▸ dvd_zero _)
    let g := γ * LaurentSeries.derivative k f
    have hg : g ∈ A := hstable _ hAf
    have hrel : g.order = f.order - (1 - γ.order) := by
      dsimp only [g]
      rw [order_mul hnz (ne_zero_of_coeff_ne_zero (diff_coeff_ne ho)),order_diff ho]; omega
    have hfge := hA f hAf
    have hgge := hA g hg
    have hlt : g.order.toNat < n := by omega
    have hd := ih _ hlt g hg rfl
    have hrf : f.order = g.order + (1 - γ.order) := by omega
    exact hm (hrf ▸ dvd_add hd (dvd_refl _))

/-- A stable regular subring `A` of `k((T))` whose fraction field has full
value group admits no scalar-field pole. Fullness is witnessed by `f/g`
of order one, written additively. -/
theorem order_nonneg_of_stable (A : Subring (LaurentSeries k))
    (hA : ∀ f ∈ A, 0 ≤ f.order) (γ : LaurentSeries k)
    (hstable : ∀ f ∈ A, γ * LaurentSeries.derivative k f ∈ A)
    (hfull : ∃ f ∈ A, ∃ g ∈ A, f.order - g.order = 1) :
    0 ≤ γ.order := by
  by_contra! hn
  obtain ⟨f,hf,g,hg,ho⟩ := hfull
  have hd := dvd_order_of_stable (A:Set (LaurentSeries k)) hA γ hn hstable
  have hd' := dvd_sub (hd f hf) (hd g hg)
  rw [ho] at hd'
  have hle := Int.le_of_dvd (by omega : (0:ℤ) < 1) hd'
  omega

/-- Completed affine-place interface: `D` is an abstract derivation on the
curve field with germ-valued outputs, the affine observables are stable, and
some quotient of such observables is a local uniformizer. Then `D` is scalar
Laurent differentiation with a *regular* multiplier, including at singular
affine images of the chosen place. -/
theorem regular_scalar {E : Type*} [Field E] [CharZero E] [Algebra k E]
    [Algebra E (LaurentSeries k)] [IsScalarTower k E (LaurentSeries k)]
    (D : Derivation k E (LaurentSeries k)) (x : E)
    (hx : (algebraMap E (LaurentSeries k) x).order ≠ 0)
    (hdim : ∀ y : E, IsAlgebraic (IntermediateField.adjoin k ({x}:Set E)) y)
    (A : Subring E) (hreg : ∀ f ∈ A, 0 ≤ (algebraMap E (LaurentSeries k) f).order)
    (hstab : ∀ f ∈ A, ∃ g ∈ A, algebraMap E (LaurentSeries k) g = D f)
    (hfull : ∃ a ∈ A, ∃ b ∈ A,
      (algebraMap E (LaurentSeries k) a).order - (algebraMap E (LaurentSeries k) b).order = 1) :
    ∃ γ : LaurentSeries k, 0 ≤ γ.order ∧ ∀ y : E,
      D y = γ * LaurentSeries.derivative k (algebraMap E (LaurentSeries k) y) := by
  obtain ⟨γ,hγ⟩ := scalar_laurent D x (ne_zero_of_coeff_ne_zero (diff_coeff_ne hx)) hdim
  refine ⟨γ,order_nonneg_of_stable (A.map (algebraMap E (LaurentSeries k))) ?_ _ ?_ ?_,hγ⟩
  · rintro _ ⟨f,hf,rfl⟩; exact hreg f hf
  · rintro _ ⟨f,hf,rfl⟩
    obtain ⟨g,hg,he⟩ := hstab f hf
    exact ⟨g,hg,he.trans (hγ f)⟩
  · obtain ⟨f,hf,g,hg,hfg⟩ := hfull
    exact ⟨_,⟨f,hf,rfl⟩,_,⟨g,hg,rfl⟩,hfg⟩

end Erdos104.LocalDeriv
