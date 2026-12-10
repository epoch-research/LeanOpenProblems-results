import FormalConjecturesUtil

/-! # Bounded carriers after subtracting a midpoint

One point of the three-element ordinate menu is on the carrier.  Pulling back its equation
under all three possibilities produces an equation for the actual, centered point.  All
coefficients belong to the same ground field; the nonzero polynomial and its degree bound do
not depend on the point, the ambient field, or the specialization at which it is tested.
-/

noncomputable section
open MvPolynomial
namespace Erdos104.MidpointChart

abbrev P (k : Type*) [CommSemiring k] := MvPolynomial (Fin 2) k

variable {k : Type*} [Field k]

def at₂ {E : Type*} [CommSemiring E] (f : k →+* E) (x y : E) (p : P k) : E :=
  p.eval₂ f ![x,y]

theorem exp_bound (p : P k) {e : Fin 2 →₀ ℕ} (he : e ∈ p.support) :
    e 0 + e 1 ≤ p.totalDegree := by
  have h := le_totalDegree he
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at h
  exact h

/-- The chart $(x,y)\mapsto(x+h,g+sy+c/x)$, with denominators cleared.  The extra
power of `X 0` makes evaluation compatible with *totalized* division at `x=0` too. -/
noncomputable def pull (p : P k) (h g s c : k) : P k :=
  ∑ e ∈ p.support, C (p.coeff e) * (X 0 + C h)^(e 0) *
    (X 0 * (C g + C s * X 1) + C c)^(e 1) * X 0^(p.totalDegree+1-e 1)

lemma pull_eval {E : Type*} [Field E] (f : k →+* E) (p : P k) (h g s c : k) (x y : E) :
    at₂ f x y (pull p h g s c) = x^(p.totalDegree+1) * at₂ f (x+f h) (f g+f s*y+f c/x) p := by
  classical
  unfold at₂ pull
  simp only [eval₂_sum, eval₂_mul, eval₂_add, eval₂_pow, eval₂_C, eval₂_X,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [eval₂_eq', Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have hm' : m 1 ≤ p.totalDegree := (Nat.le_add_left ..).trans (exp_bound p hm)
  by_cases hx : x=0
  · subst x
    have hn : p.totalDegree+1-m 1 ≠ 0 := by omega
    simp [hn]
  · have hh : x*(f g+f s*y)+f c=x*(f g+f s*y+f c/x) := by field_simp
    rw [hh, mul_pow]
    have hd : x^(m 1)*x^(p.totalDegree+1-m 1)=x^(p.totalDegree+1) := by
      rw [← pow_add]; congr 1; omega
    rw [← hd]
    ring

lemma pull_degree (p : P k) (h g s c : k) : (pull p h g s c).totalDegree ≤ 2*p.totalDegree+1 := by
  classical
  apply totalDegree_finsetSum_le
  intro e he
  have hzx : ((X 0 : P k) + C h).totalDegree ≤ 1 :=
    (totalDegree_add ..).trans (by simp)
  have hsy : ((C s : P k) * X 1).totalDegree ≤ 1 := (totalDegree_mul ..).trans (by simp)
  have hy : ((C g : P k) + C s * X 1).totalDegree ≤ 1 := (totalDegree_add ..).trans (by simp [hsy])
  have hxy : ((X 0 : P k) * (C g + C s * X 1)).totalDegree ≤ 2 :=
    (totalDegree_mul ..).trans (by simp only [totalDegree_X]; omega)
  have hy₂ : ((X 0 : P k) * (C g + C s * X 1) + C c).totalDegree ≤ 2 :=
    (totalDegree_add ..).trans (by simp [hxy])
  have a := (totalDegree_pow (X 0 + C h : P k) (e 0)).trans (Nat.mul_le_mul_left _ hzx)
  have b := (totalDegree_pow (X 0 * (C g + C s * X 1) + C c : P k) (e 1)).trans (Nat.mul_le_mul_left _ hy₂)
  refine (totalDegree_mul ..).trans ?_
  apply (Nat.add_le_add_right (totalDegree_mul ..) _).trans
  apply (Nat.add_le_add_right (Nat.add_le_add_right (totalDegree_mul ..) _) _).trans
  simp only [totalDegree_C, zero_add, totalDegree_X_pow]
  have hab := exp_bound p he
  omega

/-- Clearing the poles has not annihilated a nonzero carrier. -/
theorem pull_ne [Infinite k] {p : P k} (hp : p ≠ 0) (h g s c : k) (hs : s ≠ 0) :
    pull p h g s c ≠ 0 := by
  classical
  intro eqn
  apply hp
  let box : Fin 2 → Set k := ![({h}ᶜ : Set k), Set.univ]
  refine funext_set box (fun j => ?_) (fun a ha => ?_)
  · fin_cases j
    · exact (Set.finite_singleton h).infinite_compl
    · exact Set.infinite_univ
  · have h₀ : a 0 ≠ h := by simpa [box] using ha 0 (Set.mem_univ _)
    let x : k := a 0 - h
    let y : k := (a 1 - g - c / x) / s
    have hx : x ≠ 0 := sub_ne_zero.mpr h₀
    have hx' : x+h=a 0 := sub_add_cancel _ _
    have hy : g+s*y+c/x=a 1 := by dsimp only [y]; field_simp [hs, hx]; ring
    have H := pull_eval (RingHom.id k) p h g s c x y
    simp only [eqn, at₂, eval₂_zero, RingHom.id_apply, hx', hy, zero_eq_mul] at H
    have Hv := H.resolve_left (pow_ne_zero _ hx)
    have heq : ![a 0, a 1] = a := by ext j; fin_cases j <;> rfl
    simpa [heq] using Hv

/-- A single equation covers all three reflected types, even if their choice varies with the site. -/
noncomputable def menuPoly (p : P k) (h g : k) : P k :=
  pull p h g 1 0 * pull p h g (-1) 0 * pull p h g (-1) 2

lemma menu_ne [Infinite k] {p : P k} (hp : p ≠ 0) (h g : k) : menuPoly p h g ≠ 0 :=
  mul_ne_zero (mul_ne_zero (pull_ne hp h g 1 0 one_ne_zero) (pull_ne hp h g (-1) 0 (by simp)))
    (pull_ne hp h g (-1) 2 (by simp))

lemma menu_degree (p : P k) (h g : k) : (menuPoly p h g).totalDegree ≤ 6*p.totalDegree+3 := by
  refine (totalDegree_mul ..).trans ?_
  apply (Nat.add_le_add_right (totalDegree_mul ..) _).trans
  have h₁ := pull_degree p h g 1 0
  have h₂ := pull_degree p h g (-1) 0
  have h₃ := pull_degree p h g (-1) 2
  omega

/-- The menu in the *uncentered* coordinates, using the conjugate pair directly. -/
def Candidate {E : Type*} [Field E] (f : k →+* E) (p : P k) (z w z' w' : E) : Prop :=
  at₂ f z w p = 0 ∨ at₂ f z w' p = 0 ∨ at₂ f z (w' + 4/(z-z')) p = 0

/-- A static point satisfies the translated menu without requiring a conjugate. -/
lemma menu_static {E : Type*} [Field E] (f : k →+* E) {p : P k} (h g : k)
    {z w : E} (hp : at₂ f z w p=0) : at₂ f (z-f h) (w-f g) (menuPoly p h g)=0 := by
  have ha : at₂ f (z-f h) (w-f g) (pull p h g 1 0)=0 := by
    simp [pull_eval, hp]
  unfold menuPoly at₂
  unfold at₂ at ha
  rw [eval₂_mul, eval₂_mul, ha, zero_mul, zero_mul]

lemma menu_partner {E : Type*} [Field E] [CharZero E] (f : k →+* E) {p : P k} (h g : k)
    {z w z' w' : E} (hz : z+z'=2*f h) (hw : w+w'=2*f g)
    (hp : Candidate f p z w z' w') : at₂ f (z-f h) (w-f g) (menuPoly p h g)=0 := by
  have hw' : f g - (w-f g) = w' := by linear_combination -hw
  have hz' : z-z'=2*(z-f h) := by linear_combination -hz
  have hden : (2 : E)/(z-f h) = 4/(z-z') := by
    rw [hz']; by_cases h₀ : z-f h=0
    · simp [h₀]
    · field_simp; ring
  rcases hp with h₁ | h₂ | h₃
  · exact menu_static _ _ _ h₁
  · have ha : at₂ f (z-f h) (w-f g) (pull p h g (-1) 0)=0 := by
      simp only [pull_eval, sub_add_cancel, map_neg, map_one, neg_one_mul, ← sub_eq_add_neg,
        hw', map_zero, zero_div, add_zero, h₂, mul_zero]
    unfold menuPoly at₂
    unfold at₂ at ha
    rw [eval₂_mul, eval₂_mul, ha, mul_zero, zero_mul]
  · have ha : at₂ f (z-f h) (w-f g) (pull p h g (-1) 2)=0 := by
      have hh : f 2 = 2 := by calc f 2 = f (1+1) := by norm_num
                                     _ = 1+1 := by rw [map_add, map_one]
                                     _ = 2 := by norm_num
      simp only [pull_eval, sub_add_cancel, map_neg, map_one, neg_one_mul, ← sub_eq_add_neg,
        hw', hh, hden, h₃, mul_zero]
    unfold menuPoly at₂
    unfold at₂ at ha
    rw [eval₂_mul, ha, mul_zero]

/-- Coefficient tables are row-major in the vertical degree, then the horizontal degree. -/
noncomputable def expn {m : ℕ} (ab : Fin m × Fin m) : Fin 2 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm ![(ab.2.val:ℕ),ab.1.val]

@[simp] lemma expn_zero {m : ℕ} (ab : Fin m × Fin m) : expn ab 0 = ab.2.val := rfl
@[simp] lemma expn_one {m : ℕ} (ab : Fin m × Fin m) : expn ab 1 = ab.1.val := rfl

lemma expn_inj {m : ℕ} : Function.Injective (@expn m) := fun _ _ h =>
  Prod.ext (Fin.ext (Finsupp.ext_iff.mp h 1)) (Fin.ext (Finsupp.ext_iff.mp h 0))

lemma expn_cover {m : ℕ} (p : P k) (hm : p.totalDegree < m) :
    p.support ⊆ Finset.univ.image (@expn m) := by
  classical
  intro e he
  have hd := exp_bound p he
  refine Finset.mem_image.mpr ⟨(⟨e 1,by omega⟩,⟨e 0,by omega⟩),Finset.mem_univ _,?_⟩
  ext j
  fin_cases j <;> rfl

noncomputable def table (p : P k) (m : ℕ) (a b : Fin m) : k := p.coeff (expn (a,b))

lemma table_nonzero {m : ℕ} {p : P k} (hm : p.totalDegree < m) (hp : p ≠ 0) :
    ∃ a b : Fin m, table p m a b ≠ 0 := by
  obtain ⟨e,he⟩ := support_nonempty.mpr hp
  obtain ⟨⟨a,b⟩,_,h⟩ := Finset.mem_image.mp (expn_cover p hm he)
  exact ⟨a,b,by simpa only [table,h] using mem_support_iff.mp he⟩

lemma table_eval {E : Type*} [Field E] {m : ℕ} (f : k →+* E) (x y : E) (p : P k)
    (hm : p.totalDegree < m) :
    (∑ a : Fin m, ∑ b : Fin m, f (table p m a b) * x^b.val * y^a.val) = at₂ f x y p := by
  classical
  unfold at₂
  rw [eval₂_eq']
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  let t := fun e : Fin 2 →₀ ℕ => f (p.coeff e) * (x^(e 0) * y^(e 1))
  change _ = ∑ e ∈ p.support, t e
  have h := Finset.sum_subset (f:=t) (expn_cover p hm) (by
    intro e _ he; simp [t,notMem_support_iff.mp he])
  rw [h,Finset.sum_image expn_inj.injOn,Fintype.sum_prod_type]
  simp [t, table, mul_assoc]

/-- Uniform table wrapper for the constant-midpoint branch of the two-frame argument.
No choice of a common menu type across either the marks or the two times is necessary. -/
noncomputable def centered (p : P k) (h g : k) (D : ℕ) :=
  table (menuPoly p h g) (6*D+4)

lemma centered_ne [Infinite k] {D : ℕ} {p : P k} (hp : p ≠ 0) (hd : p.totalDegree≤D) (h g : k) :
    ∃ a b, centered p h g D a b ≠ 0 := by
  apply table_nonzero _ (menu_ne hp h g)
  have := menu_degree p h g
  omega

lemma centered_eq {E : Type*} [Field E] [CharZero E] (f : k →+* E) {D : ℕ} {p : P k}
    (hd : p.totalDegree≤D) (h g : k) {z w : E}
    (hf : at₂ f z w p=0 ∨ ∃ z' w', z+z'=2*f h ∧ w+w'=2*f g ∧ Candidate f p z w z' w') :
    (∑ a : Fin (6*D+4), ∑ b : Fin (6*D+4), f (centered p h g D a b) * (z-f h)^b.val * (w-f g)^a.val)=0 := by
  have hbound : (menuPoly p h g).totalDegree < 6*D+4 := by have := menu_degree p h g; omega
  rw [centered, table_eval _ _ _ _ hbound]
  rcases hf with hs | ⟨z',w',hz,hw,hf⟩
  · exact menu_static _ _ _ hs
  · exact menu_partner _ _ _ hz hw hf

end Erdos104.MidpointChart
