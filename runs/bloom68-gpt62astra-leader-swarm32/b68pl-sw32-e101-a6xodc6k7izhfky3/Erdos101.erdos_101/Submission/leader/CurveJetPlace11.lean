import FormalConjecturesUtil
import Submission.TauCeti.FieldTheory.FunctionField.Divisor.ProductFormula

/-!
The dual-number jet at an arbitrary place of a one-variable function
field. One need not show a chosen rational derivation preserves the whole
valuation ring: restrict to functions at which both value and derivative
are regular. A character on the coordinate ring of a nonconstant family
always extends to reduction at a place, without any generic-point loss.
-/
namespace Erdos101.CurveJetPlace

open TauCeti TrivSqZeroExt

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

noncomputable def specialize [IsAlgClosed k] (hF : IsFunctionField k F) (P : Place k F) :
    P.integers →ₐ[k] k :=
  (P.residueFieldEquivOfDegreeEqOne (P.degree_eq_one_of_isAlgClosed_of_isFunctionField hF)).symm.toAlgHom.comp
    (IsScalarTower.toAlgHom k P.integers P.ResidueField)

lemma spec_zero_iff [IsAlgClosed k] (hF : IsFunctionField k F) (P : Place k F) (w : P.integers) :
    specialize hF P w = 0 ↔ P.valuation (w:F) < 1 := by
  let e := (P.residueFieldEquivOfDegreeEqOne (P.degree_eq_one_of_isAlgClosed_of_isFunctionField hF)).symm
  change e (IsLocalRing.residue P.integers w) = 0 ↔ _
  exact (map_eq_zero_iff e e.injective).trans P.residue_eq_zero_iff_valuation_lt_one

/-- An arbitrary k-point of a nonconstant affine coordinate algebra can
be reached by a *single* place simultaneously on all its generators. -/
theorem character_place [IsAlgClosed k] (hF : IsFunctionField k F) (A : Subalgebra k F)
    (η : A →ₐ[k] k) (hnc : RingHom.ker η ≠ ⊥) :
    ∃ (P : Place k F) (hP : ∀ w : A, (w:F) ∈ P.integers),
      ∀ w : A, specialize hF P ⟨w,hP w⟩ = η w := by
  obtain ⟨P,hP,he⟩ := Place.exists_forall_mem_integers_and_valuation_lt_one (R:=A.toSubring)
    hF A.algebraMap_mem (I:=RingHom.ker η) (RingHom.ker_ne_top η) hnc
  refine ⟨P,hP,?_⟩
  intro w
  let z := w-algebraMap k A (η w)
  have hz : z ∈ RingHom.ker η := by simp [z,RingHom.mem_ker]
  have h0 := (spec_zero_iff hF P ⟨z,hP z⟩).mpr (he z hz)
  have eqz : (⟨(z:F),hP z⟩ : P.integers) = ⟨(w:F),hP w⟩ - algebraMap k P.integers (η w) := by
    apply Subtype.ext; rfl
  rw [eqz,map_sub,AlgHom.commutes,Algebra.algebraMap_self_apply, sub_eq_zero] at h0
  exact h0

/-- The restriction to the affine image can be expressed just by its
polynomial vanishing tests. The point may be singular. No exact
irreducible presentation or projection map for the image is required. -/
theorem point_place [IsAlgClosed k] (hF : IsFunctionField k F) {ι : Type*}
    (x : ι → F) (p : ι → k) (ht : ∃ i, x i ≠ algebraMap k F (p i))
    (realizes : ∀ Q : MvPolynomial ι k, MvPolynomial.aeval x Q = 0 → MvPolynomial.aeval p Q = 0) :
    ∃ (P : Place k F) (hP : ∀ i, x i ∈ P.integers), ∀ i, specialize hF P ⟨x i,hP i⟩ = p i := by
  let f := MvPolynomial.aeval (R:=k) x
  let g := MvPolynomial.aeval (R:=k) p
  let e := Ideal.quotientKerAlgEquivOfSurjective f.rangeRestrict_surjective
  let h := Ideal.Quotient.liftₐ (RingHom.ker f.rangeRestrict) g
    (fun Q hQ => realizes Q (congrArg Subtype.val (RingHom.mem_ker.mp hQ)))
  let η := h.comp e.symm.toAlgHom
  have factor (Q) : η (f.rangeRestrict Q) = g Q := by
    have he : e (Ideal.Quotient.mk _ Q) = f.rangeRestrict Q := rfl
    simp only [η,AlgHom.comp_apply,← he, AlgEquiv.coe_toAlgHom, AlgEquiv.symm_apply_apply]
    rfl
  have hn : RingHom.ker η ≠ ⊥ := by
    intro hz
    obtain ⟨i,hi⟩ := ht
    have pair : η (f.rangeRestrict (MvPolynomial.X i)) = η (f.rangeRestrict (MvPolynomial.C (p i))) := by
      rw [factor,factor]; simp [g]
    have eqw := (RingHom.injective_iff_ker_eq_bot η).mpr hz pair
    have := congrArg Subtype.val eqw
    exact hi (by simpa [f, AlgHom.rangeRestrict] using this)
  obtain ⟨P,hP,hs⟩ := character_place hF f.range η hn
  have hxi (i) : x i ∈ f.range := ⟨MvPolynomial.X i,MvPolynomial.aeval_X ..⟩
  refine ⟨P,fun i => hP ⟨_,hxi i⟩,?_⟩
  intro i
  rw [hs (⟨_,hxi i⟩ : f.range)]
  have eqw : (⟨x i,hxi i⟩ : f.range) = f.rangeRestrict (MvPolynomial.X i) := by
    apply Subtype.ext; simp [f,AlgHom.rangeRestrict]
  rw [eqw,factor]; exact MvPolynomial.aeval_X ..

/-- Regularity of a function and of its first derivative, at this one
place, suffices. This algebra need not be preserved by the derivation. -/
noncomputable def jetDomain (P : Place k F) (D : Derivation k F F) : Subalgebra k F where
  carrier := {z | z ∈ P.integers ∧ D z ∈ P.integers}
  algebraMap_mem' c := ⟨P.algebraMap_mem_integers c,by simp⟩
  add_mem' hx hy := ⟨P.integers.toSubring.add_mem hx.1 hy.1, by simpa using P.integers.toSubring.add_mem hx.2 hy.2⟩
  mul_mem' hx hy := ⟨P.integers.toSubring.mul_mem hx.1 hy.1, by
    rw [D.leibniz,smul_eq_mul,smul_eq_mul]
    exact P.integers.toSubring.add_mem (P.integers.toSubring.mul_mem hx.1 hy.2) (P.integers.toSubring.mul_mem hy.1 hx.2)⟩

lemma inv_mem_jetDomain (P : Place k F) (D : Derivation k F F) {z : F}
    (hz : z ∈ jetDomain P D) (hu : P.valuation z = 1) : z⁻¹ ∈ jetDomain P D := by
  have hI : z⁻¹ ∈ P.integers := by simp [P.mem_integers_iff,hu]
  refine ⟨hI,?_⟩
  rw [D.leibniz_inv,smul_eq_mul]
  exact P.integers.toSubring.mul_mem (P.integers.toSubring.neg_mem (P.integers.pow_mem hI 2)) hz.2

noncomputable def locJet [IsAlgClosed k] (hF : IsFunctionField k F) (P : Place k F) (D : Derivation k F F) :
    jetDomain P D →ₐ[k] DualNumber k where
  toFun z := (specialize hF P ⟨(z:F),z.property.1⟩, specialize hF P ⟨D (z:F),z.property.2⟩)
  map_one' := by
    apply TrivSqZeroExt.ext
    · exact map_one _
    · change specialize hF P ⟨D 1,_⟩ = 0
      convert map_zero (specialize hF P) using 2; exact Subtype.ext D.map_one_eq_zero
  map_zero' := by
    apply TrivSqZeroExt.ext
    · exact map_zero _
    · change specialize hF P ⟨D 0,_⟩ = 0
      convert map_zero (specialize hF P) using 2; exact Subtype.ext (map_zero D)
  map_add' x y := by
    apply TrivSqZeroExt.ext
    · exact map_add (specialize hF P) ⟨_,x.property.1⟩ ⟨_,y.property.1⟩
    · let dx : P.integers := ⟨_,x.property.2⟩
      let dy : P.integers := ⟨_,y.property.2⟩
      have eqz : (⟨D ((x:F)+(y:F)),(x+y).property.2⟩ : P.integers) = dx + dy := Subtype.ext (map_add D _ _)
      change specialize hF P _ = specialize hF P dx + specialize hF P dy
      exact (congrArg (specialize hF P) eqz).trans (map_add _ _ _)
  map_mul' x y := by
    apply TrivSqZeroExt.ext
    · exact map_mul (specialize hF P) ⟨_,x.property.1⟩ ⟨_,y.property.1⟩
    · change specialize hF P ⟨D ((x:F)*(y:F)),_⟩ = _ * _ + _ * _
      let x' : P.integers := ⟨(x:F),x.property.1⟩
      let y' : P.integers := ⟨(y:F),y.property.1⟩
      let dx : P.integers := ⟨D (x:F),x.property.2⟩
      let dy : P.integers := ⟨D (y:F),y.property.2⟩
      have eqp : (⟨D ((x:F)*(y:F)),(x*y).property.2⟩ : P.integers) = x'*dy+dx*y' := by
        apply Subtype.ext; dsimp [x',y',dx,dy]; rw [D.leibniz,smul_eq_mul,smul_eq_mul,mul_comm (y:F)]
      rw [eqp,map_add,map_mul,map_mul]; rfl
  commutes' c := by
    apply TrivSqZeroExt.ext
    · exact (specialize hF P).commutes c
    · change specialize hF P ⟨D (algebraMap k F c),_⟩ = 0
      convert map_zero (specialize hF P) using 2; exact Subtype.ext (D.map_algebraMap c)

open AlgebraicGeometry

/-- A common pole divisor for a finite linear catalogue over the constants. -/
lemma catalogue_divisor (hF : IsFunctionField k F) {α : Type*} [Fintype α] (s : α → F) :
    ∃ A : Divisor k F, 0 ≤ A ∧ Submodule.span k (Set.range s) ≤ riemannRochSpace A := by
  classical
  let d (i : α) : Divisor k F := if h : s i = 0 then 0 else Divisor.poles hF (Units.mk0 _ h)
  have hnon (i) : 0 ≤ d i := by
    dsimp [d]; split_ifs with h
    · exact le_rfl
    · exact WeilDivisor.isEffective_iff_zero_le.mp (Divisor.isEffective_poles hF _)
  refine ⟨∑ i, d i,Finset.sum_nonneg (fun i _ => hnon i),Submodule.span_le.mpr ?_⟩
  rintro w ⟨i,rfl⟩
  apply riemannRochSpace_mono (Finset.single_le_sum (fun j _ => hnon j) (Finset.mem_univ i) : d i ≤ _)
  by_cases hi : s i = 0
  · simp [hi]
  · let u := Units.mk0 _ hi
    change (u:F) ∈ _
    apply (mem_riemannRochSpace_units_iff hF).2
    simp only [d,u,dif_neg hi,← Divisor.zeros_sub_poles,sub_add_cancel]
    exact WeilDivisor.isEffective_iff_zero_le.mp (Divisor.isEffective_zeros hF _)

lemma mul_rr {A B : Divisor k F} {u v : F} (hu : u ∈ riemannRochSpace A) (hv : v ∈ riemannRochSpace B) :
    u*v ∈ riemannRochSpace (A+B) := by
  intro P
  rw [map_mul,WeilDivisor.coeff_add,WithZero.exp_add]
  exact mul_le_mul' (hu P) (hv P)

lemma good_ord_card (hF : IsFunctionField k F) (A : Divisor k F) (ha : 0 ≤ A) :
    (A.support.card : ℤ) ≤ Divisor.degree A := by
  classical
  rw [Divisor.degree_eq_sum_support]
  calc
    (A.support.card : ℤ) = ∑ _ ∈ A.support, (1:ℤ) := by simp
    _ ≤ _ := Finset.sum_le_sum fun p hp => by
      have h₁ : A p ≠ 0 := Finsupp.mem_support_iff.mp hp
      have h₂ : 0 ≤ A p := ha p
      have h₃ : (1:ℤ) ≤ p.degree := by exact_mod_cast p.one_le_degree_of_isFunctionField hF
      exact one_le_mul_of_one_le_of_one_le (by omega) h₃

lemma zeros_bound (hF : IsFunctionField k F) (A : Divisor k F) (ha : 0 ≤ A)
    {z : Fˣ} (hz : (z:F) ∈ riemannRochSpace A) :
    ((Divisor.zeros hF z).support.card : ℤ) ≤ Divisor.degree A := by
  have hP : Divisor.poles hF z ≤ A := by
    rw [WeilDivisor.le_iff]; intro P
    rw [Divisor.coeff_poles, sup_le_iff]
    have h := (mem_riemannRochSpace_iff_neg_le_ord z.ne_zero).mp hz P
    exact ⟨by omega,ha P⟩
  have h0 := Divisor.degree_principal hF z
  rw [← Divisor.zeros_sub_poles, Divisor.degree_sub] at h0
  exact (good_ord_card hF _ (WeilDivisor.isEffective_iff_zero_le.mp (Divisor.isEffective_zeros hF _))).trans
    ((show Divisor.degree (Divisor.zeros hF z) = _ by exact sub_eq_zero.mp h0).le.trans
       (Divisor.degree_le_of_le hP))

lemma regular_outside {A : Divisor k F} {z : F} {P : Place k F}
    (hz : z ∈ riemannRochSpace A) (hP : P ∉ A.support) : z ∈ P.integers := by
  have h0 : A.coeff P = 0 := Finsupp.notMem_support_iff.mp hP
  exact P.mem_integers_iff.mpr (by simpa [h0] using hz P)

lemma unit_outside (hF : IsFunctionField k F) {A : Divisor k F} {z : Fˣ} {P : Place k F}
    (hz : (z:F) ∈ riemannRochSpace A) (hP : P ∉ A.support) (hpz : P ∉ (Divisor.zeros hF z).support) :
    P.valuation (z:F) = 1 := by
  have hu := P.mem_integers_iff_ord_nonneg.mp (regular_outside hz hP)
  have hn : ¬0 < P.ord (z:F) := fun h => hpz ((Divisor.mem_support_zeros_iff hF).mpr h)
  rw [P.valuation_eq_exp_neg_ord z.ne_zero,show P.ord (z:F) = 0 by omega]; simp

/-- For any single homogeneous trajectory with sections `a,b,c` drawn
from a fixed catalogue of regularity-size `A`, there are at most
`4*deg A` exceptional places. Off them the affine chart `(a/c,b/c)` is
regular, its derivative is regular, and the horizontal first jet is
nonzero. No bound on the number of trajectories is used. -/
theorem exceptional_row [IsAlgClosed k] (hF : IsFunctionField k F) (A : Divisor k F) (hA : 0 ≤ A)
    (D : Derivation k F F) (a b c : F) (hc : c ≠ 0)
    (ha : a ∈ riemannRochSpace A) (hb : b ∈ riemannRochSpace A) (hcA : c ∈ riemannRochSpace A)
    (hDa : D a ∈ riemannRochSpace A) (hDb : D b ∈ riemannRochSpace A) (hDc : D c ∈ riemannRochSpace A)
    (hDx : D (a/c) ≠ 0) : ∃ bad : Finset (Place k F), (bad.card : ℤ) ≤ 4 * Divisor.degree A ∧
     ∀ P ∉ bad, ∃ (hx : a/c ∈ jetDomain P D) (_hy : b/c ∈ jetDomain P D),
       ((locJet hF P D) ⟨a/c,hx⟩).snd ≠ 0 := by
  classical
  let n := c*D a-a*D c
  have hn : n ≠ 0 := by
    intro h; apply hDx; simp [D.leibniz_div,smul_eq_mul,←show n=c*D a-a*D c by rfl,h]
  let un := Units.mk0 _ hn
  let uc := Units.mk0 _ hc
  have hN : (un:F) ∈ riemannRochSpace (A+A) := by
    change c*D a-a*D c ∈ _
    exact (riemannRochSpace (A+A)).sub_mem (mul_rr hcA hDa) (mul_rr ha hDc)
  let Z := fun u : Fˣ => (Divisor.zeros hF u).support
  refine ⟨A.support ∪ Z uc ∪ Z un,?_,?_⟩
  · have h₁ := good_ord_card hF A hA
    have h₂ := zeros_bound hF A hA (z:=uc) hcA
    have h₃ := zeros_bound hF (A+A) (add_nonneg hA hA) hN
    rw [Divisor.degree_add] at h₃
    have h₄ := Finset.card_union_le A.support (Z uc)
    have h₅ := Finset.card_union_le (A.support ∪ Z uc) (Z un)
    change (((Z uc).card : ℤ) ≤ _) at h₂
    change (((Z un).card : ℤ) ≤ _) at h₃
    omega
  · intro P hP
    simp only [Finset.mem_union,not_or] at hP
    obtain ⟨⟨ht,htc⟩,htn⟩ := hP
    have ht₂ : P ∉ (A+A).support := by
      have : A P = 0 := Finsupp.notMem_support_iff.mp ht
      exact Finsupp.notMem_support_iff.mpr (by simp [this])
    have vc : P.valuation c = 1 := unit_outside hF (z:=uc) hcA ht htc
    have vn : P.valuation n = 1 := unit_outside hF hN ht₂ htn
    have aa : a ∈ jetDomain P D := ⟨regular_outside ha ht,regular_outside hDa ht⟩
    have bb : b ∈ jetDomain P D := ⟨regular_outside hb ht,regular_outside hDb ht⟩
    have cc : c ∈ jetDomain P D := ⟨regular_outside hcA ht,regular_outside hDc ht⟩
    have ci : c⁻¹ ∈ jetDomain P D := inv_mem_jetDomain P D cc vc
    have hx : a/c ∈ jetDomain P D := by rw [div_eq_mul_inv]; exact (jetDomain P D).mul_mem aa ci
    have hy : b/c ∈ jetDomain P D := by rw [div_eq_mul_inv]; exact (jetDomain P D).mul_mem bb ci
    refine ⟨hx,hy,?_⟩
    change specialize hF P ⟨D (a/c),hx.2⟩ ≠ 0
    rw [ne_eq,spec_zero_iff]
    have q : D (a/c) = c⁻¹ ^ 2 * n := by rw [D.leibniz_div]; rfl
    change ¬ P.valuation (D (a/c)) < 1
    rw [q,map_mul,map_pow,map_inv₀,vc,vn]; simp


/-- If all homogeneous coordinates lie in the constant-linear span of one
finite catalogue `s`, the exceptional cardinality is *uniform over the entire
span*, not just over a specified set of labels or coefficient choices. -/
theorem uniform_critical [IsAlgClosed k] (hF : IsFunctionField k F) (D : Derivation k F F)
    {ι : Type*} [Fintype ι] (s : ι → F) : ∃ C : ℕ, ∀ (a b c : F),
    a ∈ Submodule.span k (Set.range s) → b ∈ Submodule.span k (Set.range s) →
    c ∈ Submodule.span k (Set.range s) → c ≠ 0 → D (a/c) ≠ 0 →
    ∃ bad : Finset (Place k F), bad.card ≤ C ∧ ∀ P ∉ bad,
      ∃ (hx : a/c ∈ jetDomain P D) (_ : b/c ∈ jetDomain P D),
       ((locJet hF P D) ⟨a/c,hx⟩).snd ≠ 0 := by
  let t : Sum ι ι → F := Sum.elim s (fun i => D (s i))
  obtain ⟨A,hA,hspan⟩ := catalogue_divisor hF t
  have base : Submodule.span k (Set.range s) ≤ riemannRochSpace A := by
    refine (Submodule.span_mono (fun x hx => ?_)).trans hspan
    obtain ⟨i,rfl⟩ := hx; exact ⟨Sum.inl i,rfl⟩
  have deriv : Submodule.span k (Set.range s) ≤ (riemannRochSpace A).comap D.toLinearMap := by
    apply Submodule.span_le.mpr; rintro _ ⟨i,rfl⟩
    exact hspan (Submodule.subset_span (Set.mem_range_self (Sum.inr i) : t (.inr i) ∈ Set.range t))
  refine ⟨(4*Divisor.degree A).toNat,?_⟩
  intro a b c ha hb hc h0 h'
  obtain ⟨Q,hQ,hh⟩ := exceptional_row hF A hA D a b c h0 (base ha) (base hb) (base hc)
    (deriv ha) (deriv hb) (deriv hc) h'
  exact ⟨Q,by omega,hh⟩

end Erdos101.CurveJetPlace
#print axioms Erdos101.CurveJetPlace.locJet
#print axioms Erdos101.CurveJetPlace.point_place

#print axioms Erdos101.CurveJetPlace.exceptional_row

#print axioms Erdos101.CurveJetPlace.uniform_critical
