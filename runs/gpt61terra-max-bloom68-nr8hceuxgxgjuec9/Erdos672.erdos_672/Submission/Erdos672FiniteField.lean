import Submission.Erdos672FiniteArithmetic
import Mathlib

/-!
# Finite-field point count for the (5,5) witness curve

This builds `F = F_7[z]/(z^4+z+1)` from the kernel-checked coordinate
certificate.  It proves the quotient is a field, proves irreducibility,
transports the explicit arithmetic to F, and proves exactly 2,985 affine
solutions to `y^5 = t(t+1)(t+2)(t+3)(t+4)`, as well as five fifth roots
of unity.  The smooth projective compactification and the Frobenius/Jacobian
no-map deduction are standard geometry not formalized in this file.
No assumption from the Erdős specification is used.
-/

set_option maxHeartbeats 0
open Polynomial
namespace Erdos672FiniteField
open Erdos672FiniteVector

noncomputable section
instance : Fact (Nat.Prime 7) := ⟨by decide⟩

def vsub (a b : Vec) : Vec := (a.1-b.1,a.2.1-b.2.1,a.2.2.1-b.2.2.1,a.2.2.2-b.2.2.2)

theorem vsub_eq_zero_iff (a b : Vec) : vsub a b = zvec ↔ a=b := by
  rcases a with ⟨a0,a1,a2,a3⟩
  rcases b with ⟨b0,b1,b2,b3⟩
  simp [vsub,zvec,sub_eq_zero]

theorem veval_sub {R : Type*} [CommRing R] [Algebra (ZMod 7) R] (z : R) (a b : Vec) :
    veval z (vsub a b)=veval z a-veval z b := by
  rcases a with ⟨a0,a1,a2,a3⟩
  rcases b with ⟨b0,b1,b2,b3⟩
  simp only [veval,vsub,map_sub]
  ring

theorem veval_pow5 {R : Type*} [CommRing R] [Algebra (ZMod 7) R]
    (z : R) (hz : z^4+z+1=0) (t : Vec) :
    veval z (pow5 t) = (veval z t)^5 := by
  simp only [pow5, veval_mul z hz]
  ring

theorem veval_nonzero {R : Type*} [CommRing R] [Nontrivial R] [Algebra (ZMod 7) R]
    (z : R) (hz : z^4+z+1=0) (a : Vec) (ha : a ≠ zvec) : veval z a ≠ 0 := by
  have hcert := congrArg (veval z) (nonzero_fermat a ha)
  rw [veval_pow5 z hz, veval_pow480 z hz] at hcert
  have hone : veval z onevec = (1 : R) := by simp [veval,onevec]
  rw [hone] at hcert
  intro hz0
  simp [hz0] at hcert

theorem veval_injective {R : Type*} [CommRing R] [Nontrivial R] [Algebra (ZMod 7) R]
    (z : R) (hz : z^4+z+1=0) : Function.Injective (veval z) := by
  intro a b hab
  by_contra hne
  have hsub : vsub a b ≠ zvec := by simpa [vsub_eq_zero_iff] using hne
  have hnonzero := veval_nonzero z hz (vsub a b) hsub
  apply hnonzero
  rw [veval_sub,hab,sub_self]


def modulusPoly : (ZMod 7)[X] := X^4+X+1

theorem modulus_monic : modulusPoly.Monic := by
  have hdeg : (X+(1 : (ZMod 7)[X])).degree < (4 : WithBot ℕ) := by
    rw [← C_1, degree_X_add_C]
    norm_num
  simpa [modulusPoly, add_assoc] using (monic_X_pow_add (n:=4) hdeg)

theorem modulus_natDegree : modulusPoly.natDegree = 4 := by
  have hdeg : (X+(1 : (ZMod 7)[X])).degree < (X^4 : (ZMod 7)[X]).degree := by
    rw [← C_1, degree_X_add_C, degree_X_pow]
    norm_num
  simpa [modulusPoly, add_assoc, natDegree_X_pow] using (natDegree_add_eq_left_of_degree_lt hdeg)

theorem modulus_ne_zero : modulusPoly ≠ 0 := modulus_monic.ne_zero

theorem modulus_degree_ne_zero : modulusPoly.degree ≠ 0 := by
  rw [degree_eq_natDegree modulus_ne_zero, modulus_natDegree]
  norm_num

abbrev F := AdjoinRoot modulusPoly

noncomputable instance : Nontrivial F := AdjoinRoot.nontrivial modulusPoly modulus_degree_ne_zero

instance : Module.Finite (ZMod 7) F := modulus_monic.finite_adjoinRoot

noncomputable def root : F := AdjoinRoot.root modulusPoly

theorem root_equation : root^4+root+1=0 := by
  have h := AdjoinRoot.eval₂_root modulusPoly
  change Polynomial.eval₂ (AdjoinRoot.of modulusPoly) root (X^4+X+1) = 0 at h
  rw [eval₂_add, eval₂_add, eval₂_pow, eval₂_X, eval₂_one] at h
  exact h

theorem cardinal_F : Nat.card F = 2401 := by
  classical
  letI : Finite F := Module.finite_of_finite (ZMod 7)
  letI : Fintype F := Fintype.ofFinite F
  rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K:=ZMod 7)]
  rw [(AdjoinRoot.powerBasis' modulus_monic).finrank, AdjoinRoot.powerBasis'_dim, modulus_natDegree]
  norm_num

theorem eval_bijective : Function.Bijective (veval root) := by
  classical
  letI : Finite F := Module.finite_of_finite (ZMod 7)
  letI : Fintype F := Fintype.ofFinite F
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨veval_injective root root_equation, ?_⟩
  have hF : Fintype.card F = 2401 := by simpa using cardinal_F
  rw [hF]
  norm_num [Vec]


/-- Every nonzero element of the quotient has 2400th power one; this is
transported from the kernel-checked finite arithmetic certificate. -/
theorem field_fermat (a : F) (ha : a ≠ 0) : a^2400=1 := by
  obtain ⟨v,rfl⟩ := eval_bijective.2 a
  have hv : v ≠ zvec := by
    intro h0
    apply ha
    rw [h0]
    simp [veval,zvec]
  have hcert := congrArg (veval root) (nonzero_fermat v hv)
  rw [veval_pow5 root root_equation, veval_pow480 root root_equation] at hcert
  have hone : veval root onevec = (1 : F) := by simp [veval,onevec]
  rw [hone] at hcert
  simpa [←pow_mul] using hcert

/-- The quotient is a field, proved from the exhaustive certificate without
assuming irreducibility. -/
theorem quotient_isField : IsField F := by
  refine ⟨⟨0,1,zero_ne_one⟩,mul_comm,?_⟩
  intro a ha
  refine ⟨a^2399,?_⟩
  rw [mul_comm,←pow_succ]
  exact field_fermat a ha

theorem modulus_irreducible : Irreducible modulusPoly := by
  apply (Ideal.irreducible_iff_isMaximal_span_singleton modulus_ne_zero).mpr
  apply (Ideal.Quotient.maximal_ideal_iff_isField_quotient (Ideal.span {modulusPoly})).mpr
  exact quotient_isField


instance : Fact (Irreducible modulusPoly) := ⟨modulus_irreducible⟩

noncomputable instance : Finite F := Module.finite_of_finite (ZMod 7)
noncomputable instance : Fintype F := Fintype.ofFinite F

theorem exists_primitive_2400 : ∃ g : F, IsPrimitiveRoot g 2400 := by
  have hcyc : IsCyclic Fˣ := inferInstance
  obtain ⟨u,hu⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp hcyc
  have hu' : orderOf u = 2400 := by rw [hu,Nat.card_units,cardinal_F]
  exact ⟨(u : F), IsPrimitiveRoot.coe_units_iff.mpr (IsPrimitiveRoot.iff_orderOf.mpr hu')⟩

theorem exists_primitive_five : ∃ ζ : F, IsPrimitiveRoot ζ 5 := by
  obtain ⟨g,hg⟩ := exists_primitive_2400
  exact ⟨g^480, hg.pow (by norm_num) (by norm_num : 2400=480*5)⟩

/-- In F_2401, a nonzero element is a fifth power iff its 480th power is one. -/
theorem fifth_power_criterion (x : F) (hx : x ≠ 0) :
    (x^480=1) ↔ ∃ y : F, y^5=x := by
  constructor
  · intro h
    obtain ⟨g,hg⟩ := exists_primitive_2400
    have h480 : IsPrimitiveRoot (g^5) 480 :=
      hg.pow (by norm_num) (by norm_num : 2400=5*480)
    obtain ⟨i,_,hi⟩ := h480.eq_pow_of_pow_eq_one h
    refine ⟨g^i, ?_⟩
    calc
      (g^i)^5 = (g^5)^i := by rw [←pow_mul, ←pow_mul, Nat.mul_comm]
      _ = x := hi
  · rintro ⟨y,rfl⟩
    have hy : y ≠ 0 := by
      intro h0
      apply hx
      simp [h0]
    simpa [←pow_mul] using field_fermat y hy


/-- Nonzero fifth-power fibers have either five elements or none. -/
theorem fifth_fiber_card (x : F) (hx : x ≠ 0) :
    Fintype.card {y : F // y^5=x} = if x^480=1 then 5 else 0 := by
  classical
  obtain ⟨ζ,hζ⟩ := exists_primitive_five
  rw [Fintype.card_subtype]
  have hset : (Finset.univ.filter fun y : F => y^5=x) = nthRootsFinset 5 x := by
    ext y
    simp [Polynomial.mem_nthRootsFinset (by norm_num : 0<5)]
  rw [hset,nthRootsFinset,← Multiset.toFinset_eq (hζ.nthRoots_nodup hx),
    Finset.card_mk,hζ.card_nthRoots]
  rw [← fifth_power_criterion x hx]

theorem zero_fifth_fiber : Fintype.card {y : F // y^5=0} = 1 := by
  classical
  simp


/-- The five-factor polynomial on the constructed field. -/
def fieldAP (t : F) : F := t*(t+1)*(t+2)*(t+3)*(t+4)

theorem eval_f_zero_iff (t : Vec) : f t=zvec ↔ fieldAP (veval root t)=0 := by
  have he := veval_f root root_equation t
  change veval root (f t) = fieldAP (veval root t) at he
  have hz : veval root zvec = 0 := by simp [veval,zvec]
  constructor
  · intro h
    rw [←he,h,hz]
  · intro h
    apply eval_bijective.1
    rw [he,h,hz]

theorem eval_pow480_one_iff (t : Vec) :
    pow480 (f t)=onevec ↔ (fieldAP (veval root t))^480=1 := by
  have he := veval_pow480 root root_equation (f t)
  have hf := veval_f root root_equation t
  change veval root (f t) = fieldAP (veval root t) at hf
  have ho : veval root onevec = 1 := by simp [veval,onevec]
  constructor
  · intro h
    rw [←hf,←he,h,ho]
  · intro h
    apply eval_bijective.1
    rw [he,hf,h,ho]

/-- Counting can be transported from the explicit coordinate model to F. -/
theorem card_filter_transfer (P : Vec → Prop) (Q : F → Prop)
    [DecidablePred P] [DecidablePred Q] (h : ∀ v, P v ↔ Q (veval root v)) :
    ((Finset.univ : Finset F).filter Q).card =
      ((Finset.univ : Finset Vec).filter P).card := by
  classical
  symm
  refine Finset.card_bij (fun v _ => veval root v) ?_ ?_ ?_
  · intro v hv
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (h v).mp (Finset.mem_filter.mp hv).2⟩
  · intro a ha b hb heq
    exact eval_bijective.1 heq
  · intro x hx
    obtain ⟨v,hv⟩ := eval_bijective.2 x
    refine ⟨v,Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,hv⟩
    apply (h v).mpr
    rw [hv]
    exact (Finset.mem_filter.mp hx).2

theorem field_zero_count :
    ((Finset.univ : Finset F).filter (fun t => fieldAP t=0)).card = 5 := by
  classical
  rw [card_filter_transfer (fun t => f t=zvec) (fun t => fieldAP t=0) eval_f_zero_iff]
  exact zero_count

theorem field_good_count :
    ((Finset.univ : Finset F).filter (fun t => fieldAP t ≠ 0 ∧ fieldAP t^480=1)).card = 596 := by
  classical
  rw [card_filter_transfer (fun t => f t≠zvec ∧ pow480 (f t)=onevec)
    (fun t => fieldAP t≠0 ∧ fieldAP t^480=1) (by
      intro v
      simp only [Ne, eval_f_zero_iff,eval_pow480_one_iff])]
  exact good_count


/-- Exactly five fifth roots of one occur in F. -/
theorem fifth_roots_of_one_count : Fintype.card {y : F // y^5=1} = 5 := by
  classical
  obtain ⟨ζ,hζ⟩ := exists_primitive_five
  rw [Fintype.card_subtype]
  have hset : (Finset.univ.filter fun y : F => y^5=1) = nthRootsFinset 5 1 := by
    ext y
    simp [Polynomial.mem_nthRootsFinset (by norm_num : 0<5)]
  rw [hset,hζ.card_nthRootsFinset]

/-- Exact number of affine F_2401-points on y^5=t(t+1)...(t+4). -/
theorem affine_curve_count :
    Fintype.card {p : F × F // p.2^5=fieldAP p.1} = 2985 := by
  classical
  let e : {p : F × F // p.2^5=fieldAP p.1} ≃
      (Σ t : F, {y : F // y^5=fieldAP t}) := {
    toFun := fun p => ⟨p.val.1, ⟨p.val.2,p.property⟩⟩
    invFun := fun p => ⟨(p.1,p.2.val),p.2.property⟩
    left_inv := by intro p; cases p; rfl
    right_inv := by intro p; cases p; rfl }
  rw [Fintype.card_congr e,Fintype.card_sigma]
  have hfiber (t : F) : Fintype.card {y : F // y^5=fieldAP t} =
      (if fieldAP t=0 then 1 else if fieldAP t^480=1 then 5 else 0) := by
    by_cases hz : fieldAP t=0
    · simpa [hz] using zero_fifth_fiber
    · simpa [hz] using fifth_fiber_card (fieldAP t) hz
  simp_rw [hfiber]
  have hsum : (∑ t : F, (if fieldAP t=0 then 1 else if fieldAP t^480=1 then 5 else 0)) =
      ((Finset.univ : Finset F).filter (fun t => fieldAP t=0)).card +
        5*((Finset.univ : Finset F).filter (fun t => fieldAP t≠0 ∧ fieldAP t^480=1)).card := by
    have heq (t : F) :
        (if fieldAP t=0 then 1 else if fieldAP t^480=1 then 5 else 0) =
          (if fieldAP t=0 then 1 else 0) +
            (if fieldAP t≠0 ∧ fieldAP t^480=1 then 5 else 0) := by
      by_cases h0 : fieldAP t=0 <;> by_cases h1 : fieldAP t^480=1 <;> simp [h0,h1]
    simp_rw [heq, Finset.sum_add_distrib]
    rw [← Finset.sum_filter, ← Finset.sum_filter]
    simp [Nat.mul_comm]
  rw [hsum,field_zero_count,field_good_count]

/-- The affine point set together with the five possible infinity slopes has
2990 members.  Identifying this disjoint union with the smooth projective
model is a geometric step outside this Lean file. -/
theorem affine_and_infinity_slopes_count :
    Fintype.card ({p : F × F // p.2^5=fieldAP p.1} ⊕ {y : F // y^5=1}) = 2990 := by
  rw [Fintype.card_sum,affine_curve_count,fifth_roots_of_one_count]

/-- The branch values are distinct already over F_7. -/
theorem branch_values_distinct : Function.Injective
    (fun i : Fin 5 => -(i.val : ZMod 7)) := by decide

/-- Each point on the infinity chart has nonzero derivative in its slope
coordinate, since the characteristic is seven. -/
theorem infinity_slope_smooth (v : F) (hv : v^5=1) : (5 : F)*v^4 ≠ 0 := by
  have hv0 : v ≠ 0 := by
    intro h
    rw [h] at hv
    norm_num at hv
  have h5 : (5 : F) ≠ 0 := by
    have hh := (map_ne_zero (algebraMap (ZMod 7) F)).mpr (by decide : (5 : ZMod 7) ≠ 0)
    simpa only [map_ofNat] using hh
  exact mul_ne_zero h5 (pow_ne_zero _ hv0)

#print axioms veval_nonzero
#print axioms veval_injective
#print axioms modulus_monic
#print axioms modulus_natDegree
#print axioms root_equation
#print axioms cardinal_F
#print axioms eval_bijective
#print axioms field_fermat
#print axioms quotient_isField
#print axioms modulus_irreducible
#print axioms exists_primitive_2400
#print axioms fifth_power_criterion
#print axioms fifth_fiber_card
#print axioms zero_fifth_fiber
#print axioms field_zero_count
#print axioms field_good_count
#print axioms fifth_roots_of_one_count
#print axioms affine_curve_count
#print axioms affine_and_infinity_slopes_count
#print axioms branch_values_distinct
#print axioms infinity_slope_smooth
end
end Erdos672FiniteField
