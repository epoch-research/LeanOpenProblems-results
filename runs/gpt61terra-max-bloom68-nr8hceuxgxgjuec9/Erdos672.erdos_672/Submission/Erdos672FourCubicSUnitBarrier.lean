import Submission.Erdos672FourCubicSUnitBase
import Submission.Erdos672CubicDescent
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000
/-!
# An all-degree S-unit obstruction for the mixed cubic profile

Polynomial abc and a kernel-checked finite table show that a nonconstant,
reduced three-term relation of monomials in the four AP factors, whose
combined degree is divisible by 3, can only use three distinct linear
factors.  The profile `(9,4,1,6)` then gives coefficient cubeclass `3`, `6`,
or `36`, none a rational cube.  The main result in this file is stated in the reduced polynomial setting.
The companion `Erdos672FourCubicLaurentBarrier` formally treats common
factors and arbitrary negative exponents via Laurent normalization.  The degree
condition is exactly the condition that the unrestricted step contributes
a cube to a homogeneous product.  The companion `Erdos672FourCubicSUnitLocal`
also treats 2- and 3-unit step information without this degree restriction.
None of these results covers arbitrary rational functions or new algebraic
covers, and none settles the mixed profile.
-/
namespace Erdos672FourCubicSUnitBarrier
open Polynomial UniqueFactorizationMonoid Erdos672FourCubicSUnitBase
def vec (i : Fin 35) : Fin 4 → ℕ :=
  let (a,b,c,d) := exp i.val
  ![a,b,c,d]

lemma bounded_exp_complete (a b c d : Fin 4) :
    a.val+b.val+c.val+d.val ≤ 3 →
    ∃ i : Fin 35, exp i.val=(a.val,b.val,c.val,d.val) := by
  revert a b c d
  decide

lemma vec_complete (e : Fin 4 → ℕ) (he : (∑ i : Fin 4, e i) ≤ 3) :
    ∃ i : Fin 35, vec i=e := by
  have hle (i : Fin 4) : e i < 4 := by
    have hh : e i ≤ ∑ j : Fin 4, e j :=
      Finset.single_le_sum (fun j _ => Nat.zero_le (e j)) (Finset.mem_univ i)
    omega
  have hsum : e 0+e 1+e 2+e 3 ≤ 3 := by
    simpa [Fin.sum_univ_succ,add_assoc] using he
  obtain ⟨i,hi⟩ := bounded_exp_complete ⟨e 0,hle 0⟩ ⟨e 1,hle 1⟩
    ⟨e 2,hle 2⟩ ⟨e 3,hle 3⟩ hsum
  refine ⟨i,?_⟩
  funext j
  unfold vec
  rw [hi]
  fin_cases j <;> rfl

lemma vec_degree (i : Fin 35) : (∑ j : Fin 4, vec i j)=degree i.val := by
  revert i
  decide

lemma vec_mon4 (i : Fin 35) : mon4 (vec i)=mono i.val := by
  generalize heq : exp i.val = t
  obtain ⟨a,b,c,d⟩ := t
  simp [mon4,vec,mono,heq,fac4,Fin.prod_univ_succ,Polynomial.C_ofNat]; ring

def pairwiseDisjoint (e f g : Fin 4 → ℕ) : Prop :=
  ∀ i, (e i=0 ∨ f i=0) ∧ (e i=0 ∨ g i=0) ∧ (f i=0 ∨ g i=0)

private lemma disjoint_helper (p q r : Prop)
    (h : (p ∨ q) ∧ (p ∨ r) ∧ (q ∨ r)) : (p ∨ (q ∧ r)) ∧ (q ∨ r) := by
  rcases h with ⟨hpq,hpr,hqr⟩
  refine ⟨?_,hqr⟩
  rcases hpq with hp | hq
  · exact Or.inl hp
  · rcases hpr with hp | hr
    · exact Or.inl hp
    · exact Or.inr ⟨hq,hr⟩

lemma vec_disjoint (i j k : Fin 35) (h : pairwiseDisjoint (vec i) (vec j) (vec k)) :
    disjoint i.val j.val k.val := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  generalize hi : exp i.val = ai
  generalize hj : exp j.val = aj
  generalize hk : exp k.val = ak
  obtain ⟨a,b,c,d⟩ := ai
  obtain ⟨e,f,g,h⟩ := aj
  obtain ⟨p,q,r,s⟩ := ak
  simp only [vec,hi,hj,hk,Matrix.cons_val_zero,
    Matrix.cons_val_one] at h0 h1 h2 h3
  simp only [disjoint,hi,hj,hk]
  have h0' := disjoint_helper _ _ _ h0
  have h1' := disjoint_helper _ _ _ h1
  have h2' := disjoint_helper _ _ _ h2
  have h3' := disjoint_helper _ _ _ h3
  exact ⟨h0'.1,h0'.2,h1'.1,h1'.2,h2'.1,h2'.2,h3'.1,h3'.2⟩

lemma linear_of_index (i : Fin 35)
    (hi : i.val=1 ∨ i.val=4 ∨ i.val=10 ∨ i.val=20) :
    ∃ j : Fin 4, mono i.val=fac4 j := by
  rcases hi with hi | hi | hi | hi
  · refine ⟨3,?_⟩; simp [mono,hi,exp,fac4]
  · refine ⟨2,?_⟩; simp [mono,hi,exp,fac4]
  · refine ⟨1,?_⟩; simp [mono,hi,exp,fac4]
  · refine ⟨0,?_⟩; simp [mono,hi,exp,fac4]


/-- An exponent vector with exactly one factor. -/
def singleExp (j : Fin 4) : Fin 4 → ℕ := fun i => if i=j then 1 else 0

lemma one_of_index (i : Fin 35)
    (hi : i.val=1 ∨ i.val=4 ∨ i.val=10 ∨ i.val=20) :
    ∃ j : Fin 4, vec i=singleExp j := by
  rcases hi with hi | hi | hi | hi
  · refine ⟨3,?_⟩; funext t; fin_cases t <;> simp [vec,singleExp,hi,exp]
  · refine ⟨2,?_⟩; funext t; fin_cases t <;> simp [vec,singleExp,hi,exp]
  · refine ⟨1,?_⟩; funext t; fin_cases t <;> simp [vec,singleExp,hi,exp]
  · refine ⟨0,?_⟩; funext t; fin_cases t <;> simp [vec,singleExp,hi,exp]

lemma mon4_single (i : Fin 4) : mon4 (singleExp i)=fac4 i := by
  fin_cases i <;> simp [mon4,singleExp,fac4,Polynomial.C_ofNat]

/-- All-degree classification of nonconstant reduced S-unit relations in the
step-independent cubic degree class.  It applies to arbitrary natural
exponents, not just the bounded finite table. -/
theorem mon4_abc_relation_only_linear (e f g : Fin 4 → ℕ) (u v w : ℚ)
    (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0)
    (hdis : pairwiseDisjoint e f g)
    (hvar : (∑ i : Fin 4, e i) ≠ 0 ∨
      (∑ i : Fin 4, f i) ≠ 0 ∨ (∑ i : Fin 4, g i) ≠ 0)
    (hmod : ((∑ i : Fin 4, e i)+(∑ i : Fin 4, f i)+
      (∑ i : Fin 4, g i))%3=0)
    (hsum : C u*mon4 e + C v*mon4 f + C w*mon4 g = 0) :
    (∃ i : Fin 4, e=singleExp i ∧ mon4 e=fac4 i) ∧
    (∃ j : Fin 4, f=singleExp j ∧ mon4 f=fac4 j) ∧
    (∃ k : Fin 4, g=singleExp k ∧ mon4 g=fac4 k) := by
  have hab : ∀ i, e i=0 ∨ f i=0 := fun i => (hdis i).1
  obtain ⟨he,hf,hg⟩ := mon4_abc_degree_bound e f g u v w hu hv hw hab hsum hvar
  obtain ⟨i,hi⟩ := vec_complete e he
  obtain ⟨j,hj⟩ := vec_complete f hf
  obtain ⟨k,hk⟩ := vec_complete g hg
  have hdis' : disjoint i.val j.val k.val := by
    apply vec_disjoint
    simpa only [hi,hj,hk] using hdis
  have hvar' : degree i.val+degree j.val+degree k.val ≠ 0 := by
    rw [←vec_degree,←vec_degree,←vec_degree,hi,hj,hk]
    rcases hvar with h | h | h <;> omega
  have hmod' : (degree i.val+degree j.val+degree k.val)%3=0 := by
    rw [←vec_degree,←vec_degree,←vec_degree,hi,hj,hk]
    exact hmod
  have hsum' : C u*mono i.val+C v*mono j.val+C w*mono k.val=0 := by
    rw [←vec_mon4,←vec_mon4,←vec_mon4,hi,hj,hk]
    exact hsum
  obtain ⟨hl1,hl2,hl3⟩ := bounded_unordered_relation_only_linear
    i j k u v w hu hv hw hdis' hvar' hmod' hsum'
  obtain ⟨ii,hii⟩ := one_of_index i hl1
  obtain ⟨jj,hjj⟩ := one_of_index j hl2
  obtain ⟨kk,hkk⟩ := one_of_index k hl3
  have heq : e=singleExp ii := hi.symm.trans hii
  have hfq : f=singleExp jj := hj.symm.trans hjj
  have hgq : g=singleExp kk := hk.symm.trans hkk
  exact ⟨⟨ii,heq,by rw [heq,mon4_single]⟩,
    ⟨jj,hfq,by rw [hfq,mon4_single]⟩,
    ⟨kk,hgq,by rw [hgq,mon4_single]⟩⟩


lemma val3_three : padicValRat 3 (3:ℚ) = 1 := by
  simpa using (padicValRat.self (p:=3) (by decide))
lemma val3_six : padicValRat 3 (6:ℚ) = 1 := by
  rw [show (6:ℚ)=3*2 by norm_num, padicValRat.mul (by norm_num) (by norm_num), val3_three]
  have h : padicValRat 3 (2:ℚ)=0 := by
    rw [show (2:ℚ)=((2:ℕ):ℚ) by norm_num, padicValRat.of_nat]
    rw [padicValNat.eq_zero_of_not_dvd (by norm_num : ¬3∣2)]
    rfl
  rw [h]; norm_num
lemma val3_36 : padicValRat 3 (36:ℚ)=2 := by
  have h := padicValRat.pow (p:=3) (6:ℚ) (k:=2)
  norm_num [val3_six] at h ⊢
  exact h

theorem no_cube_three (x : ℚ) : x^3 ≠ 3 := by
  intro h
  have hv := congrArg (padicValRat 3) h
  rw [padicValRat.pow, val3_three] at hv
  norm_num at hv
  omega

theorem no_cube_six (x : ℚ) : x^3 ≠ 6 := by
  intro h
  have hv := congrArg (padicValRat 3) h
  rw [padicValRat.pow, val3_six] at hv
  norm_num at hv
  omega

theorem no_cube_thirtysix (x : ℚ) : x^3 ≠ 36 := by
  intro h
  have hv := congrArg (padicValRat 3) h
  rw [padicValRat.pow, val3_36] at hv
  norm_num at hv
  omega


def coeffProfile (i : Fin 4) : ℚ := ![9,4,1,6] i

theorem positive_three_linear_profile_coeff_not_cube
    (i j k : Fin 4) (u v w q : ℚ)
    (hu : 0<u) (hv : 0<v) (hw : 0<w)
    (hij : i≠j) (hik : i≠k) (hjk : j≠k)
    (hap : C u*fac4 i+C w*fac4 k = C (2*v)*fac4 j) :
    u*v*w*coeffProfile i*coeffProfile j*coeffProfile k ≠ q^3 := by
  intro hp
  have h0 := congrArg (fun P : Polynomial ℚ => P.eval 0) hap
  have h1 := congrArg (fun P : Polynomial ℚ => P.eval 1) hap
  simp only [fac4,eval_add,eval_mul,eval_C,eval_X] at h0 h1
  have hwne : w ≠ 0 := ne_of_gt hw
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    try { exact (hij rfl) } <;> try { exact (hik rfl) } <;> try { exact (hjk rfl) }
  all_goals norm_num [coeffProfile] at h0 h1 hp
  all_goals try { exfalso; linarith }
  all_goals
    first
    | have hu' : u=w := by linarith
      have hv' : v=w := by linarith
      rw [hu',hv'] at hp
      first
      | have hh : (q/w)^3=36 := by field_simp [hwne]; nlinarith [hp]
        exact no_cube_thirtysix (q/w) hh
      | have hh : (q/(2*w))^3=3 := by field_simp [hwne]; nlinarith [hp]
        exact no_cube_three (q/(2*w)) hh
    | have hu' : u=2*w := by linarith
      have hv' : v=3*w/2 := by linarith
      rw [hu',hv'] at hp
      first
      | have hh : (q/(6*w))^3=3 := by field_simp [hwne]; nlinarith [hp]
        exact no_cube_three (q/(6*w)) hh
      | have hh : (q/(3*w))^3=6 := by field_simp [hwne]; nlinarith [hp]
        exact no_cube_six (q/(3*w)) hh
    | have hu' : u=w/2 := by linarith
      have hv' : v=3*w/4 := by linarith
      rw [hu',hv'] at hp
      first
      | have hh : (q/(3*w))^3=3 := by field_simp [hwne]; nlinarith [hp]
        exact no_cube_three (q/(3*w)) hh
      | have hh : (2*q/(3*w))^3=6 := by field_simp [hwne]; nlinarith [hp]
        exact no_cube_six (2*q/(3*w)) hh


/-- The coefficient contributed by the mixed profile, after taking out the
visible cubes of the four root variables. -/
noncomputable def profileMonomial (e : Fin 4 → ℕ) : ℚ :=
  ∏ i : Fin 4, (coeffProfile i)^(e i)

lemma profileMonomial_single (i : Fin 4) :
    profileMonomial (singleExp i)=coeffProfile i := by
  fin_cases i <;> norm_num [profileMonomial,singleExp,coeffProfile]

/-- No nonconstant positive AP obtained by a reduced, step-independent
monomial identity has a cube product merely from the `(9,4,1,6)` classes.
The exponents are arbitrary: polynomial abc supplies the degree bound. -/
theorem no_positive_reduced_monomial_AP_with_cubeclass
    (e f g : Fin 4 → ℕ) (u v w q : ℚ)
    (hu : 0<u) (hv : 0<v) (hw : 0<w)
    (hdis : pairwiseDisjoint e f g)
    (hmod : ((∑ i : Fin 4, e i)+(∑ i : Fin 4, f i)+
      (∑ i : Fin 4, g i))%3=0)
    (hap : C u*mon4 e+C w*mon4 g=C (2*v)*mon4 f)
    (hne : C u*mon4 e ≠ C v*mon4 f) :
    u*v*w*profileMonomial e*profileMonomial f*profileMonomial g ≠ q^3 := by
  intro hp
  by_cases hvar : (∑ i : Fin 4, e i) ≠ 0 ∨
      (∑ i : Fin 4, f i) ≠ 0 ∨ (∑ i : Fin 4, g i) ≠ 0
  · have hsum : C u*mon4 e+C (-2*v)*mon4 f+C w*mon4 g=0 := by
      rw [show (-2*v:ℚ)= -(2*v) by ring, map_neg, neg_mul]
      linear_combination hap
    have hvne : (-2*v:ℚ) ≠ 0 := by nlinarith
    obtain ⟨⟨i,he,hPi⟩,⟨j,hf,hPj⟩,⟨k,hg,hPk⟩⟩ :=
      mon4_abc_relation_only_linear e f g u (-2*v) w
        (ne_of_gt hu) hvne (ne_of_gt hw) hdis hvar hmod hsum
    have hij : i ≠ j := by
      intro hh
      have hc := mon4_coprime_of_disjoint e f (fun t => (hdis t).1)
      rw [hPi,hPj,hh] at hc
      exact (not_isUnit_X_add_C (j.val:ℚ)) ((isCoprime_self.mp hc))
    have hik : i ≠ k := by
      intro hh
      have hc := mon4_coprime_of_disjoint e g (fun t => (hdis t).2.1)
      rw [hPi,hPk,hh] at hc
      exact (not_isUnit_X_add_C (k.val:ℚ)) ((isCoprime_self.mp hc))
    have hjk : j ≠ k := by
      intro hh
      have hc := mon4_coprime_of_disjoint f g (fun t => (hdis t).2.2)
      rw [hPj,hPk,hh] at hc
      exact (not_isUnit_X_add_C (k.val:ℚ)) ((isCoprime_self.mp hc))
    have hap' : C u*fac4 i+C w*fac4 k=C (2*v)*fac4 j := by
      simpa only [hPi,hPj,hPk] using hap
    have hp' : u*v*w*coeffProfile i*coeffProfile j*coeffProfile k=q^3 := by
      simpa only [he,hf,hg,profileMonomial_single] using hp
    exact (positive_three_linear_profile_coeff_not_cube i j k u v w q
      hu hv hw hij hik hjk hap') hp'
  · push Not at hvar
    have he0 : e=0 := by
      funext i
      have hh := (Finset.sum_eq_zero_iff.mp hvar.1) i (Finset.mem_univ i)
      simpa using hh
    have hf0 : f=0 := by
      funext i
      have hh := (Finset.sum_eq_zero_iff.mp hvar.2.1) i (Finset.mem_univ i)
      simpa using hh
    have hg0 : g=0 := by
      funext i
      have hh := (Finset.sum_eq_zero_iff.mp hvar.2.2) i (Finset.mem_univ i)
      simpa using hh
    subst e
    subst f
    subst g
    have hap' : u+w=2*v := by
      have hh := congrArg (fun P : Polynomial ℚ => P.eval 0) hap
      simpa [mon4] using hh
    have hne' : u ≠ v := by
      intro hh
      apply hne
      simp [mon4,hh]
    have hp' : u*v*w=q^3 := by simpa [profileMonomial] using hp
    exact (Erdos672CubicDescent.positive_rational_AP_product_not_cube
      u v w q hu hv hw hap' hne') hp'


lemma mon4_eval_root_iff (e : Fin 4 → ℕ) (i : Fin 4) :
    (mon4 e).eval (-(i.val:ℚ))=0 ↔ e i ≠ 0 := by
  have heval : (mon4 e).eval (-(i.val:ℚ)) =
      ∏ j : Fin 4, ((j.val:ℚ)-(i.val:ℚ))^(e j) := by
    simp only [mon4,eval_prod,eval_pow,fac4,eval_add,eval_X,eval_C]
    apply Finset.prod_congr rfl
    intro j hj
    congr 1
    ring
  rw [heval]
  constructor
  · contrapose!
    intro he
    apply Finset.prod_ne_zero_iff.mpr
    intro j hj
    by_cases hij : j=i
    · subst j
      simp [he]
    · have hne : (j.val:ℚ) ≠ (i.val:ℚ) := by
        intro hh
        apply hij
        apply Fin.ext
        exact_mod_cast hh
      exact pow_ne_zero _ (sub_ne_zero.mpr hne)
  · intro he
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [he]

/-- A polynomial relation and the removal of the common monomial force
pairwise disjoint exponent supports. -/
lemma relation_normalized_implies_disjoint (e f g : Fin 4 → ℕ) (u v w : ℚ)
    (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0)
    (hnc : ∀ i, e i=0 ∨ f i=0 ∨ g i=0)
    (hap : C u*mon4 e+C w*mon4 g=C (2*v)*mon4 f) :
    pairwiseDisjoint e f g := by
  intro i
  have hval : u*(mon4 e).eval (-(i.val:ℚ))+
      w*(mon4 g).eval (-(i.val:ℚ)) = (2*v)*(mon4 f).eval (-(i.val:ℚ)) := by
    have hh := congrArg (fun p : Polynomial ℚ => p.eval (-(i.val:ℚ))) hap
    simpa only [eval_add,eval_mul,eval_C] using hh
  have hnc := hnc i
  constructor
  · by_contra hh
    push Not at hh
    have he := (mon4_eval_root_iff e i).mpr hh.1
    have hf := (mon4_eval_root_iff f i).mpr hh.2
    have hgz : (mon4 g).eval (-(i.val:ℚ))=0 := by
      have hz : w*(mon4 g).eval (-(i.val:ℚ))=0 := by simpa [he,hf] using hval
      exact (mul_eq_zero.mp hz).resolve_left hw
    have hg := (mon4_eval_root_iff g i).mp hgz
    rcases hnc with h | h | h
    · exact hh.1 h
    · exact hh.2 h
    · exact hg h
  constructor
  · by_contra hh
    push Not at hh
    have he := (mon4_eval_root_iff e i).mpr hh.1
    have hg := (mon4_eval_root_iff g i).mpr hh.2
    have hfz : (mon4 f).eval (-(i.val:ℚ))=0 := by
      have hz : (2*v)*(mon4 f).eval (-(i.val:ℚ))=0 := by simpa [he,hg] using hval.symm
      exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero (by norm_num) hv)
    have hf := (mon4_eval_root_iff f i).mp hfz
    rcases hnc with h | h | h
    · exact hh.1 h
    · exact hf h
    · exact hh.2 h
  · by_contra hh
    push Not at hh
    have hf := (mon4_eval_root_iff f i).mpr hh.1
    have hg := (mon4_eval_root_iff g i).mpr hh.2
    have hez : (mon4 e).eval (-(i.val:ℚ))=0 := by
      have hz : u*(mon4 e).eval (-(i.val:ℚ))=0 := by simpa [hf,hg] using hval
      exact (mul_eq_zero.mp hz).resolve_left hu
    have he := (mon4_eval_root_iff e i).mp hez
    rcases hnc with h | h | h
    · exact he h
    · exact hh.1 h
    · exact hh.2 h


/-- Normalizing by the common Laurent monomial leaves at least one zero
exponent at every factor; the relation itself forces pairwise disjointness.
This is the convenient all-degree, normalized form of the obstruction. -/
theorem no_positive_normalized_monomial_AP_with_cubeclass
    (e f g : Fin 4 → ℕ) (u v w q : ℚ)
    (hu : 0<u) (hv : 0<v) (hw : 0<w)
    (hnc : ∀ i, e i=0 ∨ f i=0 ∨ g i=0)
    (hmod : ((∑ i : Fin 4, e i)+(∑ i : Fin 4, f i)+
      (∑ i : Fin 4, g i))%3=0)
    (hap : C u*mon4 e+C w*mon4 g=C (2*v)*mon4 f)
    (hne : C u*mon4 e ≠ C v*mon4 f) :
    u*v*w*profileMonomial e*profileMonomial f*profileMonomial g ≠ q^3 := by
  have hdis := relation_normalized_implies_disjoint e f g u v w
    (ne_of_gt hu) (ne_of_gt hv) (ne_of_gt hw) hnc hap
  exact no_positive_reduced_monomial_AP_with_cubeclass e f g u v w q
    hu hv hw hdis hmod hap hne


#print axioms no_positive_normalized_monomial_AP_with_cubeclass
#print axioms relation_normalized_implies_disjoint
#print axioms no_positive_reduced_monomial_AP_with_cubeclass
#print axioms mon4_abc_relation_only_linear
#print axioms positive_three_linear_profile_coeff_not_cube
end Erdos672FourCubicSUnitBarrier
