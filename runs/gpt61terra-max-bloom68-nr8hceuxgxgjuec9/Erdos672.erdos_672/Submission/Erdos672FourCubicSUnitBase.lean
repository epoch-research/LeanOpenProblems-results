import Mathlib
set_option maxHeartbeats 0
set_option maxRecDepth 20000
/-!
# Polynomial-ABC and a finite S-unit relation table

This module studies polynomial monomials in `X, X+1, X+2, X+3`.
Polynomial abc bounds any nonconstant coprime three-term relation by
degree three.  The finite relation tables classify the reduced bounded
case relevant to an unrestricted step cubeclass.  This is a limitation
on a specific family of algebraic transformations, not a proof of the
length-four Erdős statement.
-/
namespace Erdos672FourCubicSUnitBase
open Polynomial UniqueFactorizationMonoid


/-- Polynomial abc bounds a coprime three-term S-unit relation by the
number of allowed linear factors. -/
theorem sunit_abc_degree_bound {a b c f : Polynomial ℚ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hf : f ≠ 0)
    (hab : IsCoprime a b) (hsum : a+b+c=0)
    (hsupp : ∃ m : ℕ, a*b*c ∣ f^m)
    (hdeg : f.natDegree ≤ 4)
    (hvar : derivative a ≠ 0 ∨ derivative b ≠ 0 ∨ derivative c ≠ 0) :
    a.natDegree ≤ 3 ∧ b.natDegree ≤ 3 ∧ c.natDegree ≤ 3 := by
  have habc : a*b*c ≠ 0 := mul_ne_zero (mul_ne_zero ha hb) hc
  have hrad : radical (a*b*c) ∣ f :=
    (exists_dvd_pow_iff_radical_dvd habc).mp hsupp
  have hraddeg : (radical (a*b*c)).natDegree ≤ 4 :=
    (Polynomial.natDegree_le_of_dvd hrad hf).trans hdeg
  rcases Polynomial.abc ha hb hc hab hsum with h | h
  · omega
  · rcases hvar with hvar | hvar | hvar
    · exact False.elim (hvar h.1)
    · exact False.elim (hvar h.2.1)
    · exact False.elim (hvar h.2.2)


noncomputable def fac4 (i : Fin 4) : Polynomial ℚ := X + C (i.val : ℚ)
noncomputable def mon4 (e : Fin 4 → ℕ) : Polynomial ℚ :=
  ∏ i : Fin 4, (fac4 i)^(e i)
noncomputable def all4 : Polynomial ℚ := ∏ i : Fin 4, fac4 i

lemma fac4_monic (i : Fin 4) : (fac4 i).Monic := by
  exact monic_X_add_C _
lemma mon4_monic (e : Fin 4 → ℕ) : (mon4 e).Monic := by
  unfold mon4
  exact monic_prod_of_monic _ _ (fun i _ => (fac4_monic i).pow _)
lemma mon4_ne (e : Fin 4 → ℕ) : mon4 e ≠ 0 := (mon4_monic e).ne_zero
lemma deg_mon4 (e : Fin 4 → ℕ) : (mon4 e).natDegree = ∑ i : Fin 4, e i := by
  unfold mon4
  rw [natDegree_prod_of_monic Finset.univ (fun i : Fin 4 => fac4 i ^ e i) (fun i _ => (fac4_monic i).pow _)]
  apply Finset.sum_congr rfl
  intro i hi
  change (fac4 i ^ e i).natDegree = e i
  rw [Polynomial.natDegree_pow]
  change e i * (X + C (i.val:ℚ)).natDegree = e i
  rw [natDegree_X_add_C, mul_one]
lemma all4_monic : all4.Monic := by
  unfold all4
  exact monic_prod_of_monic _ _ (fun i _ => fac4_monic i)
lemma all4_deg : all4.natDegree = 4 := by
  unfold all4
  rw [natDegree_prod_of_monic Finset.univ fac4 (fun i _ => fac4_monic i)]
  simp only [fac4, natDegree_X_add_C]
  norm_num

lemma fac4_coprime (i j : Fin 4) (h : i ≠ j) : IsCoprime (fac4 i) (fac4 j) := by
  have hj : (i.val:ℚ) ≠ (j.val:ℚ) := by
    intro heq
    have hv : i.val=j.val := by exact_mod_cast heq
    exact h (Fin.ext hv)
  have hu : IsUnit (-(i.val:ℚ) - -(j.val:ℚ)) := by
    apply isUnit_iff_ne_zero.mpr
    intro heq
    apply hj
    linarith
  have hp := isCoprime_X_sub_C_of_isUnit_sub hu
  simpa [fac4] using hp

lemma mon4_coprime_of_disjoint (e f : Fin 4 → ℕ)
    (h : ∀ i, e i=0 ∨ f i=0) : IsCoprime (mon4 e) (mon4 f) := by
  unfold mon4
  apply IsCoprime.prod_left
  intro i hi
  apply IsCoprime.prod_right
  intro j hj
  by_cases hij : i=j
  · subst j
    rcases h i with he | hf
    · simpa [he] using (isCoprime_one_left : IsCoprime (1:Polynomial ℚ) (fac4 i ^ f i))
    · simpa [hf] using (isCoprime_one_right : IsCoprime (fac4 i ^ e i) (1:Polynomial ℚ))
  · exact (fac4_coprime i j hij).pow

lemma mon4_product_dvd (e f g : Fin 4 → ℕ) :
    ∃ m : ℕ, mon4 e * mon4 f * mon4 g ∣ all4^m := by
  let m : ℕ := ∑ i : Fin 4, (e i+f i+g i)
  refine ⟨m,?_⟩
  calc
    mon4 e * mon4 f * mon4 g =
        ∏ i : Fin 4, (fac4 i)^(e i+f i+g i) := by
      simp only [mon4, Finset.prod_mul_distrib, pow_add]
    _ ∣ ∏ i : Fin 4, (fac4 i)^m := by
      apply Finset.prod_dvd_prod_of_dvd
      intro i hi
      have hle : e i+f i+g i ≤ m := by
        dsimp [m]
        exact Finset.single_le_sum (fun j _ => Nat.zero_le (e j+f j+g j))
          (Finset.mem_univ i)
      exact pow_dvd_pow _ hle
    _ = all4^m := by simp [all4, Finset.prod_pow]


/-- Every nonconstant reduced three-term relation among monomials in
`X,X+1,X+2,X+3` has individual degrees at most three. -/
theorem mon4_abc_degree_bound (e f g : Fin 4 → ℕ) (u v w : ℚ)
    (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0)
    (hab : ∀ i, e i=0 ∨ f i=0)
    (hsum : C u*mon4 e + C v*mon4 f + C w*mon4 g = 0)
    (hvar : (∑ i : Fin 4, e i) ≠ 0 ∨
      (∑ i : Fin 4, f i) ≠ 0 ∨ (∑ i : Fin 4, g i) ≠ 0) :
    (∑ i : Fin 4, e i) ≤ 3 ∧ (∑ i : Fin 4, f i) ≤ 3 ∧
      (∑ i : Fin 4, g i) ≤ 3 := by
  have hCu : IsUnit (C u : Polynomial ℚ) := isUnit_C.mpr (isUnit_iff_ne_zero.mpr hu)
  have hCv : IsUnit (C v : Polynomial ℚ) := isUnit_C.mpr (isUnit_iff_ne_zero.mpr hv)
  have hCw : IsUnit (C w : Polynomial ℚ) := isUnit_C.mpr (isUnit_iff_ne_zero.mpr hw)
  have hcop : IsCoprime (C u*mon4 e) (C v*mon4 f) := by
    rw [isCoprime_mul_units_left hCu hCv]
    exact mon4_coprime_of_disjoint e f hab
  obtain ⟨m,hm⟩ := mon4_product_dvd e f g
  have hdvd : (C u*mon4 e)*(C v*mon4 f)*(C w*mon4 g) ∣ all4^m := by
    have hrewrite : (C u*mon4 e)*(C v*mon4 f)*(C w*mon4 g) =
        (C u*C v*C w)*(mon4 e*mon4 f*mon4 g) := by ring
    rw [hrewrite]
    exact ((hCu.mul hCv |>.mul hCw).mul_left_dvd).mpr hm
  have hder : derivative (C u*mon4 e) ≠ 0 ∨
      derivative (C v*mon4 f) ≠ 0 ∨ derivative (C w*mon4 g) ≠ 0 := by
    simpa only [Polynomial.derivative_ne_zero, Polynomial.natDegree_C_mul hu,
      Polynomial.natDegree_C_mul hv, Polynomial.natDegree_C_mul hw, deg_mon4] using hvar
  have hbound := sunit_abc_degree_bound
    (mul_ne_zero (C_ne_zero.mpr hu) (mon4_ne e))
    (mul_ne_zero (C_ne_zero.mpr hv) (mon4_ne f))
    (mul_ne_zero (C_ne_zero.mpr hw) (mon4_ne g))
    all4_monic.ne_zero hcop hsum ⟨m,hdvd⟩ (by rw [all4_deg]) hder
  simpa only [Polynomial.natDegree_C_mul hu, Polynomial.natDegree_C_mul hv,
    Polynomial.natDegree_C_mul hw, deg_mon4] using hbound

abbrev E := ℕ × ℕ × ℕ × ℕ
def exp (i : ℕ) : E :=
  match i with
  | 0 => (0,0,0,0)
  | 1 => (0,0,0,1)
  | 2 => (0,0,0,2)
  | 3 => (0,0,0,3)
  | 4 => (0,0,1,0)
  | 5 => (0,0,1,1)
  | 6 => (0,0,1,2)
  | 7 => (0,0,2,0)
  | 8 => (0,0,2,1)
  | 9 => (0,0,3,0)
  | 10 => (0,1,0,0)
  | 11 => (0,1,0,1)
  | 12 => (0,1,0,2)
  | 13 => (0,1,1,0)
  | 14 => (0,1,1,1)
  | 15 => (0,1,2,0)
  | 16 => (0,2,0,0)
  | 17 => (0,2,0,1)
  | 18 => (0,2,1,0)
  | 19 => (0,3,0,0)
  | 20 => (1,0,0,0)
  | 21 => (1,0,0,1)
  | 22 => (1,0,0,2)
  | 23 => (1,0,1,0)
  | 24 => (1,0,1,1)
  | 25 => (1,0,2,0)
  | 26 => (1,1,0,0)
  | 27 => (1,1,0,1)
  | 28 => (1,1,1,0)
  | 29 => (1,2,0,0)
  | 30 => (2,0,0,0)
  | 31 => (2,0,0,1)
  | 32 => (2,0,1,0)
  | 33 => (2,1,0,0)
  | 34 => (3,0,0,0)
  | _ => (0,0,0,0)

def degree (i : ℕ) : ℕ := let (a,b,c,d) := exp i; a+b+c+d

def disjoint (i j k : ℕ) : Prop :=
  let (a,b,c,d) := exp i
  let (e,f,g,h) := exp j
  let (p,q,r,s) := exp k
  (a=0 ∨ (e=0 ∧ p=0)) ∧ (e=0 ∨ p=0) ∧
  (b=0 ∨ (f=0 ∧ q=0)) ∧ (f=0 ∨ q=0) ∧
  (c=0 ∨ (g=0 ∧ r=0)) ∧ (g=0 ∨ r=0) ∧
  (d=0 ∨ (h=0 ∧ s=0)) ∧ (h=0 ∨ s=0)

def ev (i x : ℕ) : ℕ :=
  let (a,b,c,d) := exp i
  x^a*(x+1)^b*(x+2)^c*(x+3)^d

def detZero (i j k x : ℕ) : Prop :=
  ev i 0*ev j 2*ev k x + ev j 0*ev k 2*ev i x +
      ev k 0*ev i 2*ev j x =
    ev k 0*ev j 2*ev i x + ev j 0*ev i 2*ev k x +
      ev i 0*ev k 2*ev j x

def admissible (i j k : ℕ) : Prop :=
  i < j ∧ j < k ∧ disjoint i j k ∧
  (degree i + degree j + degree k)%3=0 ∧
  detZero i j k 1 ∧ detZero i j k 3

instance (i j k : ℕ) : Decidable (disjoint i j k) := by
  unfold disjoint; infer_instance
instance (i j k x : ℕ) : Decidable (detZero i j k x) := by
  unfold detZero; infer_instance
instance (i j k : ℕ) : Decidable (admissible i j k) := by
  unfold admissible; infer_instance

def candidates : List (ℕ × ℕ × ℕ) :=
  ((List.range 35).flatMap fun i =>
    (List.range 35).flatMap fun j =>
      (List.range 35).filterMap fun k =>
        if admissible i j k then some (i,j,k) else none)


theorem normalized_relation_table (i j k : Fin 35) :
    admissible i.val j.val k.val →
      (i.val=1 ∧ j.val=4 ∧ k.val=10) ∨
      (i.val=1 ∧ j.val=4 ∧ k.val=20) ∨
      (i.val=1 ∧ j.val=10 ∧ k.val=20) ∨
      (i.val=4 ∧ j.val=10 ∧ k.val=20) := by
  revert i j k
  decide




noncomputable def mono (i : ℕ) : Polynomial ℚ :=
  let (a,b,c,d) := exp i
  X^a * (X+C 1)^b * (X+C 2)^c * (X+C 3)^d

lemma mono_eval (i x : ℕ) : (mono i).eval (x:ℚ) = (ev i x : ℚ) := by
  unfold mono ev
  split <;> simp

lemma det_of_relation (i j k x : ℕ) (u v w : ℚ) (hw : w ≠ 0)
    (h : C u * mono i+C v*mono j+C w*mono k=0) : detZero i j k x := by
  have hh (t : ℕ) : u*(ev i t:ℚ)+v*(ev j t:ℚ)+w*(ev k t:ℚ)=0 := by
    have ht := congrArg (fun P : Polynomial ℚ => P.eval (t:ℚ)) h
    simpa only [eval_add, eval_mul, eval_C, eval_zero, mono_eval] using ht
  have h0 := hh 0
  have h2 := hh 2
  have hx := hh x
  let A0 : ℚ := ev i 0
  let B0 : ℚ := ev j 0
  let A2 : ℚ := ev i 2
  let B2 : ℚ := ev j 2
  let Ax : ℚ := ev i x
  let Bx : ℚ := ev j x
  let C0 : ℚ := ev k 0
  let C2 : ℚ := ev k 2
  let Cx : ℚ := ev k x
  have hdet : w*(A0*B2*Cx+B0*C2*Ax+C0*A2*Bx -
      C0*B2*Ax-B0*A2*Cx-A0*C2*Bx)=0 := by
    dsimp [A0,B0,A2,B2,Ax,Bx,C0,C2,Cx]
    linear_combination ((ev i 0:ℚ)*(ev j 2:ℚ)-(ev j 0:ℚ)*(ev i 2:ℚ))*hx +
      ((ev j 0:ℚ)*(ev i x:ℚ)-(ev i 0:ℚ)*(ev j x:ℚ))*h2 +
      ((ev i 2:ℚ)*(ev j x:ℚ)-(ev j 2:ℚ)*(ev i x:ℚ))*h0
  have hD := (mul_eq_zero.mp hdet).resolve_left hw
  dsimp [A0,B0,A2,B2,Ax,Bx,C0,C2,Cx] at hD
  unfold detZero
  have hD' : (ev i 0:ℚ)*(ev j 2:ℚ)*(ev k x:ℚ)+
      (ev j 0:ℚ)*(ev k 2:ℚ)*(ev i x:ℚ)+
      (ev k 0:ℚ)*(ev i 2:ℚ)*(ev j x:ℚ) =
      (ev k 0:ℚ)*(ev j 2:ℚ)*(ev i x:ℚ)+
      (ev j 0:ℚ)*(ev i 2:ℚ)*(ev k x:ℚ)+
      (ev i 0:ℚ)*(ev k 2:ℚ)*(ev j x:ℚ) := by linarith
  exact_mod_cast hD'

/-- After reducing common monomial factors, every degree-at-most-three
polynomial S-unit relation of the relevant degree class uses exactly three
of the four original linear factors. -/
theorem bounded_relation_only_linear (i j k : Fin 35) (u v w : ℚ)
    (hij : i.val < j.val) (hjk : j.val < k.val)
    (hdis : disjoint i.val j.val k.val)
    (hmod : (degree i.val+degree j.val+degree k.val)%3=0)
    (hw : w ≠ 0)
    (h : C u*mono i.val+C v*mono j.val+C w*mono k.val=0) :
      (i.val=1 ∧ j.val=4 ∧ k.val=10) ∨
      (i.val=1 ∧ j.val=4 ∧ k.val=20) ∨
      (i.val=1 ∧ j.val=10 ∧ k.val=20) ∨
      (i.val=4 ∧ j.val=10 ∧ k.val=20) := by
  apply normalized_relation_table i j k
  exact ⟨hij,hjk,hdis,hmod,det_of_relation _ _ _ 1 u v w hw h,
    det_of_relation _ _ _ 3 u v w hw h⟩


def minorNonzero (i j : ℕ) : Prop := ev i 0*ev j 2 ≠ ev i 2*ev j 0
instance (i j : ℕ) : Decidable (minorNonzero i j) := by
  unfold minorNonzero; infer_instance

theorem nonconstant_disjoint_some_minor (i j k : Fin 35) :
    disjoint i.val j.val k.val → degree i.val+degree j.val+degree k.val ≠ 0 →
      minorNonzero i.val j.val ∨ minorNonzero i.val k.val ∨ minorNonzero j.val k.val := by
  revert i j k
  decide

theorem unordered_relation_table (i j k : Fin 35) :
    disjoint i.val j.val k.val →
    (degree i.val+degree j.val+degree k.val)%3=0 →
    minorNonzero i.val j.val → minorNonzero i.val k.val → minorNonzero j.val k.val →
    detZero i.val j.val k.val 1 → detZero i.val j.val k.val 3 →
      (i.val=1 ∨ i.val=4 ∨ i.val=10 ∨ i.val=20) ∧
      (j.val=1 ∨ j.val=4 ∨ j.val=10 ∨ j.val=20) ∧
      (k.val=1 ∨ k.val=4 ∨ k.val=10 ∨ k.val=20) := by
  revert i j k
  decide

lemma minor_rat_iff (i j : ℕ) : minorNonzero i j ↔
    (ev i 0:ℚ)*(ev j 2:ℚ) - (ev i 2:ℚ)*(ev j 0:ℚ) ≠ 0 := by
  unfold minorNonzero
  constructor
  · intro hn hr
    apply hn
    have hh : (ev i 0:ℚ)*(ev j 2:ℚ)=(ev i 2:ℚ)*(ev j 0:ℚ) := by linarith
    exact_mod_cast hh
  · intro hr hn
    apply hr
    have hh : (ev i 0:ℚ)*(ev j 2:ℚ)=(ev i 2:ℚ)*(ev j 0:ℚ) := by exact_mod_cast hn
    linarith

/-- A nonconstant relation with nonzero coefficients and disjoint support
has three independent pairs of columns at the two test values. -/
lemma relation_all_minors_nonzero (i j k : Fin 35) (u v w : ℚ)
    (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0)
    (hdis : disjoint i.val j.val k.val)
    (hvar : degree i.val+degree j.val+degree k.val ≠ 0)
    (h : C u*mono i.val+C v*mono j.val+C w*mono k.val=0) :
    minorNonzero i.val j.val ∧ minorNonzero i.val k.val ∧ minorNonzero j.val k.val := by
  have hh (t : ℕ) : u*(ev i.val t:ℚ)+v*(ev j.val t:ℚ)+w*(ev k.val t:ℚ)=0 := by
    have ht := congrArg (fun P : Polynomial ℚ => P.eval (t:ℚ)) h
    simpa only [eval_add, eval_mul, eval_C, eval_zero, mono_eval] using ht
  have h0 := hh 0
  have h2 := hh 2
  let A0 : ℚ := ev i.val 0
  let A2 : ℚ := ev i.val 2
  let B0 : ℚ := ev j.val 0
  let B2 : ℚ := ev j.val 2
  let C0 : ℚ := ev k.val 0
  let C2 : ℚ := ev k.val 2
  let ab := A0*B2-A2*B0
  let ac := A0*C2-A2*C0
  let bc := B0*C2-B2*C0
  have h1 : w*ac = -v*ab := by
    dsimp [ab,ac,A0,A2,B0,B2,C0,C2]
    linear_combination (ev i.val 0:ℚ)*h2 - (ev i.val 2:ℚ)*h0
  have h2' : w*bc = u*ab := by
    dsimp [ab,bc,A0,A2,B0,B2,C0,C2]
    linear_combination (ev j.val 0:ℚ)*h2 - (ev j.val 2:ℚ)*h0
  have hab : ab ≠ 0 := by
    intro hab
    have hac : ac=0 := by
      have hh := h1
      rw [hab] at hh
      simp only [mul_zero] at hh
      exact (mul_eq_zero.mp hh).resolve_left hw
    have hbc : bc=0 := by
      have hh := h2'
      rw [hab] at hh
      simp only [mul_zero] at hh
      exact (mul_eq_zero.mp hh).resolve_left hw
    rcases nonconstant_disjoint_some_minor i j k hdis hvar with hab' | hac' | hbc'
    · exact (minor_rat_iff _ _).mp hab' (by simpa [ab,A0,A2,B0,B2] using hab)
    · exact (minor_rat_iff _ _).mp hac' (by simpa [ac,A0,A2,C0,C2] using hac)
    · exact (minor_rat_iff _ _).mp hbc' (by simpa [bc,B0,B2,C0,C2] using hbc)
  have hac : ac ≠ 0 := by
    intro hac
    rw [hac] at h1
    simp only [mul_zero] at h1
    exact (mul_ne_zero (neg_ne_zero.mpr hv) hab) h1.symm
  have hbc : bc ≠ 0 := by
    intro hbc
    rw [hbc] at h2'
    simp only [mul_zero] at h2'
    exact (mul_ne_zero hu hab) h2'.symm
  exact ⟨(minor_rat_iff _ _).mpr (by simpa [ab,A0,A2,B0,B2] using hab),
    (minor_rat_iff _ _).mpr (by simpa [ac,A0,A2,C0,C2] using hac),
    (minor_rat_iff _ _).mpr (by simpa [bc,B0,B2,C0,C2] using hbc)⟩

/-- In the nonconstant, reduced case, a relation in the degree class
relevant to an unrestricted step uses three distinct original factors. -/
theorem bounded_unordered_relation_only_linear (i j k : Fin 35) (u v w : ℚ)
    (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0)
    (hdis : disjoint i.val j.val k.val)
    (hvar : degree i.val+degree j.val+degree k.val ≠ 0)
    (hmod : (degree i.val+degree j.val+degree k.val)%3=0)
    (h : C u*mono i.val+C v*mono j.val+C w*mono k.val=0) :
      (i.val=1 ∨ i.val=4 ∨ i.val=10 ∨ i.val=20) ∧
      (j.val=1 ∨ j.val=4 ∨ j.val=10 ∨ j.val=20) ∧
      (k.val=1 ∨ k.val=4 ∨ k.val=10 ∨ k.val=20) := by
  obtain ⟨hij,hik,hjk⟩ := relation_all_minors_nonzero i j k u v w hu hv hw hdis hvar h
  exact unordered_relation_table i j k hdis hmod hij hik hjk
    (det_of_relation _ _ _ 1 u v w hw h) (det_of_relation _ _ _ 3 u v w hw h)




#print axioms sunit_abc_degree_bound
#print axioms mon4_abc_degree_bound
#print axioms normalized_relation_table
#print axioms unordered_relation_table
#print axioms bounded_unordered_relation_only_linear
end Erdos672FourCubicSUnitBase
