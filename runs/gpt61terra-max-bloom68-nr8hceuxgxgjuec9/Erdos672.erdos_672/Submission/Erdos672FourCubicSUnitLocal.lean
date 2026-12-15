import Submission.Erdos672FourCubicSUnitBarrier
import Submission.Erdos672FourCubicSUnitAllRelations
import Submission.Erdos672FourCubicLaurentBarrier
import Submission.Erdos672FourCubicPairGrouping
import Submission.Erdos672FourCubicPartial
/-!
# Local step information and the Laurent-monomial obstruction

Polynomial abc bounds any normalized relation to degree three.  The
kernel-checked 15-triple table then supplies the complete list of reduced
monomial supports without restricting their total degree modulo 3.  The
profile coefficient cubeclasses are checked at 2 or 3.  If a positive
point-free Laurent-monomial AP identity acquires a cube product from the
`(9,4,1,6)` profile and step scaling, while the step is a 2- and 3-adic
unit, the step must be a rational cube.  Pair grouping already excludes
that step for a positive four-term cube product.  The final theorem combines
the forced local step conditions with this obstruction.

This rules out a precisely specified family of rational product/quotient
transformations, including arbitrary signed exponents and all total degree
classes.  It does not rule out arbitrary sums or rational functions, extra
algebraic covers, or witness-dependent additional factors.  It does not
prove the length-four Erdős statement.
-/
namespace Erdos672FourCubicSUnitLocal

open Polynomial Erdos672FourCubicSUnitBase Erdos672FourCubicSUnitBarrier
open Erdos672FourCubicSUnitAllRelations
open Erdos672FourCubicLaurentNormalize Erdos672FourCubicLaurentBarrier
open Erdos672FourCubicPairGrouping Erdos672FourCubicPartial
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

/-- A valuation obstruction to a cube times a local unit. -/
theorem no_cube_times_unit_pow (p c a r : ℕ) [Fact p.Prime]
    (hp : p ≠ 1) (hc : c ≠ 0)
    (hdvd : p^a ∣ c) (hndvd : ¬ p^(a+1) ∣ c)
    (ha : a%3 ≠ 0) (d q : ℚ) (hd : d ≠ 0) (hunit : padicValRat p d=0) :
    (c:ℚ) ≠ q^3*d^r := by
  have hvalnat : padicValNat p c = a := by
    have hl : a ≤ padicValNat p c := (Nat.pow_dvd_iff_le_padicValNat hp hc).mp hdvd
    have hn : ¬ a+1 ≤ padicValNat p c := by
      intro h
      exact hndvd ((Nat.pow_dvd_iff_le_padicValNat hp hc).mpr h)
    omega
  have hval : padicValRat p (c:ℚ) = (a:ℤ) := by rw [padicValRat.of_nat,hvalnat]
  intro heq
  have hcq : (c:ℚ) ≠ 0 := by exact_mod_cast hc
  have hq : q ≠ 0 := by
    intro h
    apply hcq
    simpa [h] using heq
  have hv := congrArg (padicValRat p) heq
  rw [hval,padicValRat.mul (pow_ne_zero _ hq) (pow_ne_zero _ hd),
    padicValRat.pow,padicValRat.pow,hunit] at hv
  have hdivZ : (3:ℤ) ∣ (a:ℤ) := by
    refine ⟨padicValRat p q,?_⟩
    simp only [mul_zero,add_zero] at hv
    exact hv
  have hdiv : (3:ℕ) ∣ a := Int.natCast_dvd_natCast.mp hdivZ
  exact ha (Nat.dvd_iff_mod_eq_zero.mp hdiv)

noncomputable def vecProfile (i : Fin 35) : ℚ := profileMonomial (vec i)

/-- For a sorted, reduced three-term relation, 2- and 3-unit step information
leaves only the pair-grouping class, which forces the step to be a cube. -/
theorem sorted_relation_cubeclass_forces_cube_step
    (i j k : Fin 35) (u v w q d : ℚ)
    (hij : i.val<j.val) (hjk : j.val<k.val)
    (hdis : disjoint i.val j.val k.val) (hw : w≠0)
    (hrel : C u*mono i.val+C v*mono j.val+C w*mono k.val=0)
    (hd : d≠0) (hunit2 : padicValRat 2 d=0) (hunit3 : padicValRat 3 d=0)
    (hprod : -(u*v*w)/2*vecProfile i*vecProfile j*vecProfile k =
      q^3*d^(Erdos672FourCubicSUnitBase.degree i.val+Erdos672FourCubicSUnitBase.degree j.val+Erdos672FourCubicSUnitBase.degree k.val)) :
    ∃ t : ℚ, d=t^3 := by
  have heval (x : ℕ) : u*(ev i.val x:ℚ)+v*(ev j.val x:ℚ)+w*(ev k.val x:ℚ)=0 := by
    have h := congrArg (fun P : Polynomial ℚ => P.eval (x:ℚ)) hrel
    simpa only [eval_add,eval_mul,eval_C,eval_zero,mono_eval] using h
  have h0 := heval 0
  have h2 := heval 2
  have htable := all_reduced_relations_table i j k hij hjk hdis
    (det_of_relation _ _ _ 1 u v w hw hrel)
    (det_of_relation _ _ _ 3 u v w hw hrel)
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at htable
  rcases htable with hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase
  · rcases hcase with ⟨hi,hj,hk⟩
    norm_num [ev,exp,hi,hj,hk] at h0 h2
    norm_num [vecProfile,profileMonomial,vec,coeffProfile,exp,Erdos672FourCubicSUnitBase.degree,hi,hj,hk,
      Fin.prod_univ_succ] at hprod
    have hu : u=(1:ℚ)*w := by linarith [h0,h2]
    have hv : v=(-1:ℚ)*w := by linarith [h0,h2]
    rw [hu,hv] at hprod
    have hclass : (3:ℚ)=(q/w)^3*d^2 := by
      field_simp
      nlinarith only [hprod]
    exact False.elim ((no_cube_times_unit_pow 3 3 1 2
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      d (q/w) hd hunit3) hclass)
  · rcases hcase with ⟨hi,hj,hk⟩
    norm_num [ev,exp,hi,hj,hk] at h0 h2
    norm_num [vecProfile,profileMonomial,vec,coeffProfile,exp,Erdos672FourCubicSUnitBase.degree,hi,hj,hk,
      Fin.prod_univ_succ] at hprod
    have hu : u=(2:ℚ)*w := by linarith [h0,h2]
    have hv : v=(-1:ℚ)*w := by linarith [h0,h2]
    rw [hu,hv] at hprod
    have hclass : (24:ℚ)=(q/w)^3*d^2 := by
      field_simp
      nlinarith only [hprod]
    exact False.elim ((no_cube_times_unit_pow 3 24 1 2
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      d (q/w) hd hunit3) hclass)
  · rcases hcase with ⟨hi,hj,hk⟩
    norm_num [ev,exp,hi,hj,hk] at h0 h2
    norm_num [vecProfile,profileMonomial,vec,coeffProfile,exp,Erdos672FourCubicSUnitBase.degree,hi,hj,hk,
      Fin.prod_univ_succ] at hprod
    have hu : u=(3:ℚ)*w := by linarith [h0,h2]
    have hv : v=(-1:ℚ)*w := by linarith [h0,h2]
    rw [hu,hv] at hprod
    have hclass : (81:ℚ)=(q/w)^3*d^2 := by
      field_simp
      nlinarith only [hprod]
    exact False.elim ((no_cube_times_unit_pow 3 81 4 2
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      d (q/w) hd hunit3) hclass)
  · rcases hcase with ⟨hi,hj,hk⟩
    norm_num [ev,exp,hi,hj,hk] at h0 h2
    norm_num [vecProfile,profileMonomial,vec,coeffProfile,exp,Erdos672FourCubicSUnitBase.degree,hi,hj,hk,
      Fin.prod_univ_succ] at hprod
    have hu : u=(1:ℚ)*w := by linarith [h0,h2]
    have hv : v=(-1:ℚ)*w := by linarith [h0,h2]
    rw [hu,hv] at hprod
    have hclass : (2:ℚ)=(q/w)^3*d^2 := by
      field_simp
      nlinarith only [hprod]
    exact False.elim ((no_cube_times_unit_pow 2 2 1 2
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      d (q/w) hd hunit2) hclass)
  · rcases hcase with ⟨hi,hj,hk⟩
    norm_num [ev,exp,hi,hj,hk] at h0 h2
    norm_num [vecProfile,profileMonomial,vec,coeffProfile,exp,Erdos672FourCubicSUnitBase.degree,hi,hj,hk,
      Fin.prod_univ_succ] at hprod
    have hu : u=(2:ℚ)*w := by linarith [h0,h2]
    have hv : v=(-1:ℚ)*w := by linarith [h0,h2]
    rw [hu,hv] at hprod
    have hclass : (9:ℚ)=(q/w)^3*d^2 := by
      field_simp
      nlinarith only [hprod]
    exact False.elim ((no_cube_times_unit_pow 3 9 2 2
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      d (q/w) hd hunit3) hclass)
  · rcases hcase with ⟨hi,hj,hk⟩
    norm_num [ev,exp,hi,hj,hk] at h0 h2
    norm_num [vecProfile,profileMonomial,vec,coeffProfile,exp,Erdos672FourCubicSUnitBase.degree,hi,hj,hk,
      Fin.prod_univ_succ] at hprod
    have hu : u=(1:ℚ)*w := by linarith [h0,h2]
    have hv : v=(-1:ℚ)*w := by linarith [h0,h2]
    rw [hu,hv] at hprod
    have hclass : (12:ℚ)=(q/w)^3*d^4 := by
      field_simp
      nlinarith only [hprod]
    exact False.elim ((no_cube_times_unit_pow 3 12 1 4
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      d (q/w) hd hunit3) hclass)
  · rcases hcase with ⟨hi,hj,hk⟩
    norm_num [ev,exp,hi,hj,hk] at h0 h2
    norm_num [vecProfile,profileMonomial,vec,coeffProfile,exp,Erdos672FourCubicSUnitBase.degree,hi,hj,hk,
      Fin.prod_univ_succ] at hprod
    have hu : u=(1:ℚ)*w := by linarith [h0,h2]
    have hv : v=(-1:ℚ)*w := by linarith [h0,h2]
    rw [hu,hv] at hprod
    have hclass : (18:ℚ)=(q/w)^3*d^2 := by
      field_simp
      nlinarith only [hprod]
    exact False.elim ((no_cube_times_unit_pow 3 18 2 2
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      d (q/w) hd hunit3) hclass)
  · rcases hcase with ⟨hi,hj,hk⟩
    norm_num [ev,exp,hi,hj,hk] at h0 h2
    norm_num [vecProfile,profileMonomial,vec,coeffProfile,exp,Erdos672FourCubicSUnitBase.degree,hi,hj,hk,
      Fin.prod_univ_succ] at hprod
    have hu : u=(2:ℚ)*w := by linarith [h0,h2]
    have hv : v=(-1:ℚ)*w := by linarith [h0,h2]
    rw [hu,hv] at hprod
    have hclass : (216:ℚ)=(q/w)^3*d^4 := by
      field_simp
      nlinarith only [hprod]
    have hq : q ≠ 0 := by
      intro hq
      rw [hq] at hclass
      norm_num at hclass
    have hclass' : 216*w^3=q^3*d^4 := by
      field_simp at hclass
      nlinarith only [hclass]
    refine ⟨6*w/(q*d),?_⟩
    field_simp
    nlinarith only [hclass']
  · rcases hcase with ⟨hi,hj,hk⟩
    norm_num [ev,exp,hi,hj,hk] at h0 h2
    norm_num [vecProfile,profileMonomial,vec,coeffProfile,exp,Erdos672FourCubicSUnitBase.degree,hi,hj,hk,
      Fin.prod_univ_succ] at hprod
    have hu : u=(1:ℚ)*w := by linarith [h0,h2]
    have hv : v=(-1:ℚ)*w := by linarith [h0,h2]
    rw [hu,hv] at hprod
    have hclass : (72:ℚ)=(q/w)^3*d^4 := by
      field_simp
      nlinarith only [hprod]
    exact False.elim ((no_cube_times_unit_pow 3 72 2 4
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      d (q/w) hd hunit3) hclass)
  · rcases hcase with ⟨hi,hj,hk⟩
    norm_num [ev,exp,hi,hj,hk] at h0 h2
    norm_num [vecProfile,profileMonomial,vec,coeffProfile,exp,Erdos672FourCubicSUnitBase.degree,hi,hj,hk,
      Fin.prod_univ_succ] at hprod
    have hu : u=(1:ℚ)*w := by linarith [h0,h2]
    have hv : v=(-2:ℚ)*w := by linarith [h0,h2]
    rw [hu,hv] at hprod
    have hclass : (24:ℚ)=(q/w)^3*d^3 := by
      field_simp
      nlinarith only [hprod]
    exact False.elim ((no_cube_times_unit_pow 3 24 1 3
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      d (q/w) hd hunit3) hclass)
  · rcases hcase with ⟨hi,hj,hk⟩
    norm_num [ev,exp,hi,hj,hk] at h0 h2
    norm_num [vecProfile,profileMonomial,vec,coeffProfile,exp,Erdos672FourCubicSUnitBase.degree,hi,hj,hk,
      Fin.prod_univ_succ] at hprod
    have hu : u=(2:ℚ)*w := by linarith [h0,h2]
    have hv : v=(-3:ℚ)*w := by linarith [h0,h2]
    rw [hu,hv] at hprod
    have hclass : (162:ℚ)=(q/w)^3*d^3 := by
      field_simp
      nlinarith only [hprod]
    exact False.elim ((no_cube_times_unit_pow 3 162 4 3
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      d (q/w) hd hunit3) hclass)
  · rcases hcase with ⟨hi,hj,hk⟩
    norm_num [ev,exp,hi,hj,hk] at h0 h2
    norm_num [vecProfile,profileMonomial,vec,coeffProfile,exp,Erdos672FourCubicSUnitBase.degree,hi,hj,hk,
      Fin.prod_univ_succ] at hprod
    have hu : u=(1/2:ℚ)*w := by linarith [h0,h2]
    have hv : v=(-3/2:ℚ)*w := by linarith [h0,h2]
    rw [hu,hv] at hprod
    have hclass : (81:ℚ)=(q/w)^3*d^3 := by
      field_simp
      nlinarith only [hprod]
    exact False.elim ((no_cube_times_unit_pow 3 81 4 3
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      d (q/w) hd hunit3) hclass)
  · rcases hcase with ⟨hi,hj,hk⟩
    norm_num [ev,exp,hi,hj,hk] at h0 h2
    norm_num [vecProfile,profileMonomial,vec,coeffProfile,exp,Erdos672FourCubicSUnitBase.degree,hi,hj,hk,
      Fin.prod_univ_succ] at hprod
    have hu : u=(-1:ℚ)*w := by linarith [h0,h2]
    have hv : v=(4:ℚ)*w := by linarith [h0,h2]
    rw [hu,hv] at hprod
    have hclass : (1152:ℚ)=(q/w)^3*d^5 := by
      field_simp
      nlinarith only [hprod]
    exact False.elim ((no_cube_times_unit_pow 3 1152 2 5
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      d (q/w) hd hunit3) hclass)
  · rcases hcase with ⟨hi,hj,hk⟩
    norm_num [ev,exp,hi,hj,hk] at h0 h2
    norm_num [vecProfile,profileMonomial,vec,coeffProfile,exp,Erdos672FourCubicSUnitBase.degree,hi,hj,hk,
      Fin.prod_univ_succ] at hprod
    have hu : u=(1:ℚ)*w := by linarith [h0,h2]
    have hv : v=(-2:ℚ)*w := by linarith [h0,h2]
    rw [hu,hv] at hprod
    have hclass : (36:ℚ)=(q/w)^3*d^3 := by
      field_simp
      nlinarith only [hprod]
    exact False.elim ((no_cube_times_unit_pow 3 36 2 3
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      d (q/w) hd hunit3) hclass)
  · rcases hcase with ⟨hi,hj,hk⟩
    norm_num [ev,exp,hi,hj,hk] at h0 h2
    norm_num [vecProfile,profileMonomial,vec,coeffProfile,exp,Erdos672FourCubicSUnitBase.degree,hi,hj,hk,
      Fin.prod_univ_succ] at hprod
    have hu : u=(-1:ℚ)*w := by linarith [h0,h2]
    have hv : v=(4:ℚ)*w := by linarith [h0,h2]
    rw [hu,hv] at hprod
    have hclass : (648:ℚ)=(q/w)^3*d^5 := by
      field_simp
      nlinarith only [hprod]
    exact False.elim ((no_cube_times_unit_pow 3 648 4 5
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      d (q/w) hd hunit3) hclass)


lemma pairwise_swap12 (e f g : Fin 4 → ℕ) (h : pairwiseDisjoint e f g) :
    pairwiseDisjoint f e g := by
  intro i
  obtain ⟨h1,h2,h3⟩ := h i
  exact ⟨h1.symm,h3,h2⟩

lemma pairwise_swap23 (e f g : Fin 4 → ℕ) (h : pairwiseDisjoint e f g) :
    pairwiseDisjoint e g f := by
  intro i
  obtain ⟨h1,h2,h3⟩ := h i
  exact ⟨h2,h1,h3.symm⟩

/-- The same conclusion for arbitrary order of the three monomials. -/
theorem unordered_relation_cubeclass_forces_cube_step
    (i j k : Fin 35) (u v w q d : ℚ)
    (hu : u≠0) (hv : v≠0) (hw : w≠0)
    (hdis : pairwiseDisjoint (vec i) (vec j) (vec k))
    (hvar : Erdos672FourCubicSUnitBase.degree i.val+Erdos672FourCubicSUnitBase.degree j.val+Erdos672FourCubicSUnitBase.degree k.val ≠ 0)
    (hrel : C u*mono i.val+C v*mono j.val+C w*mono k.val=0)
    (hd : d≠0) (hunit2 : padicValRat 2 d=0) (hunit3 : padicValRat 3 d=0)
    (hprod : -(u*v*w)/2*vecProfile i*vecProfile j*vecProfile k =
      q^3*d^(Erdos672FourCubicSUnitBase.degree i.val+Erdos672FourCubicSUnitBase.degree j.val+Erdos672FourCubicSUnitBase.degree k.val)) :
    ∃ t : ℚ, d=t^3 := by
  have hmin := relation_all_minors_nonzero i j k u v w hu hv hw (vec_disjoint i j k hdis) hvar hrel
  have hneij : i.val ≠ j.val := by
    intro h
    apply hmin.1
    rw [h]; ring
  have hneik : i.val ≠ k.val := by
    intro h
    apply hmin.2.1
    rw [h]; ring
  have hnejk : j.val ≠ k.val := by
    intro h
    apply hmin.2.2
    rw [h]; ring
  have run (i j k : Fin 35) (u v w : ℚ)
      (hdis : pairwiseDisjoint (vec i) (vec j) (vec k))
      (hij : i.val < j.val) (hjk : j.val < k.val) (hw : w≠0)
      (hrel : C u*mono i.val+C v*mono j.val+C w*mono k.val=0)
      (hprod : -(u*v*w)/2*vecProfile i*vecProfile j*vecProfile k =
        q^3*d^(Erdos672FourCubicSUnitBase.degree i.val+Erdos672FourCubicSUnitBase.degree j.val+Erdos672FourCubicSUnitBase.degree k.val)) :
      ∃ t : ℚ, d=t^3 :=
    sorted_relation_cubeclass_forces_cube_step i j k u v w q d hij hjk
      (vec_disjoint i j k hdis) hw hrel hd hunit2 hunit3 hprod
  by_cases hij : i.val < j.val
  · by_cases hjk : j.val < k.val
    · exact run i j k u v w hdis hij hjk hw hrel hprod
    · by_cases hik : i.val < k.val
      · refine run i k j u w v ?_ hik (by omega) hv ?_ ?_
        · exact pairwise_swap23 _ _ _ hdis
        · linear_combination hrel
        · simp only [Nat.add_comm,Nat.add_left_comm] at hprod ⊢
          linear_combination hprod
      · refine run k i j w u v ?_ (by omega) hij hv ?_ ?_
        · exact pairwise_swap12 _ _ _ (pairwise_swap23 _ _ _ hdis)
        · linear_combination hrel
        · simp only [Nat.add_comm,Nat.add_left_comm] at hprod ⊢
          linear_combination hprod
  · by_cases hik : i.val < k.val
    · refine run j i k v u w ?_ (by omega) hik hw ?_ ?_
      · exact pairwise_swap12 _ _ _ hdis
      · linear_combination hrel
      · simp only [Nat.add_comm,Nat.add_left_comm] at hprod ⊢
        linear_combination hprod
    · by_cases hjk : j.val < k.val
      · refine run j k i v w u ?_ hjk (by omega) hu ?_ ?_
        · exact pairwise_swap23 _ _ _ (pairwise_swap12 _ _ _ hdis)
        · linear_combination hrel
        · simp only [Nat.add_comm,Nat.add_left_comm] at hprod ⊢
          linear_combination hprod
      · refine run k j i w v u ?_ (by omega) (by omega) hu ?_ ?_
        · exact pairwise_swap12 _ _ _ (pairwise_swap23 _ _ _ (pairwise_swap12 _ _ _ hdis))
        · linear_combination hrel
        · simp only [Nat.add_comm,Nat.add_left_comm] at hprod ⊢
          linear_combination hprod


/-- A normalized positive monomial AP relation can acquire the mixed-profile
cubeclass after step scaling at 2- and 3-unit `d` only if `d` is a cube. -/
theorem normalized_monomial_AP_cubeclass_forces_cube_step
    (e f g : Fin 4 → ℕ) (u v w q d : ℚ)
    (hu : 0<u) (hv : 0<v) (hw : 0<w)
    (hnc : ∀ i, e i=0 ∨ f i=0 ∨ g i=0)
    (hap : C u*mon4 e+C w*mon4 g=C (2*v)*mon4 f)
    (hne : C u*mon4 e ≠ C v*mon4 f)
    (hd : d≠0) (hunit2 : padicValRat 2 d=0) (hunit3 : padicValRat 3 d=0)
    (hprod : u*v*w*profileMonomial e*profileMonomial f*profileMonomial g =
      q^3*d^((∑ i : Fin 4, e i)+(∑ i : Fin 4, f i)+(∑ i : Fin 4, g i))) :
    ∃ t : ℚ, d=t^3 := by
  have hdis := relation_normalized_implies_disjoint e f g u v w
    (ne_of_gt hu) (ne_of_gt hv) (ne_of_gt hw) hnc hap
  by_cases hvar : (∑ i : Fin 4, e i) ≠ 0 ∨
      (∑ i : Fin 4, f i) ≠ 0 ∨ (∑ i : Fin 4, g i) ≠ 0
  · have hsum : C u*mon4 e+C (-2*v)*mon4 f+C w*mon4 g=0 := by
      rw [show (-2*v:ℚ)= -(2*v) by ring, map_neg, neg_mul]
      linear_combination hap
    have hvne : (-2*v:ℚ) ≠ 0 := by nlinarith
    obtain ⟨he,hf,hg⟩ := mon4_abc_degree_bound e f g u (-2*v) w
      (ne_of_gt hu) hvne (ne_of_gt hw) (fun i => (hdis i).1) hsum hvar
    obtain ⟨i,hi⟩ := vec_complete e he
    obtain ⟨j,hj⟩ := vec_complete f hf
    obtain ⟨k,hk⟩ := vec_complete g hg
    have hdis' : pairwiseDisjoint (vec i) (vec j) (vec k) := by
      simpa only [hi,hj,hk] using hdis
    have hvar' : Erdos672FourCubicSUnitBase.degree i.val+
        Erdos672FourCubicSUnitBase.degree j.val+Erdos672FourCubicSUnitBase.degree k.val ≠ 0 := by
      rw [←vec_degree,←vec_degree,←vec_degree,hi,hj,hk]
      rcases hvar with h | h | h <;> omega
    have hsum' : C u*mono i.val+C (-2*v)*mono j.val+C w*mono k.val=0 := by
      rw [←vec_mon4,←vec_mon4,←vec_mon4,hi,hj,hk]
      exact hsum
    have hprod' : -(u*(-2*v)*w)/2*vecProfile i*vecProfile j*vecProfile k =
        q^3*d^(Erdos672FourCubicSUnitBase.degree i.val+
          Erdos672FourCubicSUnitBase.degree j.val+Erdos672FourCubicSUnitBase.degree k.val) := by
      rw [←vec_degree,←vec_degree,←vec_degree,hi,hj,hk]
      simp only [vecProfile,hi,hj,hk]
      linear_combination hprod
    exact unordered_relation_cubeclass_forces_cube_step i j k u (-2*v) w q d
      (ne_of_gt hu) hvne (ne_of_gt hw) hdis' hvar' hsum' hd hunit2 hunit3 hprod'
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
    have hp' : u*v*w=q^3 := by simpa [profileMonomial] using hprod
    exact False.elim ((Erdos672CubicDescent.positive_rational_AP_product_not_cube
      u v w q hu hv hw hap' hne') hp')


/-- Arbitrary Laurent products and quotients obey the same local obstruction:
if the profile supplies a cube product for a point-free AP identity and the
step is a 2- and 3-unit, then the step itself must be a rational cube. -/
theorem laurent_monomial_AP_cubeclass_forces_cube_step
    (e f g : Fin 4 → ℤ) (u v w q d : ℚ)
    (hu : 0<u) (hv : 0<v) (hw : 0<w)
    (hap : (algebraMap (Polynomial ℚ) (RatFunc ℚ)) (C u)*rationalMon e +
      (algebraMap (Polynomial ℚ) (RatFunc ℚ)) (C w)*rationalMon g =
      (algebraMap (Polynomial ℚ) (RatFunc ℚ)) (C (2*v))*rationalMon f)
    (hne : (algebraMap (Polynomial ℚ) (RatFunc ℚ)) (C u)*rationalMon e ≠
      (algebraMap (Polynomial ℚ) (RatFunc ℚ)) (C v)*rationalMon f)
    (hd : d≠0) (hunit2 : padicValRat 2 d=0) (hunit3 : padicValRat 3 d=0)
    (hprod : u*v*w*coeffMonZ e*coeffMonZ f*coeffMonZ g =
      q^3*d^((∑ i : Fin 4, e i)+(∑ i : Fin 4, f i)+(∑ i : Fin 4, g i))) :
    ∃ t : ℚ, d=t^3 := by
  obtain ⟨m,E,F,G,c,hstr,hmodiff,_,_,_⟩ :=
    normalize_three_laurent_monomials (fun _ => (1:ℚˣ)) e f g
  have he (i : Fin 4) : e i=m i+(E i:ℤ) := (hstr i).1
  have hf (i : Fin 4) : f i=m i+(F i:ℤ) := (hstr i).2.1
  have hg (i : Fin 4) : g i=m i+(G i:ℤ) := (hstr i).2.2.1
  have h0 (i : Fin 4) : E i=0 ∨ F i=0 ∨ G i=0 := (hstr i).2.2.2
  have hsume : (∑ i : Fin 4, e i)=(∑ i : Fin 4, m i)+(∑ i : Fin 4, (E i:ℤ)) := by
    calc
      _ = ∑ i : Fin 4, (m i+(E i:ℤ)) := by apply Finset.sum_congr rfl; intro i hi; exact he i
      _ = _ := Finset.sum_add_distrib
  have hsumf : (∑ i : Fin 4, f i)=(∑ i : Fin 4, m i)+(∑ i : Fin 4, (F i:ℤ)) := by
    calc
      _ = ∑ i : Fin 4, (m i+(F i:ℤ)) := by apply Finset.sum_congr rfl; intro i hi; exact hf i
      _ = _ := Finset.sum_add_distrib
  have hsumg : (∑ i : Fin 4, g i)=(∑ i : Fin 4, m i)+(∑ i : Fin 4, (G i:ℤ)) := by
    calc
      _ = ∑ i : Fin 4, (m i+(G i:ℤ)) := by apply Finset.sum_congr rfl; intro i hi; exact hg i
      _ = _ := Finset.sum_add_distrib
  have hsum : (∑ i : Fin 4, e i)+(∑ i : Fin 4, f i)+(∑ i : Fin 4, g i) =
      3*(∑ i : Fin 4, m i)+(((∑ i : Fin 4, E i)+(∑ i : Fin 4, F i)+
        (∑ i : Fin 4, G i):ℕ):ℤ) := by
    rw [hsume,hsumf,hsumg]
    simp only [Nat.cast_add, Nat.cast_sum]
    ring
  let r : RatFunc ℚ := ∏ i : Fin 4, (rationalFac i)^(m i)
  have hr : r ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro i hi
    exact zpow_ne_zero _ (rationalFac_ne_zero i)
  have heR : rationalMon e=r*(∏ i : Fin 4, (rationalFac i)^(E i)) :=
    factor_laurent_monomial rationalFac rationalFac_ne_zero e m E he
  have hfR : rationalMon f=r*(∏ i : Fin 4, (rationalFac i)^(F i)) :=
    factor_laurent_monomial rationalFac rationalFac_ne_zero f m F hf
  have hgR : rationalMon g=r*(∏ i : Fin 4, (rationalFac i)^(G i)) :=
    factor_laurent_monomial rationalFac rationalFac_ne_zero g m G hg
  rw [heR,hfR,hgR] at hap
  rw [heR,hfR] at hne
  have hap' : C u*mon4 E+C w*mon4 G=C (2*v)*mon4 F := by
    apply (RatFunc.algebraMap_injective ℚ)
    simp only [map_add,map_mul,map_mon4]
    apply mul_left_cancel₀ hr
    simp only [map_mul] at hap
    linear_combination hap
  have hne' : C u*mon4 E ≠ C v*mon4 F := by
    intro hh
    apply hne
    have hh' := congrArg (algebraMap (Polynomial ℚ) (RatFunc ℚ)) hh
    simp only [map_mul,map_mon4] at hh'
    linear_combination r*hh'
  let s : ℚ := ∏ i : Fin 4, (coeffProfile i)^(m i)
  have hs : s ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro i hi
    exact zpow_ne_zero _ (coeffProfile_ne_zero i)
  have heC : coeffMonZ e=s*profileMonomial E :=
    factor_laurent_monomial coeffProfile coeffProfile_ne_zero e m E he
  have hfC : coeffMonZ f=s*profileMonomial F :=
    factor_laurent_monomial coeffProfile coeffProfile_ne_zero f m F hf
  have hgC : coeffMonZ g=s*profileMonomial G :=
    factor_laurent_monomial coeffProfile coeffProfile_ne_zero g m G hg
  have hp3 : d^(3*(∑ i : Fin 4, m i)) = (d^(∑ i : Fin 4, m i))^3 := by
    rw [mul_comm,zpow_mul]
    simp
  rw [heC,hfC,hgC,hsum,zpow_add₀ hd,hp3,zpow_natCast] at hprod
  have hp' : u*v*w*profileMonomial E*profileMonomial F*profileMonomial G =
      (q*(d^(∑ i : Fin 4, m i))/s)^3 *
        d^((∑ i : Fin 4, E i)+(∑ i : Fin 4, F i)+(∑ i : Fin 4, G i)) := by
    field_simp
    nlinarith only [hprod]
  exact normalized_monomial_AP_cubeclass_forces_cube_step E F G u v w
    (q*(d^(∑ i : Fin 4, m i))/s) d hu hv hw h0 hap' hne' hd hunit2 hunit3 hp'

/-- For an actual hypothetical primitive positive k=4 power witness, even
using its forced local 2- and 3-unit information, no positive point-free
Laurent-monomial AP identity can obtain a cube product purely from the
mixed-profile coefficients and step cubeclass. -/
theorem no_laurent_AP_cubeclass_for_hypothetical_primitive_power
    (n d Q l : ℕ) (hn : 0<n) (hd : 0<d) (hcop : n.Coprime d)
    (hl : 3∣l) (hp : product4 n d=Q^l)
    (e f g : Fin 4 → ℤ) (u v w q : ℚ)
    (hu : 0<u) (hv : 0<v) (hw : 0<w)
    (hap : (algebraMap (Polynomial ℚ) (RatFunc ℚ)) (C u)*rationalMon e +
      (algebraMap (Polynomial ℚ) (RatFunc ℚ)) (C w)*rationalMon g =
      (algebraMap (Polynomial ℚ) (RatFunc ℚ)) (C (2*v))*rationalMon f)
    (hne : (algebraMap (Polynomial ℚ) (RatFunc ℚ)) (C u)*rationalMon e ≠
      (algebraMap (Polynomial ℚ) (RatFunc ℚ)) (C v)*rationalMon f) :
    u*v*w*coeffMonZ e*coeffMonZ f*coeffMonZ g ≠
      q^3*(d:ℚ)^((∑ i : Fin 4, e i)+(∑ i : Fin 4, f i)+(∑ i : Fin 4, g i)) := by
  have hnec := necessary_conditions_multiple_three hn hd hcop hl hp
  have h2 : padicValRat 2 (d:ℚ)=0 := by
    rw [padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd hnec.2.1]
    rfl
  have h3 : padicValRat 3 (d:ℚ)=0 := by
    rw [padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd hnec.2.2.1]
    rfl
  obtain ⟨t,ht⟩ := hl
  have hp3 : product4 n d=(Q^t)^3 := by
    rw [ht] at hp
    simpa only [pow_mul, Nat.mul_comm 3 t] using hp
  have hpq : (n:ℚ)*((n:ℚ)+d)*((n:ℚ)+2*d)*((n:ℚ)+3*d) = ((Q^t:ℕ):ℚ)^3 := by
    have hh : (n*(n+d)*(n+2*d)*(n+3*d) : ℕ)=(Q^t)^3 := hp3
    exact_mod_cast hh
  have hnq : (0:ℚ)<n := by exact_mod_cast hn
  have hdq : (0:ℚ)<d := by exact_mod_cast hd
  intro hclass
  obtain ⟨s,hs⟩ := laurent_monomial_AP_cubeclass_forces_cube_step e f g u v w q d
    hu hv hw hap hne (ne_of_gt hdq) h2 h3 hclass
  exact (positive_four_cube_product_impossible_for_cube_step n d ((Q^t:ℕ):ℚ) s hnq hdq hs) hpq

#print axioms no_laurent_AP_cubeclass_for_hypothetical_primitive_power
#print axioms no_cube_times_unit_pow
#print axioms sorted_relation_cubeclass_forces_cube_step
#print axioms unordered_relation_cubeclass_forces_cube_step
#print axioms normalized_monomial_AP_cubeclass_forces_cube_step
#print axioms laurent_monomial_AP_cubeclass_forces_cube_step

end Erdos672FourCubicSUnitLocal
