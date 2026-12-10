import Submission.PlaneFiniteIntersect
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.Radical.Basic

/-! # Plane partition: PolarCore -/
namespace Erdos104.Polar
open MvPolynomial Filter UniqueFactorizationMonoid
variable {k : Type*} [Field k]
noncomputable def direction (t : k) (f : MvPolynomial (Fin 2) k) := C t * pderiv 0 f + pderiv 1 f
lemma direction_mul (t : k) (f g : MvPolynomial (Fin 2) k) :
    direction t (f*g) = direction t f * g + f * direction t g := by
  simp only [direction, pderiv_mul]; ring
section Derivatives
variable {σ : Type*}
lemma pderiv_degree_lt (f : MvPolynomial σ k) (i : σ) (hd : 0 < f.totalDegree) :
    (pderiv i f).totalDegree < f.totalDegree := by
  classical
  apply (Finset.sup_lt_iff hd).mpr
  intro m hm
  have ne := mem_support_iff.mp hm
  rw [coeff_pderiv] at ne
  have h := le_totalDegree (mem_support_iff.mpr (left_ne_zero_of_mul ne))
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl] at h
  exact h
lemma pderiv_degree_le (f : MvPolynomial σ k) (i : σ) :
    (pderiv i f).totalDegree ≤ f.totalDegree := by
  rcases f.totalDegree.eq_zero_or_pos with h|h
  · rw [totalDegree_eq_zero_iff_eq_C] at h
    rw [h]; simp
  · exact (pderiv_degree_lt f i h).le
variable [CharZero k]
lemma exists_pderiv_ne (f : MvPolynomial σ k) (hd : 0 < f.totalDegree) :
    ∃ i, pderiv i f ≠ 0 := by
  classical
  by_contra! h
  apply hd.ne'
  apply (totalDegree_eq_zero_iff σ f).mpr
  intro m hm i
  by_contra hi
  let e := Finsupp.single i 1
  let m' := m - e
  have he : m' + e = m := tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero hi))
  have hz : coeff m' (pderiv i f) = 0 := by rw [h,coeff_zero]
  rw [coeff_pderiv, show m' + Finsupp.single i 1 = m from he] at hz
  have hpos : (m' i : k) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (m' i)
  exact hpos ((mul_eq_zero.mp hz).resolve_left (mem_support_iff.mp hm))
end Derivatives
lemma direction_degree_lt {f : MvPolynomial (Fin 2) k} (hd : 0 < f.totalDegree) (t : k) :
    (direction t f).totalDegree < f.totalDegree := by
  apply (totalDegree_add ..).trans_lt
  apply max_lt
  · apply (totalDegree_mul ..).trans_lt
    simpa using pderiv_degree_lt f 0 hd
  · exact pderiv_degree_lt f 1 hd
private lemma totalDegree_pos_irreducible (f : MvPolynomial (Fin 2) k) (hi : Irreducible f) :
    0 < f.totalDegree := by
  by_contra! h
  have he := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero h)
  have hn : coeff 0 f ≠ 0 := fun hc => hi.ne_zero (by rw [he,hc,map_zero])
  exact hi.not_isUnit (he ▸ (isUnit_iff_ne_zero.mpr hn).map C)
lemma direction_zero_subsingleton [CharZero k] (f : MvPolynomial (Fin 2) k) (hd : 0 < f.totalDegree) :
    {t : k | direction t f = 0}.Subsingleton := by
  obtain ⟨i,hi⟩ := exists_pderiv_ne f hd
  intro t ht u hu
  change C t * pderiv 0 f + pderiv 1 f = 0 at ht
  change C u * pderiv 0 f + pderiv 1 f = 0 at hu
  by_contra ne
  have hdif : C (t-u) * pderiv 0 f = 0 := by rw [map_sub]; linear_combination ht - hu
  have h0 : pderiv 0 f = 0 := (mul_eq_zero.mp hdif).resolve_left (fun h => ne (sub_eq_zero.mp (C_eq_zero.mp h)))
  have h1 : pderiv 1 f = 0 := by simpa only [h0,mul_zero,zero_add] using ht
  fin_cases i <;> contradiction
private lemma eventually_irred [CharZero k] {f : MvPolynomial (Fin 2) k} (hi : Irreducible f) :
    ∀ᶠ t : k in cofinite, IsRelPrime f (direction t f) := by
  have hd := totalDegree_pos_irreducible f hi
  filter_upwards [(direction_zero_subsingleton f hd).finite.eventually_cofinite_notMem] with t ht
  exact hi.isRelPrime_iff_not_dvd.mpr (fun h => (direction_degree_lt hd t).not_ge (totalDegree_le_of_dvd_of_isDomain h ht))
private lemma rel_add (x y s : MvPolynomial (Fin 2) k) (hr : IsRelPrime x y) :
    IsRelPrime x (y + x*s) := by
  intro w hx hy
  exact hr hx (by simpa only [add_sub_cancel_right] using dvd_sub hy (dvd_mul_of_dvd_left hx s))
theorem eventually_direction [CharZero k] (f : MvPolynomial (Fin 2) k) (hn : f ≠ 0)
    (hs : Squarefree f) : ∀ᶠ t : k in cofinite, IsRelPrime f (direction t f) := by
  induction f using WfDvdMonoid.induction_on_irreducible with
  | zero => exact False.elim (hn rfl)
  | unit u hu => exact .of_forall fun _ => hu.isRelPrime_left
  | mul a i ha hi ih =>
    have hr := IsRelPrime.of_squarefree_mul hs
    filter_upwards [eventually_irred hi, ih ha hs.of_mul_right] with t hp hg
    rw [direction_mul]
    refine IsRelPrime.mul_left ?_ ?_
    · exact rel_add i (direction t i * a) (direction t a) (hp.mul_right hr)
    · rw [add_comm, mul_comm (direction t i) a]
      exact rel_add a (i * direction t a) (direction t i) (hr.symm.mul_right hg)
theorem exists_reduced [CharZero k] (f : MvPolynomial (Fin 2) k) (hf : f ≠ 0) :
    ∃ q : MvPolynomial (Fin 2) k, q ≠ 0 ∧ q.totalDegree ≤ f.totalDegree ∧
      (∀ x, eval x q = 0 ↔ eval x f = 0) ∧ Squarefree q ∧
      ∀ᶠ t : k in cofinite, IsRelPrime q (direction t q) := by
  let : StrongNormalizationMonoid (MvPolynomial (Fin 2) k) := UniqueFactorizationMonoid.strongNormalizationMonoid
  refine ⟨radical f,radical_ne_zero,totalDegree_le_of_dvd_of_isDomain radical_dvd_self hf,?_,
    squarefree_radical,eventually_direction _ radical_ne_zero squarefree_radical⟩
  intro x
  constructor
  · intro h
    obtain ⟨u,hu⟩ := radical_dvd_self (a := f)
    rw [hu,map_mul,h,zero_mul]
  · intro h
    obtain ⟨n,u,hu⟩ := exists_dvd_radical_self_pow hf
    have hz := congrArg (eval x) hu
    rw [map_pow,map_mul,h,zero_mul] at hz
    exact eq_zero_of_pow_eq_zero hz
end Erdos104.Polar
