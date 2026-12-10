import Submission.WeakSMT.LocalBounds

namespace Erdos104.Disc
open MvPolynomial
open Fuchs (val₂)
variable {K : Type*} [Field K]

/-- Rectangular monomial budget, position and derivative coordinates respectively. -/
def RectBound (p : Biv K) (d l : ℕ) : Prop := ∀ m ∈ p.support, m 0 ≤ d ∧ m 1 ≤ l

lemma val₂sum (p : Biv K) (x y : K) :
    val₂ p x y = ∑ m ∈ p.support, coeff m p * (x^(m 0)*y^(m 1)) := by
  rw [val₂, MvPolynomial.eval_eq']
  simp [Fin.prod_univ_two]

lemma pderiv_bound (p : Biv K) {d l : ℕ} (hb : RectBound p d (l+1)) : RectBound (pderiv 1 p) d l := by
  intro m hm
  rw [mem_support_iff, coeff_pderiv] at hm
  have hc := hb (m+Finsupp.single 1 1) (mem_support_iff.mpr (left_ne_zero_of_mul hm))
  simpa [Finsupp.single_apply] using hc

lemma vertical_of_derivative [CharZero K] (p : Biv K) (h : pderiv 1 p = 0) :
    ∀ m ∈ p.support, m 1 = 0 := by
  classical
  intro m hm
  by_contra! hn
  let k := m - Finsupp.single 1 1
  have hle : Finsupp.single 1 1 ≤ m := by
    intro j
    simp only [Finsupp.single_apply]
    split <;> rename_i t
    · subst j; omega
    · omega
  have hsum : k+Finsupp.single 1 1 = m := tsub_add_cancel_of_le hle
  have hh := coeff_pderiv (i := 1) p k
  rw [h, coeff_zero,hsum] at hh
  exact (mul_ne_zero (mem_support_iff.mp hm) (Nat.cast_add_one_ne_zero _)) hh.symm

lemma finite_vertical [CharZero K] (p : Biv K) (hp : p≠0) (vert : ∀ m ∈ p.support, m 1=0)
    (D : K→K) : {x : K | val₂ p x (D x)=0}.Finite := by
  classical
  let f : Polynomial K := ∑ m ∈ p.support, Polynomial.C (coeff m p) * Polynomial.X^(m 0)
  have hf : f ≠ 0 := by
    obtain ⟨m,hm⟩ := MvPolynomial.support_nonempty.mpr hp
    have coeffeq : f.coeff (m 0) = coeff m p := by
      simp only [f,Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
      rw [Finset.sum_eq_single m (fun j hj hne => ?_) (by simp [hm])]
      · simp
      · rw [if_neg]
        intro h0
        apply hne
        ext i
        have hi : i=0 ∨ i=1 := by fin_cases i <;> decide
        rcases hi with rfl|rfl
        · omega
        · rw [vert _ hj, vert _ hm]
    intro hz
    rw [hz,Polynomial.coeff_zero] at coeffeq
    exact (mem_support_iff.mp hm) coeffeq.symm
  apply (Polynomial.finite_setOfPred_isRoot hf).subset
  intro s hs
  change f.eval s = 0
  change val₂ p s (D s)=0 at hs
  simp only [val₂sum] at hs
  rw [← hs]
  simp only [f,Polynomial.eval_finsetSum,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_X]
  exact Finset.sum_congr rfl fun m hm => by rw [vert m hm,pow_zero,mul_one]

variable {F V : Type*} [Field F]
namespace Atlas

lemma eval_height (G : Atlas K F V) (p : Biv K) {d l : ℕ} (hb : RectBound p d l) :
    ∃ B₀ : ℕ, ∀ x y, G.h (val₂ p x y) ≤ d*G.h x+l*G.h y+B₀ := by
  classical
  refine ⟨∑ m ∈ p.support, G.h (coeff m p), fun x y => ?_⟩
  obtain ⟨T,hT⟩ := G.exists_poles (val₂ p x y)
  rw [hT]
  calc
    _ ≤ ∑ v ∈ T, (((∑ m ∈ p.support, pole ((G.c v).e (coeff m p))) +
        d*pole ((G.c v).e x)) + l*pole ((G.c v).e y)) := by
      apply Finset.sum_le_sum
      intro v _
      rw [val₂sum,map_sum]
      apply pole_sum
      intro m hm
      rw [map_mul,map_mul,map_pow,map_pow]
      have hu := hb m hm
      have hs := Finset.single_le_sum (fun j _ => Nat.zero_le (pole ((G.c v).e (coeff j p)))) hm
      calc _ ≤ pole ((G.c v).e (coeff m p))+(pole ((G.c v).e x ^ (m 0))+pole ((G.c v).e y ^ (m 1))) :=
             (pole_mul _ _).trans (Nat.add_le_add_left (pole_mul _ _) _)
           _ ≤ _ := by
             rw [add_assoc]
             apply Nat.add_le_add hs
             apply Nat.add_le_add ((pole_pow _ _).trans (Nat.mul_le_mul_right _ hu.1))
             exact (pole_pow _ _).trans (Nat.mul_le_mul_right _ hu.2)
    _ ≤ _ := by
      rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,Finset.sum_comm]
      have H := Finset.sum_le_sum (s := p.support) (fun m _ => G.sum_pole_le T (coeff m p))
      have h₁ := Nat.mul_le_mul_left d (G.sum_pole_le T x)
      have h₂ := Nat.mul_le_mul_left l (G.sum_pole_le T y)
      omega
end Atlas
end Erdos104.Disc
