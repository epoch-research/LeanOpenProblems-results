import Submission.SupportAmbCover

/-! A fixed candidate circle has at most `2 * d` supported occupants if it also
has a point off the support. There are no exceptions at tangencies or vertical
sites. The empty menu can be used when the circle is entirely contained in the
support. -/

namespace Erdos104.SupportCircleMenu
open SupportAmbField (Pt val unit)
open SupportAmbCover (split cart)
open Polynomial

variable {k : Type*} [Field k]
private abbrev Plane (k : Type*) [Field k] := MvPolynomial (Fin 2) k

private theorem sum_cap {P : Plane k} {m : Fin 2 →₀ ℕ} (hm : m ∈ P.support) :
    m 0 + m 1 ≤ P.totalDegree := by
  have h : m.degree ≤ P.totalDegree := MvPolynomial.le_totalDegree hm
  simpa only [Finsupp.degree_eq_sum,Fin.sum_univ_two] using h

noncomputable def sectionPoly (P : Plane k) (q : Pt k) : k[X] :=
  ∑ m ∈ P.support, C (P.coeff m) * (C q.1 + X) ^ (m 0) * (C q.2 * X + 1) ^ (m 1) * X^(P.totalDegree - m 1)

theorem degree_sectionPoly (P : Plane k) (q : Pt k) : (sectionPoly P q).natDegree ≤ 2 * P.totalDegree := by
  apply natDegree_sum_le_of_forall_le
  intro m hm
  have d0 : (C q.1 + X : k[X]).natDegree ≤ 1 := (natDegree_add_le ..).trans (by simp)
  have d1 : (C q.2 * X + 1 : k[X]).natDegree ≤ 1 := (natDegree_add_le ..).trans
    (by simpa using (natDegree_mul_le (p := C q.2) (q := (X : k[X]))).trans (by simp))
  have e0 := (natDegree_pow_le (p := C q.1 + X) (n := m 0)).trans (Nat.mul_le_mul_left _ d0)
  have e1 := (natDegree_pow_le (p := C q.2 * X + 1) (n := m 1)).trans (Nat.mul_le_mul_left _ d1)
  have e := calc
    _ ≤ ((C (P.coeff m) * (C q.1 + X) ^ m 0) * (C q.2 * X + 1) ^ m 1).natDegree +
      (X ^ (P.totalDegree - m 1) : k[X]).natDegree := natDegree_mul_le
    _ ≤ ( (C (P.coeff m) * (C q.1 + X) ^ m 0).natDegree +
      ((C q.2 * X + 1) ^ m 1).natDegree) + (X ^ (P.totalDegree - m 1) : k[X]).natDegree :=
      Nat.add_le_add_right (natDegree_mul_le) _
    _ ≤ ((C (P.coeff m)).natDegree + ((C q.1 + X) ^ m 0).natDegree +
      ((C q.2 * X + 1) ^ m 1).natDegree) + (X ^ (P.totalDegree - m 1) : k[X]).natDegree :=
      Nat.add_le_add_right (Nat.add_le_add_right natDegree_mul_le _) _
  apply e.trans
  simp only [natDegree_C,zero_add,natDegree_X_pow, mul_one] at *
  have := sum_cap hm
  omega

theorem eval_sectionPoly (P : Plane k) (q a : Pt k) (hu : unit q a) :
    (sectionPoly P q).eval (a.1-q.1) = (a.1-q.1)^P.totalDegree * val P a := by
  let t := a.1-q.1
  have h : t*(a.2-q.2)=1 := by dsimp [t]; unfold unit at hu; linear_combination hu
  have hb : q.2*t+1=t*a.2 := by linear_combination -h
  have hsum : val P a = ∑ m ∈ P.support, P.coeff m*(a.1^(m 0)*a.2^(m 1)) := by
    conv_lhs => rw [P.as_sum]
    simp only [val,map_sum,MvPolynomial.aeval_monomial,Algebra.algebraMap_self,RingHom.id_apply]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    rw [Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]; rfl
  dsimp only [sectionPoly]
  rw [eval_finsetSum, hsum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  change eval t _ = t^_ * _
  have hqf : q.1+t=a.1 := by dsimp [t];ring
  simp only [eval_mul,eval_C,eval_pow,eval_add,eval_X,eval_one,hqf,hb,mul_pow]
  have he := sum_cap hm
  have ee : t^(m 1)*t^(P.totalDegree-m 1)=t^P.totalDegree := by rw [← pow_add];congr 1;omega
  linear_combination (P.coeff m*a.1^(m 0)*a.2^(m 1))*ee

noncomputable def menu (P : Plane k) (q : Pt k) : Finset k := by
  classical exact (sectionPoly P q).roots.toFinset.image (fun t => q.1 + t)

theorem menu_card (P : Plane k) (q : Pt k) : (menu P q).card ≤ 2 * P.totalDegree := by
  classical
  exact Finset.card_image_le.trans ((Multiset.toFinset_card_le _).trans ((card_roots' _).trans (degree_sectionPoly ..)))

theorem mem_menu (P : Plane k) {q a b : Pt k} (ha : val P a ≠ 0) (hb : val P b = 0)
    (hqa : unit q a) (hqb : unit q b) : b.1 ∈ menu P q := by
  classical
  have hne : sectionPoly P q ≠ 0 := by
    intro hz
    have h := eval_sectionPoly P q a hqa
    rw [hz,eval_zero] at h
    apply ha
    apply (mul_eq_zero.mp h.symm).resolve_left
    apply pow_ne_zero
    unfold unit at hqa
    exact sub_ne_zero.mpr (sub_ne_zero.mp (left_ne_zero_of_mul_eq_one hqa)).symm
  apply Finset.mem_image.mpr
  refine ⟨b.1-q.1, Multiset.mem_toFinset.mpr ((mem_roots hne).mpr ?_), by ring⟩
  change (sectionPoly P q).eval (b.1-q.1) = 0
  rw [eval_sectionPoly P q b hqb, hb, mul_zero]

theorem cartesian_menu (F : MvPolynomial (Fin 2) ℝ) (hF : F ≠ 0) :
    ∃ B : Pt ℂ → Finset ℂ, (∀ q, (B q).card ≤ 2 * F.totalDegree) ∧
    ∀ (q : Pt ℂ) (a b : ℂ), MvPolynomial.eval (cart a) F ≠ 0 → MvPolynomial.eval (cart b) F = 0 →
      unit q (split a) → unit q (split b) → b ∈ B q := by
  obtain ⟨P,_,hdeg,he⟩ := SupportAmbCover.split_of_cartesian F hF
  refine ⟨menu P, fun q => (menu_card P q).trans (Nat.mul_le_mul_left _ hdeg),?_⟩
  intro q a b ha hb hqa hqb
  have h₁ : val P (split a) ≠ 0 := by rw [he]; exact_mod_cast ha
  have h₂ : val P (split b) = 0 := by rw [he,hb]; rfl
  exact mem_menu P h₁ h₂ hqa hqb

end Erdos104.SupportCircleMenu
