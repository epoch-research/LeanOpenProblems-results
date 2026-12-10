import Submission.Proof.CarrierLiftGeometry
import Submission.Proof.CarrierLiftTangent
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-! # Degree and factors of a real plane section

The chart may be vertical. No line factor over the ordered field, hence no
cubic divisor over that field, regardless of singularities. -/
namespace Audit104.CarrierLift
noncomputable section
open Matrix MvPolynomial
variable {K : Type*} [Field K]

def coord (o u v : P3 K) (i : Fin 3) : Bivar K := C (o i)+C (u i)*X 0+C (v i)*X 1
def sectionPoly (o u v : P3 K) : Bivar K := surface (coord o u v 0) (coord o u v 1) (coord o u v 2)

theorem section_line (o u v : P3 K) (a b s t : K) :
    val₂ (sectionPoly o u v) (Polynomial.C a+Polynomial.X*Polynomial.C s) (Polynomial.C b+Polynomial.X*Polynomial.C t) =
    lineSection (o+a • u+b • v) (s • u+t • v) := by
  simp [val₂,sectionPoly,coord,surface,lineSection,Polynomial.algebraMap_eq]; ring

private theorem chart_deg (o u v : P3 K) (i : Fin 3) : (coord o u v i).totalDegree ≤ 1 := by
  dsimp [coord]; apply (totalDegree_add ..).trans; apply max_le
  · apply (totalDegree_add ..).trans; apply max_le (by simp); exact (totalDegree_mul ..).trans (by simp)
  · exact (totalDegree_mul ..).trans (by simp)

theorem section_degree_le (o u v : P3 K) : (sectionPoly o u v).totalDegree ≤ 4 := by
  let d := coord o u v
  have h : (d 0^2+d 1^2).totalDegree ≤ 2 := (totalDegree_add ..).trans (max_le
    ((totalDegree_pow ..).trans (by have := chart_deg o u v 0; dsimp [d]; omega))
    ((totalDegree_pow ..).trans (by have := chart_deg o u v 1; dsimp [d]; omega)))
  change ((d 0^2+d 1^2-d 2)^2-4*(d 0^2+d 1^2)).totalDegree ≤ 4
  apply (totalDegree_sub ..).trans; apply max_le
  · apply (totalDegree_pow ..).trans; have H : (d 0^2+d 1^2-d 2).totalDegree ≤ 2 := (totalDegree_sub ..).trans (max_le h (le_trans (chart_deg o u v 2) (by decide : 1 ≤ 2))); omega
  · apply (totalDegree_mul ..).trans; have eq : (4:Bivar K) = C 4 := (map_ofNat C 4).symm
    rw [eq,totalDegree_C]; omega

/-- This uses total degree, not the sum of the two individual degrees. -/
theorem affine_read_degree {R : Type*} [CommRing R] [IsDomain R] [Algebra K R] (F : Bivar K) (p q : Polynomial R) (hp : p.natDegree ≤ 1) (hq : q.natDegree ≤ 1) :
    (val₂ F p q).natDegree ≤ F.totalDegree := by
  classical
  conv_lhs => rw [F.as_sum]
  simp only [val₂,map_sum]; apply Polynomial.natDegree_sum_le_of_forall_le
  intro m hm; rw [aeval_monomial]; rw [Finsupp.prod_fintype]; swap; intro i; simp
  rw [Fin.prod_univ_two]
  have H := le_totalDegree hm; rw [Finsupp.sum_fintype _ _ (by simp),Fin.sum_univ_two] at H
  change (Polynomial.C _ * (p ^ m 0 * q ^ m 1)).natDegree ≤ _
  apply Polynomial.natDegree_mul_le.trans; rw [Polynomial.natDegree_C,zero_add]
  apply Polynomial.natDegree_mul_le.trans
  exact le_trans (add_le_add (Polynomial.natDegree_pow_le_of_le _ hp) (Polynomial.natDegree_pow_le_of_le _ hq)) (by simpa using H)

private theorem four_le [LinearOrder K] [IsStrictOrderedRing K] (o u v : P3 K) {s t : K}
    (hn : (s • u+t • v) 0 ≠ 0 ∨ (s • u+t • v) 1 ≠ 0) : 4 ≤ (sectionPoly o u v).totalDegree := by
  let w := s • u+t • v
  have hw : w 0^2+w 1^2 ≠ 0 := by intro e; rcases hn with h|h <;> apply h <;> change w _ = 0 <;> nlinarith [sq_nonneg (w 0),sq_nonneg (w 1)]
  have he := section_line o u v 0 0 s t
  have hc := lineSection_coeff_four (o+(0:K) • u+(0:K) • v) w
  have b (c : K) : (Polynomial.C 0+Polynomial.X*Polynomial.C c).natDegree ≤ 1 := by
    simp only [map_zero,zero_add]; exact Polynomial.natDegree_mul_le.trans (by simp)
  apply le_trans _ (affine_read_degree (sectionPoly o u v) _ _ (b s) (b t)); apply Polynomial.le_natDegree_of_ne_zero
  rw [he]; exact hc.trans_ne (pow_ne_zero 2 hw)

variable [LinearOrder K] [IsStrictOrderedRing K]
theorem section_degree (o : P3 K) {u v : P3 K} (ind : LinearIndependent K ![u,v]) :
    (sectionPoly o u v).totalDegree = 4 := by
  apply (section_degree_le ..).antisymm
  by_cases h : u 0 ≠ 0 ∨ u 1 ≠ 0
  · exact four_le o u v (s := 1) (t := 0) (by simpa using h)
  by_cases g : v 0 ≠ 0 ∨ v 1 ≠ 0
  · exact four_le o u v (s := 0) (t := 1) (by simpa using g)
  push Not at h g
  have eq : v 2 • u + (-u 2) • v = 0 := by funext i; fin_cases i <;> simp [h,g,Pi.smul_apply,smul_eq_mul]; ring
  obtain ⟨_,hn⟩ := LinearIndependent.pair_iff.mp ind _ _ eq
  have hh : u = 0 := funext fun i ↦ by fin_cases i <;> simp_all
  exact (ind.ne_zero 0 hh).elim

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem linear_form {p : Bivar K} (h : p.totalDegree ≤ 1) :
    ∃ a b c : K, p = C a+C b*X 0+C c*X 1 := by
  classical
  refine ⟨p.coeff 0,p.coeff (Finsupp.single 0 1),p.coeff (Finsupp.single 1 1),?_⟩
  ext m
  by_cases h₀ : m = 0
  · subst m; simp
  by_cases hx : m = Finsupp.single 0 1
  · subst m; simp [coeff_X,coeff_C_mul,Finsupp.single_eq_single_iff,Ne.symm h₀]
  by_cases hy : m = Finsupp.single 1 1
  · subst m; simp [coeff_X,coeff_C_mul,Finsupp.single_eq_single_iff,Ne.symm h₀]
  have e : p.coeff m = 0 := by
    by_contra he
    have b := (le_totalDegree (mem_support_iff.mpr he)).trans h
    rw [Finsupp.sum_fintype _ _ (by simp),Fin.sum_univ_two] at b
    by_cases e₀ : m 0 = 0
    · by_cases e₁ : m 1 = 0
      · apply h₀; ext i; fin_cases i <;> assumption
      · apply hy; ext i; fin_cases i <;> simp_all ; omega
    · apply hx; ext i; fin_cases i <;> simp_all <;> omega
  simp [coeff_X,coeff_C_mul,coeff_C,Ne.symm h₀,Ne.symm hx,Ne.symm hy,e]

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem no_linear_of_lines (o u v : P3 K) (lines : ∀ a b s t : K, s ≠ 0 ∨ t ≠ 0 →
    lineSection (o+a • u+b • v) (s • u+t • v) ≠ 0) {F : Bivar K}
    (hd : F.totalDegree = 1) : ¬ F ∣ sectionPoly o u v := by
  obtain ⟨a,b,c,e⟩ := linear_form hd.le
  have nz : b ≠ 0 ∨ c ≠ 0 := by by_contra! hn; simp [e,hn.1,hn.2] at hd
  obtain ⟨x,y,eq⟩ : ∃ x y : K, a+b*x+c*y = 0 := by
    rcases nz with hb|hc
    · exact ⟨-a/b,0,by field_simp; ring⟩
    · exact ⟨0,-a/c,by field_simp; ring⟩
  rintro ⟨G,hG⟩; apply lines x y c (-b) (by simpa [or_comm] using nz)
  rw [← section_line (a := x) (b := y)]
  rw [hG,val₂,map_mul,e]; suffices val₂ (C a+C b*X 0+C c*X 1) (Polynomial.C x+Polynomial.X*Polynomial.C c) (Polynomial.C y+Polynomial.X*Polynomial.C (-b)) = 0 by change val₂ _ _ _ * _ = 0; rw [this,zero_mul]
  simp only [val₂,map_add,map_mul,aeval_C,aeval_X,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one,Polynomial.algebraMap_eq,map_neg]
  have h := congrArg Polynomial.C eq
  simp only [map_add,map_mul,map_zero] at h; linear_combination h

/-- Test a putative linear factor on its own real line, not on the lift arc. -/
theorem no_linear_factor (o : P3 K) {u v : P3 K} (ind : LinearIndependent K ![u,v]) {F : Bivar K}
    (hd : F.totalDegree = 1) : ¬ F ∣ sectionPoly o u v :=
  no_linear_of_lines o u v (fun _ _ _ _ nz ↦ lineSection_ne_zero _ (fun h ↦ by
    obtain ⟨a,b⟩ := LinearIndependent.pair_iff.mp ind _ _ h; simp_all)) hd

theorem no_cubic_factor (o : P3 K) {u v : P3 K} (ind : LinearIndependent K ![u,v]) {F : Bivar K}
    (hd : F.totalDegree = 3) : ¬ F ∣ sectionPoly o u v := by
  rintro ⟨G,e⟩; have h := section_degree o ind
  have g : G ≠ 0 := fun eq ↦ by simp [e,eq] at h
  rw [e,totalDegree_mul_of_isDomain (fun eq ↦ by simp [eq] at hd) g,hd] at h
  exact no_linear_factor o ind (show G.totalDegree = 1 by omega) ⟨F,e.trans (mul_comm ..)⟩
end
end Audit104.CarrierLift
