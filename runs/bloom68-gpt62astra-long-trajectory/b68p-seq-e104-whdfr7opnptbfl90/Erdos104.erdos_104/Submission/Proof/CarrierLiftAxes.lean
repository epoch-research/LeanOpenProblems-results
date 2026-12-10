import Submission.Proof.CarrierLiftCases

/-! # Coordinate charts, including vertical sections

The only possible lines on the complexified surface are horizontal isotropic
lines at height zero. Thus for a real constant plane other than `Z=0` we
exclude even *complex* linear factors. -/
namespace Audit104.CarrierLift
noncomputable section
open Matrix IntermediateField RectangleIncidence Polynomial
variable {k L : Type*} [Field k] [Field L] [Algebra k L]

/-- Both parts of this guard persist under base change to the closed constants. -/
def PlaneGuard (n : P3 k) (t : k) : Prop := n 0^2+n 1^2 ≠ 0 ∨ (n 0=0 ∧ n 1=0 ∧ t≠0)

/-- A chart in which the ordinate direction has full quartic degree. -/
structure Axes (n : P3 k) (t : k) where
  o : P3 k
  u : P3 k
  v : P3 k
  i : Fin 3
  j : Fin 3
  ind : LinearIndependent k ![u,v]
  perpU : u ⬝ᵥ n = 0
  perpV : v ⬝ᵥ n = 0
  origin : o ⬝ᵥ n = t
  noniso : v 0^2+v 1^2 ≠ 0
  coord : ∀ {E : Type*} [Field E] [Algebra k E] (p : P3 E), p ⬝ᵥ (algebraMap k E ∘ n) = algebraMap k E t →
    ∀ q, p q = algebraMap k E (o q) + p i * algebraMap k E (u q) + p j * algebraMap k E (v q)

private theorem lin_of_coords {u v : P3 k} {i j : Fin 3} (u1 : u i=1) (u0 : u j=0) (v0 : v i=0) (v1 : v j=1) : LinearIndependent k ![u,v] := by
  apply LinearIndependent.pair_iff.mpr; intro a b e
  exact ⟨by simpa [Pi.smul_apply,smul_eq_mul,u1,v0] using congrFun e i,by simpa [Pi.smul_apply,smul_eq_mul,u0,v1] using congrFun e j⟩

/-- No generic-coordinate oracle. Three pivot choices suffice. -/
theorem exists_axes (n : P3 k) (t : k) (nz : n ≠ 0) (guard : PlaneGuard n t) : Nonempty (Axes n t) := by
  by_cases z : n 2 = 0
  · by_cases a : n 0 = 0
    · have b : n 1 ≠ 0 := fun b ↦ nz (funext fun i ↦ by fin_cases i <;> assumption)
      refine ⟨⟨![0,t/n 1,0],![0,0,1],![1,0,0],2,0,lin_of_coords (i := 2) (j := 0) rfl rfl rfl rfl,?_,?_,?_,by simp,?_⟩⟩
      · simp [dotProduct,Fin.sum_univ_three,z]
      · simp [dotProduct,Fin.sum_univ_three,a]
      · simp [dotProduct,Fin.sum_univ_three,b]
      · intro E _ _ p eq q
        simp [dotProduct,Fin.sum_univ_three,a,z] at eq
        fin_cases q <;> simp; exact (eq_div_iff ((map_ne_zero (algebraMap k E)).mpr b)).mpr eq
    · have iso : n 0^2+n 1^2 ≠ 0 := guard.resolve_right (fun h ↦ a h.1)
      refine ⟨⟨![t/n 0,0,0],![0,0,1],![-(n 1/n 0),1,0],2,1,lin_of_coords (i := 2) (j := 1) rfl rfl rfl rfl,?_,?_,?_,?_,?_⟩⟩
      · simp [dotProduct,Fin.sum_univ_three,z]
      · simp [dotProduct,Fin.sum_univ_three,a]
      · simp [dotProduct,Fin.sum_univ_three,a]
      · simp only [cons_val_zero,cons_val_one,even_two.neg_pow,one_pow]; intro e; apply iso; field_simp at e; linear_combination e
      · intro E _ _ p eq q
        simp [dotProduct,Fin.sum_univ_three,z] at eq
        fin_cases q <;> simp; field_simp [(map_ne_zero (algebraMap k E)).mpr a]; linear_combination eq
  · refine ⟨⟨![0,0,t/n 2],![1,0,-(n 0/n 2)],![0,1,-(n 1/n 2)],0,1,lin_of_coords (i := 0) (j := 1) rfl rfl rfl rfl,?_,?_,?_,by simp,?_⟩⟩
    · simp [dotProduct,Fin.sum_univ_three,z]
    · simp [dotProduct,Fin.sum_univ_three,z]
    · simp [dotProduct,Fin.sum_univ_three,z]
    · intro E _ _ p eq q
      simp [dotProduct,Fin.sum_univ_three] at eq
      fin_cases q <;> simp; field_simp [(map_ne_zero (algebraMap k E)).mpr z]; linear_combination eq

theorem Axes.no_line [CharZero k] {n : P3 k} {t : k} (A : Axes n t) (gd : PlaneGuard n t) (F : Bivar k)
    (hf : F.totalDegree=1) : ¬ F ∣ sectionPoly A.o A.u A.v := by
  apply no_linear_of_lines _ _ _ _ hf
  intro a b s l nz eq
  let p := A.o+a • A.u+b • A.v; let v := s • A.u+l • A.v
  have ne : v ≠ 0 := fun e ↦ by obtain ⟨e₁,e₂⟩ := LinearIndependent.pair_iff.mp A.ind _ _ e; simp_all
  obtain ⟨iso,h0,p0⟩ := complex_line_zero p ne eq
  have vn : v ⬝ᵥ n = 0 := by simp [v,add_dotProduct,smul_dotProduct,A.perpU,A.perpV]
  have pn : p ⬝ᵥ n = t := by simp [p,add_dotProduct,smul_dotProduct,A.perpU,A.perpV,A.origin]
  simp only [dotProduct,Fin.sum_univ_three,h0,p0,zero_mul,add_zero] at vn pn
  rcases gd with g|⟨a,b,t₀⟩
  · have e : ∀ i, v i=0 := by
      have h : (v 0)^2*(n 0^2+n 1^2)=0 := by linear_combination (v 0*n 0-v 1*n 1)*vn+(n 1)^2*iso
      have v0 := pow_eq_zero_iff (n := 2) (by decide) |>.mp ((mul_eq_zero.mp h).resolve_right g)
      have v1 : v 1=0 := by simpa [v0] using iso
      intro i; fin_cases i <;> assumption
    exact ne (funext e)
  · exact t₀ (by simpa [a,b] using pn.symm)

abbrev Axes.poly {n : P3 k} {t : k} (A : Axes n t) := sectionPoly A.o A.u A.v

/-- Every vertical fiber is nonzero, including algebraic abscissae. -/
theorem Axes.vertical_nonzero {n : P3 k} {t : k} (A : Axes n t) (x : L) : vertical A.poly x ≠ 0 := by
  let f := algebraMap k L
  let p q := f (A.o q)+x*f (A.u q)
  let v := f ∘ A.v
  have eq : vertical A.poly x = lineSection p v := by
    simp [Axes.poly,vertical,val₂,sectionPoly,CarrierLift.coord,lineSection,surface,p,v,f,Polynomial.algebraMap_eq,IsScalarTower.algebraMap_apply k L L[X]]; ring
  have c := lineSection_coeff_four p v
  rw [← eq] at c; intro e; rw [e,coeff_zero] at c
  apply A.noniso; apply f.injective
  simpa [f,v] using (show v 0^2+v 1^2=0 by simpa using c.symm)

/-- Full total and vertical degree from the same coefficient. -/
theorem Axes.full {n : P3 k} {t : k} (A : Axes n t) : A.poly.totalDegree=4 ∧ (vertical A.poly (X : k[X])).natDegree=4 := by
  have eq : vertical A.poly (0:k) = lineSection A.o A.v := by
    simpa [vertical] using section_line A.o A.u A.v 0 0 0 1
  have h := lineSection_coeff_four A.o A.v
  have b : 4 ≤ (vertical A.poly (0:k)).natDegree := le_natDegree_of_ne_zero (eq ▸ h.trans_ne (pow_ne_zero 2 A.noniso))
  let j := (aeval (0:k) : k[X] →ₐ[k] k)
  have ev := vertical_map j A.poly X
  rw [show j X=0 from aeval_X _] at ev
  have d := natDegree_map_le (p := vertical A.poly (X : k[X])) (f := j.toRingHom)
  rw [ev] at d
  have lo : (vertical A.poly (X : k[X])).natDegree ≤ A.poly.totalDegree := affine_read_degree A.poly _ _ (by simp) (by simp)
  have hi := section_degree_le A.o A.u A.v
  change A.poly.totalDegree ≤ 4 at hi; omega
end
end Audit104.CarrierLift
