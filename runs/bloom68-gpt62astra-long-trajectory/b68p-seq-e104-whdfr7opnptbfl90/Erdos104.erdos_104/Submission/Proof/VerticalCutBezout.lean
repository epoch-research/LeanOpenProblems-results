import Submission.Proof.PacketBlockDiagonal

/-! Finite plane Bézout by interpolation and the bidegree Hilbert function.
No algebraic closure, smoothness or generic projection needed. -/
namespace Research104.VerticalCut.Bezout
noncomputable section
open MvPolynomial Finset Submodule
open scoped Classical
abbrev P := MvPolynomial (Fin 2) ℝ
abbrev Pt := Fin 2 → ℝ
private def exps (a b : ℕ) : Set (Fin 2 →₀ ℕ) := {e | e 0 < a ∧ e 1 < b}
private abbrev rect (a b : ℕ) := restrictSupport ℝ (exps a b)
private def enum (a b : ℕ) : exps a b ≃ Fin a × Fin b where
  toFun x := (⟨x.val 0,x.property.1⟩,⟨x.val 1,x.property.2⟩)
  invFun x := ⟨Finsupp.equivFunOnFinite.symm ![x.1.val,x.2.val],x.1.isLt,x.2.isLt⟩
  left_inv x := by apply Subtype.ext; ext i; fin_cases i <;> rfl
  right_inv x := rfl
private noncomputable instance (a b : ℕ) : Fintype (exps a b) := Fintype.ofEquiv _ (enum a b).symm
private noncomputable instance (a b : ℕ) : FiniteDimensional ℝ (rect a b) := Module.Finite.of_basis (basisRestrictSupport ℝ (exps a b))
private theorem dim (a b : ℕ) : Module.finrank ℝ (rect a b) = a*b := by
  rw [Module.finrank_eq_card_basis (basisRestrictSupport ℝ (exps a b)),Fintype.card_congr (enum ..)]; simp
private theorem inRect {a b : ℕ} (ha : 0<a) (hb : 0<b) (p : P) : p ∈ rect a b ↔ p.degreeOf 0 < a ∧ p.degreeOf 1 < b := by
  simp only [rect,mem_restrictSupport_iff,degreeOf_eq_sup,Finset.sup_lt_iff ha,Finset.sup_lt_iff hb,exps,Set.subset_def,Set.mem_ofPred_eq,Finset.mem_coe,forall_and]

private def times (p : P) {a b : ℕ} (ha : p.degreeOf 0<a) (hb : p.degreeOf 1<b) :
    rect (a-p.degreeOf 0) (b-p.degreeOf 1) →ₗ[ℝ] rect a b :=
  (((LinearMap.mulLeft ℝ p).comp (rect _ _).subtype).codRestrict _ fun u ↦ by
    by_cases z : p=0 ∨ u.val=0
    · rcases z with z|z <;> simp [z]
    · push Not at z; apply (inRect (by omega) (by omega) _).mpr
      have ⟨h,k⟩ := (inRect (Nat.sub_pos_of_lt ha) (Nat.sub_pos_of_lt hb) _).mp u.property
      change (p*u.val).degreeOf 0 < a ∧ (p*u.val).degreeOf 1 < b
      rw [degreeOf_mul_eq z.1 z.2,degreeOf_mul_eq z.1 z.2]; omega)

private theorem times_dim {p : P} (nz : p≠0) {a b : ℕ} (h : p.degreeOf 0<a) (k : p.degreeOf 1<b) :
    Module.finrank ℝ (times p h k).range=(a-p.degreeOf 0)*(b-p.degreeOf 1) := by
  rw [LinearMap.finrank_range_of_inj,dim]; intro u v e; apply Subtype.ext
  exact mul_left_cancel₀ nz (congrArg Subtype.val e : p*u.val=p*v.val)

private theorem times_mem {p : P} (nz : p≠0) {a b : ℕ} (h : p.degreeOf 0<a) (k : p.degreeOf 1<b) (v : rect a b) :
    v ∈ (times p h k).range ↔ p ∣ v.val := by
  constructor
  · rintro ⟨w,rfl⟩; exact dvd_mul_right ..
  · rintro ⟨w,e⟩; have hi := (inRect (by omega) (by omega) _).mp v.property
    refine ⟨⟨w,?_⟩,Subtype.ext e.symm⟩; by_cases wz : w=0
    · simp [wz]
    apply (inRect (Nat.sub_pos_of_lt h) (Nat.sub_pos_of_lt k) _).mpr
    rw [e,degreeOf_mul_eq nz wz,degreeOf_mul_eq nz wz] at hi; omega

/-- In fact the finite witness bound is the mixed rectangle area. It
applies to real irreducibles, including ones that split over the complex. -/
theorem plane {I : Type*} [Fintype I] {q f : P} (ir : Irreducible q) (non : ¬ q ∣ f)
    (x : I → Pt) (inj : Function.Injective x) (zero : ∀ i, eval (x i) q=0 ∧ eval (x i) f=0) :
    Fintype.card I ≤ q.degreeOf 0*f.degreeOf 1 + q.degreeOf 1*f.degreeOf 0 := by
  have fnz : f≠0 := fun h ↦ non (h ▸ dvd_zero _)
  choose delta de using PacketBlock.delta_poly x inj
  let B := univ.sup (fun i ↦ (delta i).totalDegree)
  let a := B+q.degreeOf 0+f.degreeOf 0+1; let b := B+q.degreeOf 1+f.degreeOf 1+1
  have pro (j : Fin 2) : (q*f).degreeOf j = q.degreeOf j + f.degreeOf j := degreeOf_mul_eq ir.ne_zero fnz
  have a₁ : q.degreeOf 0<a := by dsimp only [a]; omega
  have a₂ : f.degreeOf 0<a := by dsimp only [a]; omega
  have a₃ : (q*f).degreeOf 0<a := by rw [pro]; dsimp only [a]; omega
  have b₁ : q.degreeOf 1<b := by dsimp only [b]; omega
  have b₂ : f.degreeOf 1<b := by dsimp only [b]; omega
  have b₃ : (q*f).degreeOf 1<b := by rw [pro]; dsimp only [b]; omega
  let ev : rect a b →ₗ[ℝ] (I → ℝ) := (LinearMap.pi (fun i ↦ (aeval (x i)).toLinearMap)).comp (rect a b).subtype
  have sur : ev.range=⊤ := by
    apply top_unique; rw [←(Pi.basisFun ℝ I).span_eq]; apply span_le.mpr; rintro _ ⟨i,rfl⟩
    have le : (delta i).totalDegree ≤ B := le_sup (f := fun j ↦ (delta j).totalDegree) (mem_univ i)
    have H := degreeOf_le_totalDegree (delta i) 0; have G := degreeOf_le_totalDegree (delta i) 1
    refine ⟨⟨delta i,(inRect (by omega) (by omega) _).mpr (by dsimp [a,b]; omega)⟩,?_⟩
    funext j; change eval (x j) (delta i) = _; rw [de]; by_cases e : i=j <;> simp [Pi.basisFun_apply,e,eq_comm]
  let Q := (times q a₁ b₁).range; let F := (times f a₂ b₂).range
  have inter : Q⊓F ≤ (times (q*f) a₃ b₃).range := by
    intro v hv; apply (times_mem (mul_ne_zero ir.ne_zero fnz) ..).mpr
    have hq := (times_mem ir.ne_zero a₁ b₁ v).mp hv.1
    obtain ⟨k,eq⟩ := (times_mem fnz a₂ b₂ v).mp hv.2
    obtain ⟨l,hl⟩ := (ir.prime.dvd_mul.mp (eq ▸ hq)).resolve_left non
    exact ⟨l,by rw [eq,hl]; ring⟩
  have kill {p : P} {h k} (hz : ∀ i, eval (x i) p=0) : (times p (a := a) (b := b) h k).range ≤ ev.ker := by
    rintro _ ⟨v,rfl⟩; ext i; change eval (x i) (p*v.val)=0; rw [map_mul,hz,zero_mul]
  have kern := Submodule.finrank_mono (sup_le (kill fun i ↦ (zero i).1) (kill fun i ↦ (zero i).2) : Q⊔F ≤ ev.ker)
  have s := Q.finrank_sup_add_finrank_inf_eq F
  have h := Submodule.finrank_mono inter
  rw [times_dim ir.ne_zero a₁ b₁,times_dim fnz a₂ b₂] at s
  rw [times_dim (mul_ne_zero ir.ne_zero fnz),pro,pro] at h
  have r := ev.finrank_range_add_finrank_ker; rw [sur,finrank_top,Module.finrank_pi,dim] at r
  have eq : a*b + (a-(q.degreeOf 0+f.degreeOf 0))*(b-(q.degreeOf 1+f.degreeOf 1)) + 0 =
      (a-q.degreeOf 0)*(b-q.degreeOf 1)+(a-f.degreeOf 0)*(b-f.degreeOf 1)+q.degreeOf 0*f.degreeOf 1+q.degreeOf 1*f.degreeOf 0 := by
    dsimp only [a,b]; simp only [show ∀ x y z : ℕ, x+y+z+1-y=x+z+1 by omega,show ∀ x y z : ℕ, x+y+z+1-z=x+y+1 by omega,
      show ∀ x y z : ℕ, x+y+z+1-(y+z)=x+1 by omega]; ring
  omega

theorem degree {I : Type*} [Fintype I] {q f : P} (ir : Irreducible q) (non : ¬ q ∣ f)
    (x : I → Pt) (inj : Function.Injective x) (zero : ∀ i, eval (x i) q=0 ∧ eval (x i) f=0) :
    Fintype.card I ≤ 2*q.totalDegree*f.totalDegree := by
  apply (plane ir non x inj zero).trans
  calc _ ≤ q.totalDegree*f.totalDegree+q.totalDegree*f.totalDegree := Nat.add_le_add
            (Nat.mul_le_mul (degreeOf_le_totalDegree ..) (degreeOf_le_totalDegree ..))
            (Nat.mul_le_mul (degreeOf_le_totalDegree ..) (degreeOf_le_totalDegree ..))
       _ = _ := by ring

end
end Research104.VerticalCut.Bezout
