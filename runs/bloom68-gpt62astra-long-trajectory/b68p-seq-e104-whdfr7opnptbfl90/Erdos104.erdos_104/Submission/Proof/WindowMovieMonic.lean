import Submission.Proof.WindowMovieSplit

/-! Only the base coordinates are changed. In particular the original compact
windows need not be monotone in the first of the new coordinates. -/
namespace Research104.WindowMovie
noncomputable section
open Finset MvPolynomial VerticalCut FiberSweep
open scoped Classical
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 800000

private abbrev wt {n : ℕ} (e : Fin n →₀ ℕ) := ∑ j, e j
private abbrev line {n : ℕ} (a : Fin n → ℝ) := eval₂Hom Polynomial.C (fun i ↦ Polynomial.C (a i)*Polynomial.X)
private theorem line_mon {n : ℕ} (a : Fin n → ℝ) (e : Fin n →₀ ℕ) (c : ℝ) :
    (line a (monomial e c)) = Polynomial.monomial (wt e) (c*∏ j,a j^e j) := by
  rw [eval₂Hom_monomial,Finsupp.prod_fintype _ _ (fun j ↦ by simp)]
  rw [←Polynomial.C_mul_X_pow_eq_monomial]; simp only [mul_pow,prod_mul_distrib,←Polynomial.C_pow,←map_prod,Finset.prod_pow_eq_pow_sum,wt,map_mul,mul_assoc]
private theorem line_coeff {n : ℕ} (a : Fin n → ℝ) (p : HamPartition.Poly n) (d : ℕ) :
    ((line a) p).coeff d = eval a (homogeneousComponent d p) := by
  conv_lhs => rw [p.as_sum,map_sum,Polynomial.finsetSum_coeff]
  rw [homogeneousComponent_apply,map_sum,sum_filter]; apply sum_congr rfl; intro e he
  rw [line_mon,Polynomial.coeff_monomial,eval_monomial,Finsupp.prod_fintype _ _ (fun j ↦ by simp)]
  simp [wt,Finsupp.degree_eq_sum]

private theorem pure_coeff (p : Polar.P4) (d : ℕ) : ((line (Pi.single 1 1)) p).coeff d = coeff (Finsupp.single 1 d) p := by
  conv_lhs => rw [p.as_sum,map_sum,Polynomial.finsetSum_coeff]
  conv_rhs => rw [p.as_sum,coeff_sum]
  apply sum_congr rfl; intro e he; rw [line_mon,Polynomial.coeff_monomial,coeff_monomial]
  simp only [wt,Fin.prod_univ_four,Fin.sum_univ_four]
  by_cases eq : e=Finsupp.single 1 d
  · subst e; simp [Finsupp.single_apply,Pi.single_apply]
  · by_cases zero : e 0=0 ∧ e 2=0 ∧ e 3=0
    · have h : e 1≠d := fun E ↦ eq (by ext j; fin_cases j <;> simp [Finsupp.single_apply,zero.1,zero.2.1,zero.2.2,E]); simp [eq,zero.1,zero.2.1,zero.2.2,h]
    · push Not at zero; by_cases a : e 0=0 <;> by_cases b : e 2=0 <;> simp [eq,Pi.single_apply,a,b] <;> simp [zero a b]

/-- Inverse linear substitution from the monic chart to actual Cartesian coordinates. -/
def changeBase (a : Fin 2 → ℝ) : Fin 2 → Polar.P4 :=
  ![C (-(a 1))*X 0+C (a 0)*X 1,C (a 0)*X 0+C (a 1)*X 1]

def baseFrame (a : Fin 2 → ℝ) (z : ℂ) : ℝ×ℝ :=
  ((-(a 1)*z.re+a 0*z.im)/((a 0)^2+(a 1)^2),(a 0*z.re+a 1*z.im)/((a 0)^2+(a 1)^2))

private theorem lowChange (a : Fin 2 → ℝ) (j) : (changeBase a j).totalDegree≤1 := by
  fin_cases j <;> apply (totalDegree_add ..).trans <;> apply max_le <;> apply (totalDegree_mul ..).trans <;> simp

theorem base_read {a : Fin 2 → ℝ} (nz : (a 0)^2+(a 1)^2 ≠ 0) (z : ℂ) (u v : ℝ) (j : Fin 2) :
    eval (Polar.frame (baseFrame a z) u v) (changeBase a j)=xy z j := by
  fin_cases j <;> simp [changeBase,Polar.frame,baseFrame,xy,MesoPack.coord] <;> field_simp <;> ring

theorem monic_chart (q : PP) (hd : 0<q.totalDegree) : ∃ a : Fin 2 → ℝ, (a 0)^2+(a 1)^2 ≠ 0 ∧
    coeff (Finsupp.single 1 q.totalDegree) (aeval (changeBase a) q) ≠ 0 := by
  have nz : q≠0 := by rintro rfl; simp at hd
  obtain ⟨e,he,eq⟩ := q.support.exists_mem_eq_sup (support_nonempty.mpr nz) (fun e ↦ e.sum (fun _ k ↦ k))
  have ne : homogeneousComponent q.totalDegree q ≠ 0 := by
    intro E; have h := congrArg (coeff e) E; rw [coeff_homogeneousComponent,if_pos (show e.degree=q.totalDegree from eq.symm),coeff_zero] at h; exact mem_support_iff.mp he h
  obtain ⟨a,ha⟩ : ∃ a, eval a (homogeneousComponent q.totalDegree q)≠0 := by by_contra! h; exact ne (MvPolynomial.funext fun x ↦ by simp [h x])
  have restrict_line (p : PP) : line (Pi.single 1 1) (aeval (changeBase a) p) = line a p := by
    induction p using MvPolynomial.induction_on with
    | C c => simp [line,algebraMap_eq]
    | add p r hp hr => simp only [map_add,hp,hr]
    | mul_X p i hp => rw [map_mul,map_mul,map_mul,hp,aeval_X]; congr 1; fin_cases i <;> simp [changeBase,line,Pi.single_apply]
  refine ⟨a,?_,?_⟩
  · intro E; have a0 : a 0=0 := by nlinarith [sq_nonneg (a 0),sq_nonneg (a 1),sq_nonneg (a 0-1)]
    have a1 : a 1=0 := by rw [a0] at E; simpa using E
    have az : a=0 := by funext i; fin_cases i <;> assumption
    have ln : ∀ p : PP, line a p=Polynomial.C (eval (0:Fin 2 → ℝ) p) := by
      intro p; induction p using MvPolynomial.induction_on with
      | C c => simp [line]
      | add p r hp hr => simp only [map_add,hp,hr]
      | mul_X p i hp => simp [line,az]
    rw [←line_coeff,ln,Polynomial.coeff_C,if_neg hd.ne'] at ha; exact ha rfl
  · rwa [←pure_coeff,restrict_line,line_coeff]

def fourChange (a : Fin 2 → ℝ) : Fin 4 → Polar.P4 := ![changeBase a 0,changeBase a 1,X 2,X 3]

theorem four_degree (a : Fin 2 → ℝ) (p : Polar.P4) : (aeval (fourChange a) p).totalDegree ≤ p.totalDegree := by
  apply linear_degree; intro i; fin_cases i
  · exact lowChange a 0
  · exact lowChange a 1
  · change (X (R := ℝ) (2:Fin 4)).totalDegree≤1; simp
  · change (X (R := ℝ) (3:Fin 4)).totalDegree≤1; simp

theorem profile_change {a : Fin 2 → ℝ} (nz : (a 0)^2+(a 1)^2 ≠ 0) (z : ℂ) (u v : ℝ) (p : Polar.P4) :
    Polar.profile (Polar.frame (baseFrame a z) u v) (aeval (fourChange a) p)=Polar.profile ![z.re,z.im,u,v] p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [Polar.profile,algebraMap_eq]
  | add p q hp hq => simp only [map_add,hp,hq]
  | mul_X p i hp =>
    rw [map_mul,map_mul,map_mul,hp,aeval_X]; congr 1
    fin_cases i <;> simp [fourChange,changeBase,Polar.profile,Polar.frame,baseFrame,Matrix.cons_val_three] <;> rw [←Polynomial.C_mul,←Polynomial.C_mul] <;> simp only [←map_neg,←map_add] <;> congr 1 <;> field_simp <;> ring
end
end Research104.WindowMovie
