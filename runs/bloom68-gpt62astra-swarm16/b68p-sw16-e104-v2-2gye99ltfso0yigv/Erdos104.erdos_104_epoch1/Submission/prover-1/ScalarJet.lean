import Mathlib
noncomputable section
namespace Erdos104.ScalarJet
open MvPolynomial Finset Function
attribute [local instance low] Classical.propDecidable
open scoped Polynomial
abbrev Axis := Fin 2
abbrev Poly := MvPolynomial Axis ℝ
abbrev Plane := Axis → ℝ
def lineVars (a : Plane) (i j : Axis) : ℝ[X] := if j = i then .X else Polynomial.C (a j)
def line (a : Plane) (i : Axis) : Poly →ₐ[ℝ] ℝ[X] := aeval (lineVars a i)
def jet (G : Poly) (i : Axis) (k : ℕ) : Poly := (pderiv i)^[k] G
@[simp] theorem line_C (a i) (r : ℝ) : line a i (.C r) = Polynomial.C r := aeval_C ..
@[simp] theorem line_X (a i j) : line a i (.X j) = lineVars a i j := aeval_X ..
@[simp] theorem jet_zero (G i) : jet G i 0 = G := rfl
@[simp] theorem jet_succ (G i k) : jet G i (k+1) = pderiv i (jet G i k) := Function.iterate_succ_apply' ..
theorem line_pderiv (a : Plane) (i : Axis) (G : Poly) :
    line a i (pderiv i G) = Polynomial.derivative (line a i G) := by
  induction G using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp only [map_add,hp,hq]
  | mul_X p j hp =>
    by_cases e : j = i
    · subst j; simp only [pderiv_mul, pderiv_X_self, mul_one, map_add, map_mul, line_X,
        lineVars, if_true, Polynomial.derivative_mul, Polynomial.derivative_X, hp]
    · simp only [pderiv_mul,pderiv_X_of_ne e,mul_zero,add_zero,map_mul,line_X,lineVars,e,if_false,
        Polynomial.derivative_mul,Polynomial.derivative_C,hp]
theorem line_jet (a : Plane) (i : Axis) (G : Poly) (k : ℕ) :
    line a i (jet G i k) = Polynomial.derivative^[k] (line a i G) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [jet_succ,line_pderiv,ih,Function.iterate_succ_apply']
theorem line_eval (a : Plane) (i : Axis) (G : Poly) (v : ℝ) :
    (line a i G).eval v = MvPolynomial.eval (Function.update a i v) G := by
  induction G using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp only [map_add,Polynomial.eval_add,hp,hq]
  | mul_X p j hp => by_cases h : j = i <;> simp [hp,lineVars,h]
theorem line_here (a i G) : (line a i G).eval (a i) = MvPolynomial.eval a G := by
  simp [line_eval]
theorem natDegree_line (a i G) : (line a i G).natDegree ≤ G.totalDegree := by
  conv_lhs => rw [G.as_sum]
  rw [map_sum]; apply Polynomial.natDegree_sum_le_of_forall_le
  intro m hm
  rw [line,aeval_monomial]; change (Polynomial.C _ * _).natDegree ≤ _
  apply (Polynomial.natDegree_C_mul_le ..).trans
  apply (Polynomial.natDegree_prod_le ..).trans
  refine (le_trans ?_ (le_totalDegree hm))
  apply Finset.sum_le_sum; intro j _
  by_cases e : j = i <;> simp [lineVars,e]
theorem totalDegree_pderiv (i : Axis) (G : Poly) : (pderiv i G).totalDegree ≤ G.totalDegree := by
  conv_lhs => rw [G.as_sum]
  rw [map_sum]; apply totalDegree_finsetSum_le; intro m hm
  rw [pderiv_monomial]
  refine (totalDegree_monomial_le ..).trans (le_trans ?_ (le_totalDegree hm))
  simp only [Function.id_def, Finsupp.sum_fintype _ (fun _ s => s) (fun _ => rfl), Finsupp.tsub_apply]
  exact Finset.sum_le_sum fun j _ => Nat.sub_le _ _
theorem totalDegree_jet (G i k) : (jet G i k).totalDegree ≤ G.totalDegree := by
  induction k with
  | zero => rfl
  | succ k ih => rw [jet_succ]; exact (totalDegree_pderiv i _).trans ih
private lemma exists_regular_derivative {p : ℝ[X]} {a : ℝ} (hp : p ≠ 0) (h : p.eval a = 0) :
    ∃ k < p.natDegree, (Polynomial.derivative^[k] p).eval a = 0 ∧
        (Polynomial.derivative^[k+1] p).eval a ≠ 0 := by
  induction n : p.natDegree using Nat.strong_induction_on generalizing p with | _ n ih =>
    have hd : p.natDegree ≠ 0 := by
      intro he; have hc := Polynomial.eq_C_of_natDegree_eq_zero he
      have h0 : p.coeff 0 = 0 := ((congrArg (Polynomial.eval a) hc).trans Polynomial.eval_C).symm.trans h
      exact hp (hc.trans (by rw [h0,Polynomial.C_0]))
    by_cases hh : p.derivative.eval a = 0
    · obtain ⟨k,hk,h₀,h₁⟩ := ih _ (n ▸ Polynomial.natDegree_derivative_lt hd)
        (Polynomial.derivative_ne_zero.mpr hd) hh rfl
      refine ⟨k+1,?_,h₀,h₁⟩; have := Polynomial.natDegree_derivative_lt hd; omega
    · exact ⟨0, by omega,h,hh⟩
theorem exists_regular_jet {G : Poly} {a : Plane} {i : Axis} (nontriv : line a i G ≠ 0)
    (hz : MvPolynomial.eval a G = 0) :
    ∃ k < G.totalDegree, MvPolynomial.eval a (jet G i k) = 0 ∧
      MvPolynomial.eval a (pderiv i (jet G i k)) ≠ 0 := by
  have h := exists_regular_derivative nontriv ((line_here a i G).trans hz)
  obtain ⟨k,hk,h₀,h₁⟩ := h
  refine ⟨k, hk.trans_le (natDegree_line ..), ?_, ?_⟩
  · rwa [← line_here a i, line_jet]
  · rwa [← jet_succ,←line_here a i,line_jet]
private lemma root_count (p : ℝ[X]) : p.roots.toFinset.card ≤ p.natDegree :=
  (Multiset.toFinset_card_le p.roots).trans p.card_roots'
theorem exceptional_axes (G : Poly) (h : G ≠ 0) : ∃ bad : Axis → Finset ℝ,
    (∀ i, (bad i).card ≤ G.totalDegree) ∧ ∀ (a : Plane) i j, i ≠ j → a i ∉ bad i → line a j G ≠ 0 := by
  have hex : ∃ b, eval b G ≠ 0 := by
    by_contra! hh; apply h; apply MvPolynomial.funext; simpa only [map_zero] using hh
  obtain ⟨b,hb⟩ := hex
  refine ⟨fun i => (line b i G).roots.toFinset,fun i => (root_count _).trans (natDegree_line ..),?_⟩
  intro a i j hne hmem hzero
  have hb0 : line b i G ≠ 0 := by
    intro he; apply hb; rw [← line_here b i,he,Polynomial.eval_zero]
  apply hmem; rw [Multiset.mem_toFinset,Polynomial.mem_roots hb0]
  change (line b i G).eval (a i) = 0
  have same : Function.update b i (a i) = Function.update a j (b j) := by
    funext k; fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all [Function.update]
  rw [line_eval,same,← line_eval,hzero,Polynomial.eval_zero]
end Erdos104.ScalarJet
