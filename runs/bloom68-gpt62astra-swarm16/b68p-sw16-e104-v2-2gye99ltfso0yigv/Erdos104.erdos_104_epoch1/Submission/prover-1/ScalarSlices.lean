import Mathlib
noncomputable section
namespace Erdos104.ScalarSlices
open MvPolynomial Finset
attribute [local instance low] Classical.propDecidable
open scoped Polynomial
variable {σ τ : Type*}
def part (f : ℂ →+ ℝ) (p : MvPolynomial σ ℂ) : MvPolynomial σ ℝ := AddMonoidAlgebra.map f p
theorem part_degree (f : ℂ →+ ℝ) (p : MvPolynomial σ ℂ) : (part f p).totalDegree ≤ p.totalDegree := by
  apply Finset.sup_mono; intro m hm; apply mem_support_iff.mpr; intro h
  exact mem_support_iff.mp hm (by rw [part,coeff_addMonoidAlgebraMap,h,map_zero])
theorem exists_real_relation (p : MvPolynomial σ ℂ) (hp : p ≠ 0) : ∃ q : MvPolynomial σ ℝ,
    q ≠ 0 ∧ q.totalDegree ≤ p.totalDegree ∧ ∀ v : σ → ℝ, eval (Complex.ofReal ∘ v) p = 0 → eval v q = 0 := by
  let R := part Complex.reAddGroupHom p; let I := part Complex.imAddGroupHom p
  have dec : p = MvPolynomial.map Complex.ofRealHom R + C Complex.I * MvPolynomial.map Complex.ofRealHom I := by
    ext m; rw [coeff_add,coeff_C_mul,coeff_map,coeff_map]; dsimp only [R,I,part]
    rw [coeff_addMonoidAlgebraMap,coeff_addMonoidAlgebraMap,mul_comm]; exact (Complex.re_add_im _).symm
  have read (v : σ → ℝ) (q : MvPolynomial σ ℝ) :
      eval (Complex.ofReal ∘ v) (MvPolynomial.map Complex.ofRealHom q) = (eval v q : ℂ) :=
    (eval_map ..).trans (eval₂_comp Complex.ofRealHom v q).symm
  have hh (v : σ → ℝ) (hz : eval (Complex.ofReal ∘ v) p = 0) : eval v R = 0 ∧ eval v I = 0 := by
    have h := congrArg (eval (Complex.ofReal ∘ v)) dec
    rw [hz,map_add,map_mul,eval_C,read,read] at h
    exact ⟨by simpa using congrArg Complex.re h.symm,by simpa using congrArg Complex.im h.symm⟩
  by_cases hR : R = 0
  · refine ⟨I,?_,part_degree ..,fun v hv => (hh v hv).2⟩; intro hI; apply hp
    simpa only [hR,hI,map_zero,mul_zero,add_zero] using dec
  · exact ⟨R,hR,part_degree ..,fun v hv => (hh v hv).1⟩
theorem degree_linear (v : σ → MvPolynomial τ ℝ) (hv : ∀ i, (v i).totalDegree ≤ 1)
    (p : MvPolynomial σ ℝ) : (aeval v p).totalDegree ≤ p.totalDegree := by
  conv_lhs => rw [p.as_sum]
  rw [map_sum]; apply totalDegree_finsetSum_le; intro m hm
  rw [aeval_monomial]; change (C _ * _).totalDegree ≤ _
  refine (totalDegree_mul ..).trans ?_; rw [totalDegree_C,zero_add]
  refine (totalDegree_finsetProd ..).trans ((Finset.sum_le_sum ?_).trans (le_totalDegree hm))
  intro i _; exact (totalDegree_pow ..).trans ((Nat.mul_le_mul_left (m i) (hv i)).trans (Nat.mul_one _).le)
def forms (a : ℝ) : Fin 3 → MvPolynomial (Fin 2) ℝ := ![X 1, X 0, C a]
def slice (a : ℝ) (p : MvPolynomial (Fin 3) ℝ) : MvPolynomial (Fin 2) ℝ := aeval (forms a) p
theorem slice_degree (a : ℝ) (p : MvPolynomial (Fin 3) ℝ) : (slice a p).totalDegree ≤ p.totalDegree :=
  degree_linear _ (fun i => by fin_cases i <;> simp [forms]) p
theorem eval_slice (a b c : ℝ) (p : MvPolynomial (Fin 3) ℝ) : eval ![b,c] (slice a p) = eval ![c,b,a] p := by
  have e : (fun i => eval ![b,c] (forms a i)) = ![c,b,a] := by funext i; fin_cases i <;> simp [forms]
  calc
    _ = eval (fun i => eval ![b,c] (forms a i)) p := aeval_bind₁ ..
    _ = _ := by rw [e]
theorem except_anchors (p : MvPolynomial (Fin 3) ℝ) (hp : p ≠ 0) : ∃ T : Finset ℝ,
    T.card ≤ p.totalDegree ∧ ∀ a ∉ T, slice a p ≠ 0 := by
  have hex : ∃ f, eval f p ≠ 0 := by
    by_contra! hh; apply hp; apply MvPolynomial.funext; simpa only [map_zero] using hh
  obtain ⟨f,hf⟩ := hex
  let V : Fin 3 → ℝ[X] := ![Polynomial.C (f 0),Polynomial.C (f 1),Polynomial.X]
  let r := aeval V p
  have r_eval (a : ℝ) : r.eval a = eval ![f 0,f 1,a] p := by
    change (aeval V p).eval a = _
    clear r hp hf
    induction p using MvPolynomial.induction_on with
    | C s => simp
    | add p q hp hq => simp only [map_add,Polynomial.eval_add,hp,hq]
    | mul_X p i hp => simp only [map_mul, Polynomial.eval_mul, aeval_X,eval_X,hp]; congr 1; fin_cases i <;> simp [V]
  have nr : r ≠ 0 := by
    intro h; apply hf; have he : ![f 0,f 1,f 2] = f := by funext i; fin_cases i <;> rfl
    simpa only [h,Polynomial.eval_zero,he] using (r_eval (f 2)).symm
  refine ⟨r.roots.toFinset,(Multiset.toFinset_card_le r.roots).trans (r.card_roots'.trans ?_),?_⟩
  · change (aeval V p).natDegree ≤ p.totalDegree
    conv_lhs => rw [p.as_sum]
    rw [map_sum]; apply Polynomial.natDegree_sum_le_of_forall_le; intro m hm
    rw [aeval_monomial]; change (Polynomial.C _ * _).natDegree ≤ _
    refine (Polynomial.natDegree_C_mul_le ..).trans ((Polynomial.natDegree_prod_le ..).trans
      ((Finset.sum_le_sum ?_).trans (le_totalDegree hm)))
    intro i _; fin_cases i <;> simp [V]
  · intro a ha h0; apply ha; rw [Multiset.mem_toFinset,Polynomial.mem_roots nr]
    change r.eval a = _; rw [r_eval,← eval_slice,h0,map_zero]
end Erdos104.ScalarSlices
