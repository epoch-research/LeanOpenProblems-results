import Submission.Proof.TQ17Equation

/-! .                                                      

                                                                             
                                                                           
                                                                            
                                                                          
-/
noncomputable section
namespace Erdos1083.TopQuad17
open Module MvPolynomial LinearMap QuadSec17
variable {K τ ι : Type*} [Field K] [Fintype ι] {m : ℕ}

/-- .                                                                           
                                                                                   -/
theorem TraceEquation.separating_site [Fintype τ] {q : MvPolynomial τ K} (hq : TraceEquation q)
    (c : MvPolynomial τ K) (hc : ¬q ∣ c) (l : ι → Dual K (τ → K)) (hinj : Function.Injective l) :
    ∃ x : τ → K, eval x q = 0 ∧ eval x c ≠ 0 ∧ Function.Injective (fun i ↦ l i x) := by
  classical
  let T := {a : ι × ι // a.1 ≠ a.2}
  let g (a : T) := linPoly (l a.val.1 - l a.val.2)
  have hg (a : T) : ¬q ∣ g a := by
    have hn : l a.val.1 - l a.val.2 ≠ 0 := sub_ne_zero.mpr (hinj.ne a.property)
    intro h
    have hd := totalDegree_le_of_dvd_of_isDomain h (linPoly_ne_zero hn)
    rw [hq.degree, (linPoly_homogeneous _).totalDegree (linPoly_ne_zero hn)] at hd
    contradiction
  have hnd := hq.prime.not_dvd_mul hc (hq.prime.not_dvd_finsetProd (S := Finset.univ) (fun a _ ↦ hg a))
  have he : ∃ x, eval x q = 0 ∧ eval x (c * ∏ a, g a) ≠ 0 := by
    by_contra! h
    exact hnd (hq.principal _ h)
  obtain ⟨x,hx,h⟩ := he
  rw [map_mul, map_prod] at h
  refine ⟨x,hx,left_ne_zero_of_mul h,fun {i j} hij ↦ ?_⟩
  by_contra hne
  have hn := Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul h) (⟨(i,j),hne⟩ : T) (Finset.mem_univ _)
  exact hn (by simp [g,hij])

/-- .                                                                      
                                                                           
                                                                              -/
theorem not_dvd_omit {q : MvPolynomial (Fin (m+1)) K} {u : Fin (m+1)} (hu : u ∈ q.vars)
    (c : MvPolynomial (Fin m) K) (hc : c ≠ 0) : ¬ q ∣ rename u.succAbove c := by
  classical
  let f := rename u.succAbove c
  have hnf : f ≠ 0 := fun he ↦ hc (rename_injective _ Fin.succAbove_right_injective (by simpa [f] using he))
  have huf : u ∉ f.vars := fun h ↦ by
    obtain ⟨i,_,hi⟩ := mem_vars_rename _ _ h
    exact u.succAbove_ne i hi
  have hd : f.degreeOf u = 0 := not_not.mp (fun hn ↦ huf (mem_vars_iff_degreeOf_ne_zero.mpr hn))
  rintro ⟨g,hg⟩
  have hn : g ≠ 0 := fun he ↦ hnf (by simp [f,hg,he])
  change f = q * g at hg
  rw [hg, degreeOf_mul_eq (ne_zero_of_degreeOf_ne_zero (mem_vars_iff_degreeOf_ne_zero.mp hu)) hn] at hd
  exact (mem_vars_iff_degreeOf_ne_zero.mp hu) (by omega)

/-- .                                                                       
                                                                       -/
theorem linear_graphs_le {q : MvPolynomial (Fin (m+1)) K} (hq : TraceEquation q)
    (u : Fin (m+1)) (hu : u ∈ q.vars) (l : ι → Dual K (Fin (m+1) → K)) (hinj : Function.Injective l)
    (p : MvPolynomial (Fin (m+1)) K) (hp : p ≠ 0)
    (hz : ∀ i x, eval x q = 0 → eval (Fin.cons (l i x) (x ∘ u.succAbove)) p = 0) :
    Fintype.card ι ≤ p.totalDegree := by
  classical
  let P := MvPolynomial.finSuccEquiv K m p
  have hP : P ≠ 0 := fun he ↦ hp ((MvPolynomial.finSuccEquiv K m).injective (by simpa [P] using he))
  obtain ⟨x,hx,hc,hdis⟩ := hq.separating_site _ (not_dvd_omit hu P.leadingCoeff (Polynomial.leadingCoeff_ne_zero.mpr hP)) l hinj
  rw [eval_rename] at hc
  let s := eval (x ∘ u.succAbove)
  have hne : P.map s ≠ 0 := by
    intro he
    apply hc
    simpa only [Polynomial.coeff_map, Polynomial.coeff_zero, Polynomial.coeff_natDegree, s] using congrArg (fun f : Polynomial K ↦ f.coeff P.natDegree) he
  have hd : (P.map s).natDegree ≤ p.totalDegree := Polynomial.natDegree_map_le.trans (by
    rw [MvPolynomial.natDegree_finSuccEquiv]; exact degreeOf_le_totalDegree ..)
  by_contra! h
  apply hne (Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hdis _ (hd.trans_lt h))
  intro i
  exact (eval_eq_eval_mv_eval' _ _ _).symm.trans (hz i x hx)

/-- .                                                                    
                                                                        -/
theorem quadratic_factors_le (q : ι → MvPolynomial τ K) (hq : ∀ i, TraceEquation (q i))
    (hdist : Function.Injective (fun i ↦ Associates.mk (q i)))
    (p : MvPolynomial τ K) (hp : p ≠ 0) (hdiv : ∀ i, q i ∣ p) :
    Fintype.card ι ≤ p.totalDegree / 2 := by
  classical
  suffices H : ∀ s : Finset ι, ∀ f : MvPolynomial τ K, f ≠ 0 → (∀ i ∈ s, q i ∣ f) →
      s.card * 2 ≤ f.totalDegree by
    exact (Nat.le_div_iff_mul_le (by decide)).mpr (H .univ p hp (fun i _ ↦ hdiv i))
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    intro f hf h
    obtain ⟨g,hg⟩ := h i (Finset.mem_insert_self ..)
    have hn : g ≠ 0 := fun he ↦ hf (by simp [hg,he])
    have hrec := ih g hn (by
      intro j hj
      have hd := h j (Finset.mem_insert_of_mem hj)
      rw [hg] at hd
      refine ((hq j).prime.dvd_or_dvd hd).resolve_left fun hji ↦ ?_
      have he : j = i := hdist (Associates.mk_eq_mk_iff_associated.mpr <|
        (hq j).prime.irreducible.associated_of_dvd (hq i).prime.irreducible hji)
      exact hi (he ▸ hj))
    rw [hg,totalDegree_mul_of_isDomain (hq i).prime.ne_zero hn,(hq i).degree,Finset.card_insert_of_notMem hi]
    omega

end Erdos1083.TopQuad17
