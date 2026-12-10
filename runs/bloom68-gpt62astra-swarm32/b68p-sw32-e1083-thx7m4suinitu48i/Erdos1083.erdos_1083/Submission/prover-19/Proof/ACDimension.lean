import Submission.Proof.AffineChevalley
import Submission.Proof.StratBlockRank

/-! .                                                                            

                                                                                         
                                                                                             
                                                                                                 
-/

namespace Erdos1083.AC
open MvPolynomial Finset Set Filter
open scoped Topology
noncomputable section

variable {σ ι τ : Type*}

section Field
variable {K : Type*} [Field K] [Infinite K]

/-- .                                                                        -/
theorem bounded_relation_of_not_polyDense (s : Code K σ) {D : ℕ} (hb : Bounded D s)
    (h : ¬PolyDense (evalCode s)) :
    ∃ p : MvPolynomial σ K, p ≠ 0 ∧ p.totalDegree ≤ D^2 ∧ ∀ x ∈ evalCode s, aeval x p = 0 := by
  classical
  have hB (c : s) : ∃ q : MvPolynomial σ K, q ≠ 0 ∧ q.totalDegree ≤ D ∧
      ∀ x ∈ evalCode {c.1}, aeval x q = 0 := by
    by_cases hf : c.1.f = 0
    · exact ⟨1,one_ne_zero,by simp,fun x hx => by simp [mem_evalCode,hf] at hx⟩
    · have aux : ¬∀ i, c.1.g i = 0 := fun h0 =>
        h ((polyDense_code s).mpr ⟨c.1,c.property,(polyDense_basic _).mpr ⟨hf,h0⟩⟩)
      obtain ⟨j,hj⟩ := not_forall.mp aux
      refine ⟨c.1.g j,hj,(hb.2 _ c.2).2.2 j,fun x hx => ?_⟩
      obtain ⟨c',hc',hc0,-⟩ := mem_evalCode.mp hx
      obtain hc' := Finset.mem_singleton.mp hc'
      subst c'
      exact hc0 j
  choose q hq hdeg hzero using hB
  refine ⟨∏ c : s, q c,prod_ne_zero_iff.mpr (fun c _ => hq c),?_,?_⟩
  · calc
      _ ≤ ∑ c : s, (q c).totalDegree := MvPolynomial.totalDegree_finsetProd ..
      _ ≤ ∑ _ : s, D := sum_le_sum fun c _ => hdeg c
      _ = s.card*D := by simp
      _ ≤ D^2 := by simpa [pow_two] using Nat.mul_le_mul_right D hb.1
  · intro x hx
    obtain ⟨c,hc,hg,hf⟩ := mem_evalCode.mp hx
    rw [map_prod, Finset.prod_eq_zero_iff]
    exact ⟨⟨c,hc⟩,mem_univ _,hzero _ _ (mem_evalCode.mpr ⟨_,mem_singleton_self _,hg,hf⟩)⟩

/-- .                                                                                      
                                                                                    -/
theorem DefSet.uniform_fiber_relation {s : Set (ι ⊕ σ → K)} (hs : DefSet s) :
    ∃ D, ∀ u : ι → K, ¬PolyDense ((Sum.elim u) ⁻¹' s) →
    ∃ p : MvPolynomial σ K, p ≠ 0 ∧ p.totalDegree ≤ D ∧
      ∀ x : σ → K, Sum.elim u x ∈ s → aeval x p = 0 := by
  obtain ⟨C,rfl⟩ := hs
  obtain ⟨D,hD⟩ := exists_bound_code_specialize C
  refine ⟨D^2, fun u h => ?_⟩
  rw [← evalCode_specialize] at h
  simpa only [evalCode_specialize,Set.mem_preimage] using
    bounded_relation_of_not_polyDense _ (hD u) h

end Field

section Dense
variable {L : Type*} [RCLike L] [Fintype σ]

/-- .                                                                      -/
theorem dense_eval_ne_zero (p : MvPolynomial σ L) (hp : p ≠ 0) :
    Dense {x : σ → L | eval x p ≠ 0} := by
  apply dense_iff_inter_open.mpr
  rintro U hU ⟨a,ha⟩
  by_contra h
  have he : ∀ x ∈ U, eval x p = 0 := by
    intro x hx
    by_contra hx'
    exact h ⟨x,hx,hx'⟩
  have hz := (AnalyticOnNhd.eval_mvPolynomial p).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    isPreconnected_univ (Set.mem_univ a) (by filter_upwards [hU.mem_nhds ha] with y hy; exact he y hy)
  exact hp (MvPolynomial.funext fun x => by simpa using hz (Set.mem_univ x))

/-- .                                                                                       
                                                                                -/
theorem dense_algIndependent {K : Type*} [Field K] [Countable K] [Algebra K L] :
    Dense {x : σ → L | AlgebraicIndependent K x} := by
  classical
  let nz := {p : MvPolynomial σ K // p ≠ 0}
  let : Countable (MvPolynomial σ K) :=
    Function.Injective.countable (f := @AddMonoidAlgebra.coeff K (σ →₀ ℕ) _) AddMonoidAlgebra.coeff_injective
  let U : nz → Set (σ → L) := fun p => {x | eval x (MvPolynomial.map (algebraMap K L) p.1) ≠ 0}
  have hu (p : nz) : IsOpen (U p) := isOpen_ne_fun (continuous_eval _) continuous_const
  have hd (p : nz) : Dense (U p) := dense_eval_ne_zero _ (by
    intro hz; exact p.2 ((MvPolynomial.map_injective (algebraMap K L) (algebraMap K L).injective)
      (hz.trans (map_zero _).symm)))
  apply (dense_iInter_of_isOpen hu hd).mono
  intro x hx
  apply algebraicIndependent_iff.mpr
  intro q hq
  by_contra hn
  have hh := Set.mem_iInter.mp hx (⟨q,hn⟩ : nz)
  apply hh
  rwa [MvPolynomial.eval_map]
  

/-- .                                                                                     
                                                                     -/
theorem exists_independent_of_polyDense {K : Type*} [Field K] [Countable K] [Algebra K L]
    (C : Code L σ) (hd : PolyDense (evalCode C)) :
    ∃ x ∈ evalCode C, AlgebraicIndependent K x := by
  obtain ⟨c,hc,hd'⟩ := (polyDense_code C).mp hd
  obtain ⟨hf,hg⟩ := (polyDense_basic _).mp hd'
  have hn := (dense_eval_ne_zero _ hf).nonempty
  obtain ⟨x,hx,hi⟩ := dense_iff_inter_open.mp (dense_algIndependent (σ := σ) (K := K) (L := L))
    _ (isOpen_ne_fun c.f.continuous_eval continuous_const) hn
  exact ⟨x,mem_evalCode.mpr ⟨c,hc,fun j => by simp [hg], hx⟩,hi⟩

end Dense
end
end Erdos1083.AC
