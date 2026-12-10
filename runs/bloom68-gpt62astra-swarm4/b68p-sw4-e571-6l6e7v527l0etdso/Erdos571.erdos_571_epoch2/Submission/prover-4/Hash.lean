import Submission.Parametric

open MvPolynomial
open scoped BigOperators

namespace Erdos571.Lower

variable {F K I E : Type} [Field F] [Field K] [Algebra F K] [Fintype I]

def key {R : Type} [CommSemiring R] [Algebra F R] (w : I → F) (z : I → R) : R :=
  ∑ i, algebraMap F R (w i) * z i

/-- One of the finitely many base-field linear forms separates a bounded
number of distinct points, even if the points lie in a larger field. -/
theorem exists_injective_key [Fintype E] [Fintype F] (z : E → I → K)
    (hinj : Function.Injective z) (hF : Fintype.card E * Fintype.card E < Fintype.card F) :
    ∃ w : I → F, Function.Injective (fun e ↦ key w (z e)) := by
  classical
  let L (e f : E) : MvPolynomial I K := ∑ i, X i * C (z e i - z f i)
  have ev (e f : E) (x : I → K) : eval x (L e f) = ∑ i, x i * (z e i - z f i) := by
    simp [L]
  have nz (e f : E) (h : e ≠ f) : L e f ≠ 0 := by
    obtain ⟨i, hi⟩ : ∃ i, z e i ≠ z f i := by
      by_contra! he
      exact h (hinj (funext he))
    intro he
    have := congrArg (eval (Pi.single i 1)) he
    rw [ev, map_zero] at this
    exact hi (sub_eq_zero.mp (by simpa [Pi.single_apply] using this))
  let A (ef : E × E) : MvPolynomial I K := if ef.1 = ef.2 then 1 else L ef.1 ef.2
  have hn : ∀ ef, A ef ≠ 0 := by
    rintro ⟨e,f⟩; by_cases h : e = f <;> simp [A,h,nz]
  let P := ∏ ef, A ef
  have hP : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hn i
  have hl : P.totalDegree ≤ Fintype.card E * Fintype.card E := by
    calc _ ≤ ∑ ef, (A ef).totalDegree := totalDegree_finsetProd ..
         _ ≤ ∑ _ : E × E, 1 := Finset.sum_le_sum fun ef _ ↦ by
           rcases ef with ⟨e,f⟩
           by_cases h : e = f
           · simp [A,h]
           · simp only [A, if_neg h, L]
             apply totalDegree_finsetSum_le
             intro i _; simpa only [totalDegree_C, totalDegree_X, add_zero] using totalDegree_mul (X i) (C (z e i - z f i))
         _ = _ := by simp
  let S := Finset.univ.image (algebraMap F K)
  have hs : S.card = Fintype.card F := Finset.card_image_of_injective _ (algebraMap F K).injective
  obtain ⟨x,hx,hxP⟩ := grid_hit P hP (fun _ ↦ S) (fun _ ↦ hs ▸ hl.trans_lt hF)
  have (i : I) : ∃ a : F, algebraMap F K a = x i := by simpa [S] using hx i
  choose w hw using this
  refine ⟨w, ?_⟩
  intro e f he
  by_contra h
  have hz : eval x (A (e,f)) ≠ 0 := by
    apply (Finset.prod_ne_zero_iff.mp (by simpa only [P, map_prod] using hxP) : ∀ i ∈ Finset.univ, eval x (A i) ≠ 0) (e,f) (Finset.mem_univ _)
  apply hz
  simp only [A, if_neg h, ev, mul_sub, Finset.sum_sub_distrib]
  simpa [key,hw] using sub_eq_zero.mpr he

end Erdos571.Lower
