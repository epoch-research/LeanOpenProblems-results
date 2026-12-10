import Submission.AlgGraph

/-! Elementary product-grid lemmas for the last specialization step. -/
namespace E571.Alg
open Function MvPolynomial

/-- Among more than `n^b` distinct vectors, one coordinate takes more than
`n` values. Applies in an infinite field too: only the image sets are counted. -/
theorem large_coordinate {B W K : Type*} [Fintype B] [Fintype W] (n : ℕ)
    (hcard : n ^ Fintype.card W < Fintype.card B) (v : B → W → K) (hv : Injective v) :
    ∃ (w : W) (U : Finset K), n < U.card ∧ ∀ x ∈ U, ∃ j, v j w = x := by
  classical
  let U (w : W) := Finset.univ.image (fun j => v j w)
  have hmem (b : B) (w : W) : v b w ∈ U w := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have hh : ∃ w, n < (U w).card := by
    by_contra! H
    let t (b : B) (w : W) : U w := ⟨v b w,hmem b w⟩
    have ht : Injective t := fun i j h => hv (funext fun w => congrArg Subtype.val (congrFun h w))
    have hl := Fintype.card_le_of_injective t ht
    rw [Fintype.card_pi] at hl
    have hu : (∏ w, Fintype.card ↥(U w)) ≤ ∏ _ : W, n :=
      Finset.prod_le_prod' fun w _ => by simpa using H w
    exact (not_le_of_gt hcard) (by simpa using hl.trans hu)
  obtain ⟨w,hw⟩ := hh
  refine ⟨w,U w,hw,?_⟩
  intro x hx
  obtain ⟨b,_,hb⟩ := Finset.mem_image.mp hx
  exact ⟨b,hb⟩

/-- Evaluation after separating the petal scalars from the parameters. -/
theorem eval_split {R S I K : Type*} [CommSemiring R] [CommSemiring K] [Algebra R K]
    (p : MvPolynomial (S ⊕ I) R) (x : S → K) (θ : I → K) :
    eval x (map (aeval θ).toRingHom (sumAlgEquiv R S I p)) = aeval (Sum.elim x θ) p := by
  induction p using induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add,hp,hq]
  | mul_X p i hp => simp only [map_mul, hp]; cases i <;> simp

/-- Specializing coefficients does not increase a variable degree. -/
theorem map_degree_bound {R K S : Type*} [CommSemiring R] [CommSemiring K]
    (f : R →+* K) (p : MvPolynomial S R) (i : S) :
    (map f p).degreeOf i ≤ p.totalDegree :=
  degreeOf_le_iff.mpr fun _ hm => (le_degreeOf_of_mem_support i (support_map_subset f p hm)).trans
    (degreeOf_le_totalDegree p i)

end E571.Alg
