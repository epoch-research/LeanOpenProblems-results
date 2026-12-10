import Submission.Proof.Work.RQETactic
import Submission.Proof.Work.RQERealRank

/-! # A generic point of a full-dimensional real trace is a relative germ

At a tuple with a full independent subtuple `U`, augmenting by one polynomial
readout `Y` gives a nonzero relation `F(U,Y)` on the whole support. Removing all
powers of `Y` shows that if the readout is zero here, it is locally zero on the
support. This detects full-dimensional trace germs without irreducible decomposition.
-/
namespace Erdos1083.GermGeneric6
open MvPolynomial Set Filter Algebra RealRank RQE
open scoped Topology
noncomputable section
variable {ι J K : Type*} [Field K] [Algebra K ℝ]

/-- Add a polynomial readout as the distinguished coordinate, retaining the
projection slots. The target includes the case of zero retained slots. -/
def aug (p : MvPolynomial ι K) (f : J → ι) (x : ι → ℝ) (k : Option J) : ℝ :=
  k.elim (aeval x p) (x ∘ f)

lemma continuous_aug (p : MvPolynomial ι K) (f : J → ι) : Continuous (aug p f) := by
  apply continuous_pi
  intro k; cases k with
  | none => exact continuous_test p
  | some j => exact continuous_apply (f j)

private lemma eval_in_field (p : MvPolynomial ι K) (x : ι → ℝ) : aeval x p ∈ PointField K x := by
  let F := PointField K x
  let t (i : ι) : F := ⟨x i, IntermediateField.subset_adjoin _ _ ⟨i,rfl⟩⟩
  have hh := AlgHom.congr_fun (comp_aeval t F.val) p
  exact hh ▸ (aeval t p).property

lemma rank_aug_le (p : MvPolynomial ι K) (f : J → ι) (x : ι → ℝ) :
    trdeg K (PointField K (aug p f x)) ≤ trdeg K (PointField K x) := by
  have he : PointField K (aug p f x) ≤ PointField K x := IntermediateField.adjoin_le_iff.mpr (by
    rintro _ ⟨j,rfl⟩
    rcases j with _|j
    · exact eval_in_field p x
    · exact IntermediateField.subset_adjoin _ _ ⟨f j,rfl⟩)
  exact trdeg_le_of_injective (IntermediateField.inclusion he) (IntermediateField.inclusion he).injective

/-- Elementary polynomial strip at the distinguished zero coordinate. -/
theorem factor_zero (P : MvPolynomial (Option J) K) (hn : P ≠ 0) :
    ∃ (m : ℕ) (Q : MvPolynomial (Option J) K) (s : MvPolynomial J K),
      P = X none ^ m * Q ∧ s ≠ 0 ∧ ∀ v : J → ℝ, aeval (fun i => i.elim 0 v) Q = aeval v s := by
  let A := optionEquivLeft K J
  have h : A P ≠ 0 := (map_ne_zero_iff _ A.injective).2 hn
  obtain ⟨q,he,hnd⟩ := (A P).exists_eq_pow_rootMultiplicity_mul_and_not_dvd h 0
  simp only [map_zero,sub_zero] at he hnd
  refine ⟨(A P).rootMultiplicity 0,A.symm q,q.coeff 0, A.injective ?_,fun hq ↦ hnd (Polynomial.X_dvd_iff.mpr hq),?_⟩
  · simpa [A] using he
  · intro v
    let F : MvPolynomial (Option J) K →+* ℝ := (aeval v).toRingHom.comp
      (Polynomial.constantCoeff.comp A.toRingHom)
    have hF : F = (aeval (fun i : Option J ↦ i.elim 0 v)).toRingHom := by
      ext i
      · simp [F,A]
      · cases i <;> simp [F,A]
    have hh := DFunLike.congr_fun hF (A.symm q)
    simpa [F] using hh.symm

/-- Rank test at a generic point over the coefficient field of the whole support
AND the test query. The vanisher is obtained on the whole augmented set,
not incorrectly just on the zero trace. -/
theorem generic_zero_germ [Countable K] [Fintype ι] [Fintype J]
    {S : Set (ι → ℝ)} (hS : Semialgebraic (algebraMap K ℝ) S)
    (p : MvPolynomial ι K) (f : J → ι) {x : ι → ℝ} (_hx : x ∈ S)
    (hr : dim S ≤ Fintype.card J) (hg : AlgebraicIndependent K (x ∘ f)) (he : aeval x p = 0) :
    ∀ᶠ y in 𝓝[S] x, aeval y p = 0 := by
  let V := aug p f '' S
  have hV : Semialgebraic (algebraMap K ℝ) V := by
    apply hS.image (algebraMap K ℝ)
    intro j; rcases j with _|j
    · exact Semiscalar.poly _ p
    · exact Semiscalar.coord _ (f j)
  rcases hV with ⟨T,hT'⟩
  have hT : Dict V T := controls_iff_dict.mp hT'
  obtain ⟨P,hP,_,hp⟩ := vanisher hT (D := T.sup totalDegree) (by
    intro h'
    obtain ⟨_,⟨y,hy,rfl⟩,hi⟩ := exists_independent (K := K) h'
    have H := (rank_ge_of_indep (K := K) (x := aug p f y) id hi).trans ((rank_aug_le p f y).trans (rank_le_dim hS.projectionDicts hy))
    simp only [Fintype.card_option, Nat.cast_le] at H
    omega) (fun _ hp ↦ Finset.le_sup hp)
  obtain ⟨m,Q,t,hfac,ht,hQ⟩ := factor_zero P hP
  have hv : aeval (aug p f x) Q ≠ 0 := by
    rw [show aug p f x = _ from funext fun k ↦ congrArg (fun r ↦ k.elim r (x ∘ f)) he, hQ]
    exact fun H ↦ ht (hg.eq_zero_of_aeval_eq_zero _ H)
  have hh := ((continuous_test Q).comp (continuous_aug p f)).continuousAt.eventually_ne hv
  filter_upwards [hh.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with y hy hyS
  have hy' := hp (aug p f y) ⟨y,hyS,rfl⟩
  rw [hfac,map_mul,map_pow,aeval_X] at hy'
  by_contra hn
  exact pow_ne_zero m hn ((mul_eq_zero.mp hy').resolve_right hy)

end
end Erdos1083.GermGeneric6
