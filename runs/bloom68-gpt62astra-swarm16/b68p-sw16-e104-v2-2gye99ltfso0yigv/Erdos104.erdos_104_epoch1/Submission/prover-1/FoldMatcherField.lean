import Submission.FoldMatcherKernel
noncomputable section
open Polynomial
open scoped IntermediateField.algebraAdjoinAdjoin
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace Erdos104.FoldMatcher
variable (k : Type*) [Field k] {K : Type*} [Field K] [Algebra k K]
abbrev tripleField (a b c : K) := IntermediateField.adjoin k ({a, b, c} : Set K)
def genA (a b c : K) : tripleField k a b c := ⟨a, IntermediateField.subset_adjoin k _ (by simp)⟩
def genB (a b c : K) : tripleField k a b c := ⟨b, IntermediateField.subset_adjoin k _ (by simp)⟩
def genC (a b c : K) : tripleField k a b c := ⟨c, IntermediateField.subset_adjoin k _ (by simp)⟩
private abbrev tripleRing (a b c : K) := Algebra.adjoin k ({a, b, c} : Set K)
private def coordEval (a b c : K) : Tri k →ₐ[k] tripleRing k a b c :=
  let D := tripleRing k a b c
  let a' : D := ⟨a, Algebra.subset_adjoin (by simp)⟩
  let b' : D := ⟨b, Algebra.subset_adjoin (by simp)⟩
  let c' : D := ⟨c, Algebra.subset_adjoin (by simp)⟩
  { eval3 (algebraMap k D) a' b' c' with
    commutes' := fun r => by simp [eval3, eval2, Polynomial.algebraMap_apply, D] }
private lemma coe_coordEval (a b c : K) (P : Tri k) :
    (coordEval k a b c P : K) = eval3 (algebraMap k K) a b c P := by
  let D := tripleRing k a b c
  let a' : D := ⟨a, Algebra.subset_adjoin (by simp)⟩
  let b' : D := ⟨b, Algebra.subset_adjoin (by simp)⟩
  let c' : D := ⟨c, Algebra.subset_adjoin (by simp)⟩
  have he := comp_eval3 D.val.toRingHom (algebraMap k D) a' b' c'
  exact DFunLike.congr_fun he P
private lemma coordEval_surjective (a b c : K) : Function.Surjective (coordEval k a b c) := by
  rintro ⟨x, hx⟩
  suffices h : ∃ P, eval3 (algebraMap k K) a b c P = x by
    obtain ⟨P, hP⟩ := h
    exact ⟨P, Subtype.ext ((coe_coordEval ..).trans hP)⟩
  let f := eval3 (algebraMap k K) a b c
  apply Algebra.adjoin_induction (p := fun z _ => ∃ P : Tri k, f P = z) _ _ _ _ hx
  · intro y hy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
    rcases hy with rfl | rfl | rfl
    · exact ⟨C (C X), by simp [f, eval3, eval2]⟩
    · exact ⟨C X, by simp [f, eval3, eval2]⟩
    · exact ⟨X, by simp [f, eval3, eval2]⟩
  · exact fun r => ⟨C (C (C r)), by simp [f, eval3, eval2]⟩
  · rintro x y _ _ ⟨P, rfl⟩ ⟨Q, rfl⟩; exact ⟨P+Q, map_add ..⟩
  · rintro x y _ _ ⟨P, rfl⟩ ⟨Q, rfl⟩; exact ⟨P*Q, map_mul ..⟩
private lemma coordEval_ker (a b c : K) :
    RingHom.ker (coordEval k a b c).toRingHom = RingHom.ker (eval3 (algebraMap k K) a b c) := by
  ext P
  change coordEval k a b c P = 0 ↔ _
  rw [← Subtype.coe_inj, coe_coordEval]; rfl
variable {k} {L : Type*} [Field L] [Algebra k L]
private theorem equiv_of_presentations {A B D : Type*} [CommRing A] [CommRing B] [CommRing D]
    [Algebra k A] [Algebra k B] [Algebra k D] (f : A →ₐ[k] B) (g : A →ₐ[k] D)
    (hf : Function.Surjective f) (hg : Function.Surjective g)
    (hk : RingHom.ker f.toRingHom = RingHom.ker g.toRingHom) :
    ∃ e : B ≃ₐ[k] D, ∀ x, e (f x) = g x := by
  let v := AlgHom.liftOfSurjective f hf g hk.le
  have hv (x : A) : v (f x) = g x := AlgHom.liftOfSurjective_apply f hf g hk.le x
  have hinj : Function.Injective v := by
    apply (injective_iff_map_eq_zero v).mpr
    intro y hy
    obtain ⟨x, rfl⟩ := hf y
    exact (hk.ge (show x ∈ RingHom.ker g.toRingHom from (hv x).symm.trans hy) : x ∈ RingHom.ker f.toRingHom)
  exact ⟨AlgEquiv.ofBijective v ⟨hinj, AlgHom.liftOfSurjective_surjective f hf g hk.le hg⟩, hv⟩
theorem exists_tripleEquiv_of_ker_eq {a b c : K} {p q r : L}
    (hker : RingHom.ker (eval3 (algebraMap k K) a b c) = RingHom.ker (eval3 (algebraMap k L) p q r)) :
    ∃ e : tripleField k a b c ≃ₐ[k] tripleField k p q r,
      e (genA k a b c) = genA k p q r ∧ e (genB k a b c) = genB k p q r ∧
      e (genC k a b c) = genC k p q r := by
  let f := coordEval k a b c
  let g := coordEval k p q r
  have hf := coordEval_surjective k a b c
  have hg := coordEval_surjective k p q r
  have hk : RingHom.ker f.toRingHom = RingHom.ker g.toRingHom :=
    (coordEval_ker k a b c).trans (hker.trans (coordEval_ker k p q r).symm)
  obtain ⟨ε, hε⟩ := equiv_of_presentations (k := k) (A := Tri k) (B := tripleRing k a b c)
    (D := tripleRing k p q r) f g hf hg hk
  let e : tripleField k a b c ≃ₐ[k] tripleField k p q r := IsFractionRing.algEquivOfAlgEquiv ε
  have he (P : Tri k) : e (algebraMap _ (tripleField k a b c) (f P)) =
      algebraMap _ (tripleField k p q r) (g P) :=
    (IsFractionRing.algEquivOfAlgEquiv_algebraMap ε (f P)).trans (congrArg _ (hε P))
  refine ⟨e, ?_, ?_, ?_⟩
  · simpa [f, g, coordEval, eval3, eval2, genA] using! he (C (C X))
  · simpa [f, g, coordEval, eval3, eval2, genB] using! he (C X)
  · simpa [f, g, coordEval, eval3, eval2, genC] using! he X
theorem exists_tripleEquiv {H : Tri k} (hir : Irreducible H) {a b c : K} {p q r : L}
    (habc : eval3 (algebraMap k K) a b c H = 0) (hpqr : eval3 (algebraMap k L) p q r H = 0)
    (hK : HasIndependentPair k a b c) (hL : HasIndependentPair k p q r) :
    ∃ e : tripleField k a b c ≃ₐ[k] tripleField k p q r,
      e (genA k a b c) = genA k p q r ∧ e (genB k a b c) = genB k p q r ∧
      e (genC k a b c) = genC k p q r :=
  exists_tripleEquiv_of_ker_eq ((ker_eval3 hir habc hK).trans (ker_eval3 hir hpqr hL).symm)
end Erdos104.FoldMatcher
