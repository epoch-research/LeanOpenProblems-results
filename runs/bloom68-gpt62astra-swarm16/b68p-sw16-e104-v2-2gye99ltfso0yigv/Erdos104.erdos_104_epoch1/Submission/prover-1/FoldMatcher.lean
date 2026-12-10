import Submission.FoldMatcherJoint
import Submission.FoldMatcherSeries
noncomputable section
open scoped PowerSeries
namespace Erdos104.FoldMatcher
theorem map_eval3 {k S T : Type*} [CommRing k] [CommRing S] [CommRing T] [Algebra k S] [Algebra k T]
    (f : S →ₐ[k] T) (a b c : S) (P : Tri k) :
    f (eval3 (algebraMap k S) a b c P) = eval3 (algebraMap k T) (f a) (f b) (f c) P := by
  have h := comp_eval3 f.toRingHom (algebraMap k S) a b c
  have hbase : f.toRingHom.comp (algebraMap k S) = algebraMap k T := f.comp_algebraMap
  rw [hbase] at h
  exact DFunLike.congr_fun h P
abbrev FoldTarget (R : Type*) [Field R] := AlgebraicClosure (FractionRing R⟦X⟧)
abbrev seriesIncl (k R : Type*) [Field k] [Field R] [Algebra k R] : R⟦X⟧ →ₐ[k] FoldTarget R :=
  IsScalarTower.toAlgHom k R⟦X⟧ (FoldTarget R)
theorem seriesIncl_injective (k R : Type*) [Field k] [Field R] [Algebra k R] :
    Function.Injective (seriesIncl k R) := by
  change Function.Injective (algebraMap R⟦X⟧ (FoldTarget R))
  rw [IsScalarTower.algebraMap_eq R⟦X⟧ (FractionRing R⟦X⟧) (FoldTarget R)]
  exact (algebraMap (FractionRing R⟦X⟧) _).injective.comp (IsFractionRing.injective _ _)
variable {k K R Ω : Type*} [Field k] [Field K] [Field R] [Field Ω]
  [Algebra k K] [Algebra k R] [Algebra k Ω] [IsAlgClosed Ω]
theorem exists_fold_match [CharZero k] (incl : R⟦X⟧ →ₐ[k] Ω) (hincl : Function.Injective incl)
    {H : Tri k} (hir : Irreducible H) {a b c : K} (hon : eval3 (algebraMap k K) a b c H = 0)
    (hind : PairIndependent k b c) (A B C : R⟦X⟧) (hfold : eval3 (algebraMap k R⟦X⟧) A B C H = 0)
    (htB : Transcendental k (PowerSeries.constantCoeff B))
    (dB : PowerSeries.coeff 1 B = 0) (dC : PowerSeries.coeff 1 C ≠ 0)
    (s : Set K) (hs : ∀ x ∈ s, IsAlgebraic (pairField k b c) x) :
    ∃ φ : jointField k a b c s →ₐ[k] Ω,
      φ (tripleToJoint k a b c s (genA k a b c)) = incl A ∧
      φ (tripleToJoint k a b c s (genB k a b c)) = incl B ∧
      φ (tripleToJoint k a b c s (genC k a b c)) = incl C := by
  have hΩ : eval3 (algebraMap k Ω) (incl A) (incl B) (incl C) H = 0 := by
    rw [← map_eval3, hfold, map_zero]
  exact exists_match_joint hir hon hΩ (Or.inr (Or.inr hind))
    (Or.inr (Or.inr (pairIndependent_map incl hincl (series_pairIndependent htB dB dC)))) s hs
private lemma coe_jointA (a b c : K) (s : Set K) :
    (tripleToJoint k a b c s (genA k a b c) : K) = a := rfl
private lemma coe_jointB (a b c : K) (s : Set K) :
    (tripleToJoint k a b c s (genB k a b c) : K) = b := rfl
private lemma coe_jointC (a b c : K) (s : Set K) :
    (tripleToJoint k a b c s (genC k a b c) : K) = c := rfl
theorem exists_packet_maps [CharZero k] {ι : Type*}
    (incl : R⟦X⟧ →ₐ[k] Ω) (hincl : Function.Injective incl) {H : Tri k} (hir : Irreducible H)
    (sB sC : Set K) (b : ι → IntermediateField.adjoin k sB) (c : ι → IntermediateField.adjoin k sC)
    (j : ι) (a : K) (hon : ∀ i, eval3 (algebraMap k K) a (b i) (c i) H = 0)
    (hind : PairIndependent k (b j : K) (c j : K))
    (hs : ∀ x ∈ sB ∪ sC, IsAlgebraic (pairField k (b j : K) (c j : K)) x)
    (A B C : R⟦X⟧) (hfold : eval3 (algebraMap k R⟦X⟧) A B C H = 0)
    (htB : Transcendental k (PowerSeries.constantCoeff B))
    (dB : PowerSeries.coeff 1 B = 0) (dC : PowerSeries.coeff 1 C ≠ 0) :
    ∃ (f : IntermediateField.adjoin k sB →ₐ[k] Ω) (g : IntermediateField.adjoin k sC →ₐ[k] Ω),
      incl B = f (b j) ∧ incl C = g (c j) ∧
      ∀ i, eval3 (algebraMap k Ω) (incl A) (f (b i)) (g (c i)) H = 0 := by
  let S := sB ∪ sC
  let D := jointField k a (b j : K) (c j : K) S
  let a' := tripleToJoint k a (b j : K) (c j : K) S (genA k a (b j : K) (c j : K))
  obtain ⟨φ, ha, hb, hc⟩ := exists_fold_match incl hincl hir (hon j) hind A B C hfold htB dB dC S hs
  have hB : IntermediateField.adjoin k sB ≤ D :=
    IntermediateField.adjoin.mono k _ _ (Set.subset_union_left.trans Set.subset_union_right)
  have hC : IntermediateField.adjoin k sC ≤ D :=
    IntermediateField.adjoin.mono k _ _ (Set.subset_union_right.trans Set.subset_union_right)
  let iB := IntermediateField.inclusion hB
  let iC := IntermediateField.inclusion hC
  have hbj : iB (b j) = tripleToJoint k a (b j : K) (c j : K) S (genB k a (b j : K) (c j : K)) :=
    Subtype.ext ((IntermediateField.coe_inclusion hB (b j)).trans (coe_jointB _ _ _ S).symm)
  have hcj : iC (c j) = tripleToJoint k a (b j : K) (c j : K) S (genC k a (b j : K) (c j : K)) :=
    Subtype.ext ((IntermediateField.coe_inclusion hC (c j)).trans (coe_jointC _ _ _ S).symm)
  refine ⟨φ.comp iB, φ.comp iC, hb.symm.trans (congrArg φ hbj.symm),
    hc.symm.trans (congrArg φ hcj.symm), fun i => ?_⟩
  have hz : eval3 (algebraMap k D) a' (iB (b i)) (iC (c i)) H = 0 := by
    apply D.val.injective
    rw [map_zero]
    refine (map_eval3 D.val a' (iB (b i)) (iC (c i)) H).trans ?_
    change eval3 _ (a' : K) (iB (b i) : K) (iC (c i) : K) H = 0
    rw [show (a' : K) = a from coe_jointA _ _ _ S,
      show (iB (b i) : K) = b i from IntermediateField.coe_inclusion hB _,
      show (iC (c i) : K) = c i from IntermediateField.coe_inclusion hC _]
    exact hon i
  change eval3 (algebraMap k Ω) (incl A) (φ (iB (b i))) (φ (iC (c i))) H = 0
  rw [← ha, ← map_eval3, hz, map_zero]
end Erdos104.FoldMatcher
