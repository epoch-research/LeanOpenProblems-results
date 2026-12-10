import Submission.Proof.ChordDivisorPlace
import Mathlib.FieldTheory.Galois.Infinite

/-! # From *all* matched fibers to a common Möbius graph

One coordinate field can itself serve as the algebraically closed residue
field. Fix a sheet on the right and vary the left one by *all* automorphisms
over its parameter. The reverse test is indispensable for the degree bound. -/
namespace Audit104.ChordDivisor
noncomputable section
open IntermediateField Polynomial
variable {k Ω L K : Type*} [Field k] [Field Ω] [Field L] [Field K]
  [Algebra k Ω] [Algebra k L] [Algebra k K]
variable {A B : IntermediateField k Ω}

theorem ratAt_formula {s : L} (h : Transcendental k s) (q : RatFunc k) :
    ratAt h q = aeval s q.num / aeval s q.denom := RatFunc.algEquivOfTranscendental_apply s h q

theorem ratAt_natural {s : L} {t : K} (hs : Transcendental k s) (ht : Transcendental k t)
    (j : L →ₐ[k] K) (hj : j s = t) (q : RatFunc k) : j (ratAt hs q) = ratAt ht q := by
  subst t; simp [ratAt_formula,aeval_algHom_apply]

/-- All residues in `A` above a common value agree. This single algebraically
closed receiving field suffices for descent. -/
def Agreement (s r : A) (t w : B) : Prop := ∀ (a : A →ₐ[k] A) (b : B →ₐ[k] A),
  a s = b t → a r = b w

variable [CharZero k] [IsAlgClosed A]

theorem common_rational_of_agreement {s r : A} {t w : B}
    (hs : Parameter k s) (ht : Parameter k t) (agree : Agreement s r t w) :
    ∃ q : RatFunc k, r = ratAt hs.trans q ∧ w = ratAt ht.trans q := by
  have := Algebra.charZero_of_charZero k A
  have := hs.alg
  have : IsAlgClosure k⟮s⟯ A := ⟨inferInstance,hs.alg⟩
  have : IsGalois k⟮s⟯ A := ⟨⟩
  obtain ⟨b,hb⟩ := exists_sheet ht hs.trans
  have hid : r = b w := agree (AlgHom.id k A) b hb.symm
  have hf : r ∈ Set.range (algebraMap k⟮s⟯ A) := by
    apply (InfiniteGalois.mem_range_algebraMap_iff_fixed r).mpr
    intro f
    have hfs : f s = s := f.commutes (AdjoinSimple.gen k s)
    exact (agree (f.toAlgHom.restrictScalars k) b (hfs.trans hb.symm)).trans hid.symm
  obtain ⟨p,hp⟩ := hf
  let e := RatFunc.algEquivOfTranscendental s hs.trans
  let q := e.symm p
  have hq : ratAt hs.trans q = r := by change (e (e.symm p) : A) = _; rw [e.apply_symm_apply]; exact hp
  exact ⟨q,hq.symm,b.injective (hid.symm.trans (hq.symm.trans (ratAt_natural ht.trans hs.trans b hb q).symm))⟩

/-- Square splitting forces a common rational function *generating* the
rational field, not just a nonconstant function of one of the projections. -/
theorem common_generator_of_agreement {s r : A} {t w : B}
    (hs : Parameter k s) (hr : Parameter k r) (ht : Parameter k t) (hw : Parameter k w)
    (plus : Agreement s r t w) (minus : Agreement r s w t) :
    ∃ q : RatFunc k, r = ratAt hs.trans q ∧ w = ratAt ht.trans q ∧ k⟮q⟯ = ⊤ := by
  obtain ⟨q,hqr,hqw⟩ := common_rational_of_agreement hs ht plus
  obtain ⟨u,hur,_⟩ := common_rational_of_agreement hr hw minus
  have hsr : s ∈ k⟮r⟯ := hur ▸ (RatFunc.algEquivOfTranscendental r hr.trans u).2
  have hmap : k⟮q⟯.map (ratAt hs.trans) = k⟮r⟯ := by rw [adjoin_map,Set.image_singleton,← hqr]
  have hx : (RatFunc.X : RatFunc k) ∈ k⟮q⟯ := by
    apply (map_mem_map k⟮q⟯ (ratAt hs.trans)).mp
    rw [ratAt_X,hmap]; exact hsr
  exact ⟨q,hqr,hqw,top_unique (RatFunc.adjoin_X (K := k) ▸ adjoin_simple_le_iff.mpr hx)⟩

/-- Fractional-linear normal form shared by the two original curve points.
The matrix will be nondegenerate since the output is transcendental. -/
theorem common_mobius_of_agreement {s r : A} {t w : B}
    (hs : Parameter k s) (hr : Parameter k r) (ht : Parameter k t) (hw : Parameter k w)
    (plus : Agreement s r t w) (minus : Agreement r s w t) :
    ∃ a b c d : k, (c ≠ 0 ∨ d ≠ 0) ∧
      r = (algebraMap k A a * s + algebraMap k A b) / (algebraMap k A c * s + algebraMap k A d) ∧
      w = (algebraMap k B a * t + algebraMap k B b) / (algebraMap k B c * t + algebraMap k B d) := by
  obtain ⟨q,hqr,hqw,hgen⟩ := common_generator_of_agreement hs hr ht hw plus minus
  have h := q.finrank_eq_max_natDegree
  rw [hgen,IntermediateField.finrank_top] at h
  obtain ⟨a,b,hab⟩ := exists_eq_X_add_C_of_natDegree_le_one ((le_max_left ..).trans h.ge)
  obtain ⟨c,d,hcd⟩ := exists_eq_X_add_C_of_natDegree_le_one ((le_max_right ..).trans h.ge)
  refine ⟨a,b,c,d,?_,?_,?_⟩
  · by_contra! hn; exact q.denom_ne_zero (by simp [hcd,hn])
  · simpa only [ratAt_formula,hab,hcd,map_add,map_mul,aeval_C,aeval_X] using hqr
  · simpa only [ratAt_formula,hab,hcd,map_add,map_mul,aeval_C,aeval_X] using hqw

variable [IsAlgClosed k]

omit [IsAlgClosed A] in
theorem agreement_of_no_mixed (ind : Separate A B) {s r : A} {t w : B} (ht : Parameter k t)
    (h : ¬ MixedOdd A B (chord s r t w)) : Agreement s r t w := by
  have := Algebra.charZero_of_charZero k A
  intro a b he
  obtain ⟨S⟩ := chart A B ht ind a b
  exact not_not.mp fun hm ↦ h (S.mixed_mismatch he hm)

theorem common_mobius (ind : Separate A B) {s r : A} {t w : B}
    (hs : Parameter k s) (hr : Parameter k r) (ht : Parameter k t) (hw : Parameter k w)
    (sq : IsSquare (chord s r t w)) :
    ∃ a b c d : k, (c ≠ 0 ∨ d ≠ 0) ∧
      r = (algebraMap k A a * s + algebraMap k A b) / (algebraMap k A c * s + algebraMap k A d) ∧
      w = (algebraMap k B a * t + algebraMap k B b) / (algebraMap k B c * t + algebraMap k B d) :=
  common_mobius_of_agreement hs hr ht hw (all_sheets ind ht sq)
    (all_sheets ind hw (chord_swap s r t w ▸ sq))

end
end Audit104.ChordDivisor
