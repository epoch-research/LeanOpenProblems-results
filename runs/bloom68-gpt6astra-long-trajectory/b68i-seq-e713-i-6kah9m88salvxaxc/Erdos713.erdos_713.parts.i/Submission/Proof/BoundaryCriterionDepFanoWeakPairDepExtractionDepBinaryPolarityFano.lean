import Submission.Proof.BoundaryCriterionDepFanoWeakPairDepExtractionDepBinaryPolarityBasic

/-!
# The characteristic-two Fano diagonal obstruction

This is an incidence statement, not a statement about induced copies.  Both
shores are only assumed to be injectively labelled.  Cross-product scalars
are proved nonzero using the distinctness of the relevant side-lines; hence
the polynomial identity below is not being used at a degenerate zero vector.
-/

namespace BinaryPolarity

open Matrix

variable {K : Type*} [Field K]

set_option maxHeartbeats 0 in
/-- The universal complete-quadrangle diagonal identity.  Its right hand
side vanishes in characteristic two. -/
lemma diagonal_identity (a b c g : Fin 3 → K) :
    ((a ⨯₃ b) ⨯₃ (c ⨯₃ g)) ⬝ᵥ
        (((a ⨯₃ c) ⨯₃ (b ⨯₃ g)) ⨯₃ ((b ⨯₃ c) ⨯₃ (a ⨯₃ g))) =
      2 * (a ⬝ᵥ (b ⨯₃ c)) * (a ⬝ᵥ (b ⨯₃ g)) *
        (a ⬝ᵥ (c ⨯₃ g)) * (b ⬝ᵥ (c ⨯₃ g)) := by
  simp only [cross_apply, dotProduct, Fin.sum_univ_succ]
  dsimp
  ring

/-- The intersection diagonal is a nonzero scalar multiple of the specified
point, because the two side-line representatives are different. -/
lemma diagonal_eq_nonzero_smul {a b c g d l m : Point K}
    (hab : a ≠ b) (hcg : c ≠ g) (hlm : l ≠ m)
    (hal : vec a ⬝ᵥ vec l = 0) (hbl : vec b ⬝ᵥ vec l = 0)
    (hdl : vec d ⬝ᵥ vec l = 0)
    (hcm : vec c ⬝ᵥ vec m = 0) (hgm : vec g ⬝ᵥ vec m = 0)
    (hdm : vec d ⬝ᵥ vec m = 0) :
    ∃ t : K, t ≠ 0 ∧
      (vec a ⨯₃ vec b) ⨯₃ (vec c ⨯₃ vec g) = t • vec d := by
  obtain ⟨s, hs, hs'⟩ := cross_eq_nonzero_smul hab hal hbl
  obtain ⟨t, ht, ht'⟩ := cross_eq_nonzero_smul hcg hcm hgm
  obtain ⟨r, hr, hr'⟩ := cross_eq_nonzero_smul (r := d) hlm
    (by simpa only [dotProduct_comm] using hdl)
    (by simpa only [dotProduct_comm] using hdm)
  refine ⟨s * t * r, mul_ne_zero (mul_ne_zero hs ht) hr, ?_⟩
  rw [hs', ht']
  simp [map_smul, LinearMap.smul_apply, smul_smul, hr', mul_assoc, mul_left_comm]

/-- If three distinct points are collinear in the scalar-triple-product
sense, any line through the first two also contains the third. -/
lemma orthogonal_of_triple_eq_zero {d e f l : Point K} (hde : d ≠ e)
    (hdl : vec d ⬝ᵥ vec l = 0) (hel : vec e ⬝ᵥ vec l = 0)
    (h : vec d ⬝ᵥ (vec e ⨯₃ vec f) = 0) : vec f ⬝ᵥ vec l = 0 := by
  obtain ⟨t, ht, ht'⟩ := cross_eq_nonzero_smul hde hdl hel
  rw [triple_product_permutation, triple_product_permutation, ht', dotProduct_smul] at h
  simpa [ht] using h

/-- The six side-line triples force the three diagonal points to be collinear
in characteristic two.  Distinct side-lines exclude zero intersection vectors. -/
lemma fano_diagonals_collinear [CharP K 2]
    (p : Fin 7 → Point K) (l : Fin 8 → Point K)
    (hp : Function.Injective p) (hl : Function.Injective l)
    (habd : vec (p 0) ⬝ᵥ vec (l 0) = 0 ∧ vec (p 1) ⬝ᵥ vec (l 0) = 0 ∧
      vec (p 3) ⬝ᵥ vec (l 0) = 0)
    (hace : vec (p 0) ⬝ᵥ vec (l 1) = 0 ∧ vec (p 2) ⬝ᵥ vec (l 1) = 0 ∧
      vec (p 4) ⬝ᵥ vec (l 1) = 0)
    (hbcf : vec (p 1) ⬝ᵥ vec (l 2) = 0 ∧ vec (p 2) ⬝ᵥ vec (l 2) = 0 ∧
      vec (p 5) ⬝ᵥ vec (l 2) = 0)
    (hafg : vec (p 0) ⬝ᵥ vec (l 3) = 0 ∧ vec (p 5) ⬝ᵥ vec (l 3) = 0 ∧
      vec (p 6) ⬝ᵥ vec (l 3) = 0)
    (hbeg : vec (p 1) ⬝ᵥ vec (l 4) = 0 ∧ vec (p 4) ⬝ᵥ vec (l 4) = 0 ∧
      vec (p 6) ⬝ᵥ vec (l 4) = 0)
    (hcdg : vec (p 2) ⬝ᵥ vec (l 5) = 0 ∧ vec (p 3) ⬝ᵥ vec (l 5) = 0 ∧
      vec (p 6) ⬝ᵥ vec (l 5) = 0)
    : vec (p 3) ⬝ᵥ (vec (p 4) ⨯₃ vec (p 5)) = 0 := by
  obtain ⟨s, hs, hs'⟩ := diagonal_eq_nonzero_smul
    (hp.ne (by decide : (0 : Fin 7) ≠ 1))
    (hp.ne (by decide : (2 : Fin 7) ≠ 6))
    (hl.ne (by decide : (0 : Fin 8) ≠ 5))
    habd.1 habd.2.1 habd.2.2 hcdg.1 hcdg.2.2 hcdg.2.1
  obtain ⟨t, ht, ht'⟩ := diagonal_eq_nonzero_smul
    (hp.ne (by decide : (0 : Fin 7) ≠ 2))
    (hp.ne (by decide : (1 : Fin 7) ≠ 6))
    (hl.ne (by decide : (1 : Fin 8) ≠ 4))
    hace.1 hace.2.1 hace.2.2 hbeg.1 hbeg.2.2 hbeg.2.1
  obtain ⟨r, hr, hr'⟩ := diagonal_eq_nonzero_smul
    (hp.ne (by decide : (1 : Fin 7) ≠ 2))
    (hp.ne (by decide : (0 : Fin 7) ≠ 6))
    (hl.ne (by decide : (2 : Fin 8) ≠ 3))
    hbcf.1 hbcf.2.1 hbcf.2.2 hafg.1 hafg.2.2 hafg.2.1
  have h := diagonal_identity (vec (p 0)) (vec (p 1)) (vec (p 2)) (vec (p 6))
  rw [hs', ht', hr'] at h
  simpa [CharTwo.two_eq_zero, map_smul, LinearMap.smul_apply, smul_dotProduct,
    dotProduct_smul, smul_smul, hs, ht, hr] using h

/-- Seven distinct points and eight distinct line representatives cannot
have the incidences `abd, ace, bcf, afg, beg, cdg, de, df` in characteristic
two.  No nonincidences and no separation between the two shores are assumed. -/
lemma no_fano_configuration [CharP K 2]
    (p : Fin 7 → Point K) (l : Fin 8 → Point K)
    (hp : Function.Injective p) (hl : Function.Injective l)
    (habd : vec (p 0) ⬝ᵥ vec (l 0) = 0 ∧ vec (p 1) ⬝ᵥ vec (l 0) = 0 ∧
      vec (p 3) ⬝ᵥ vec (l 0) = 0)
    (hace : vec (p 0) ⬝ᵥ vec (l 1) = 0 ∧ vec (p 2) ⬝ᵥ vec (l 1) = 0 ∧
      vec (p 4) ⬝ᵥ vec (l 1) = 0)
    (hbcf : vec (p 1) ⬝ᵥ vec (l 2) = 0 ∧ vec (p 2) ⬝ᵥ vec (l 2) = 0 ∧
      vec (p 5) ⬝ᵥ vec (l 2) = 0)
    (hafg : vec (p 0) ⬝ᵥ vec (l 3) = 0 ∧ vec (p 5) ⬝ᵥ vec (l 3) = 0 ∧
      vec (p 6) ⬝ᵥ vec (l 3) = 0)
    (hbeg : vec (p 1) ⬝ᵥ vec (l 4) = 0 ∧ vec (p 4) ⬝ᵥ vec (l 4) = 0 ∧
      vec (p 6) ⬝ᵥ vec (l 4) = 0)
    (hcdg : vec (p 2) ⬝ᵥ vec (l 5) = 0 ∧ vec (p 3) ⬝ᵥ vec (l 5) = 0 ∧
      vec (p 6) ⬝ᵥ vec (l 5) = 0)
    (hde : vec (p 3) ⬝ᵥ vec (l 6) = 0 ∧ vec (p 4) ⬝ᵥ vec (l 6) = 0)
    (hdf : vec (p 3) ⬝ᵥ vec (l 7) = 0 ∧ vec (p 5) ⬝ᵥ vec (l 7) = 0) : False := by
  have hcol := fano_diagonals_collinear p l hp hl habd hace hbcf hafg hbeg hcdg
  have hfl := orthogonal_of_triple_eq_zero
    (hp.ne (by decide : (3 : Fin 7) ≠ 4)) hde.1 hde.2 hcol
  have heq : l 6 = l 7 := common_orthogonal_unique
    (hp.ne (by decide : (3 : Fin 7) ≠ 5)) hde.1 hfl hdf.1 hdf.2
  exact (by decide : (6 : Fin 8) ≠ 7) (hl heq)

end BinaryPolarity
