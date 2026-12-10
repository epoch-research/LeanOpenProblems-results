import Submission.LineBranch20

/-!
# A uniform first-hub bound from a plane common factor

Flatten the plane polynomial using the swap `(x,y) ↦ (y,x)` before the
`finSuccEquiv`. This way the polynomial variable over `ℂ(X)` is the second
abscissa. We only need an irreducible divisor of the flattened `g`: the input
`g` itself need not be irreducible. In particular no primitivity argument,
Gauss transfer, real point, or smoothness assumption is required.
-/

noncomputable section
namespace Erdos104.LineWord20
open Polynomial

private def coeffMap : MvPolynomial (Fin 1) ℂ →+* K :=
  (algebraMap ℂ[X] K).comp (MvPolynomial.uniqueAlgEquiv ℂ (Fin 1)).toRingEquiv.toRingHom

private lemma coeffMap_injective : Function.Injective coeffMap :=
  (IsFractionRing.injective ℂ[X] K).comp (MvPolynomial.uniqueAlgEquiv ℂ (Fin 1)).injective

/-- Flattened curve over the field of the first abscissa. -/
def flat : Plane →+* K[X] :=
  (mapRingHom coeffMap).comp ((MvPolynomial.finSuccEquiv ℂ 1).toRingEquiv.toRingHom.comp
    (MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1)).toRingHom)

theorem natDegree_flat (g : Plane) : (flat g).natDegree = g.degreeOf 1 := by
  change (((MvPolynomial.finSuccEquiv ℂ 1) (MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) g)).map
    coeffMap).natDegree = _
  rw [natDegree_map_eq_of_injective coeffMap_injective, MvPolynomial.natDegree_finSuccEquiv]
  simpa only [Equiv.swap_apply_right] using
    (MvPolynomial.degreeOf_rename_of_injective (p := g) (Equiv.swap (0 : Fin 2) 1).injective 1)

private lemma flat_C (z : ℂ) : flat (MvPolynomial.C z) = C (RatFunc.C z) := by
  simp [flat, coeffMap, MvPolynomial.finSuccEquiv_apply, MvPolynomial.uniqueAlgEquiv_apply]

private lemma flat_X0 : flat (MvPolynomial.X 0) = C RatFunc.X := by
  change map coeffMap ((MvPolynomial.finSuccEquiv ℂ 1)
    (MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (MvPolynomial.X 0))) = _
  rw [MvPolynomial.rename_X, Equiv.swap_apply_left]
  change map coeffMap ((MvPolynomial.finSuccEquiv ℂ 1) (MvPolynomial.X (0 : Fin 1).succ)) = _
  rw [MvPolynomial.finSuccEquiv_X_succ, map_C]
  simp [coeffMap, MvPolynomial.uniqueAlgEquiv_apply]

private lemma flat_X1 : flat (MvPolynomial.X 1) = X := by
  simp [flat, MvPolynomial.finSuccEquiv_apply]

theorem aeval_flat {E : Type*} [Field E] [Algebra K E] (y : E) (g : Plane) :
    aeval y (flat g) = fieldEval E y g := by
  have he : (aeval y : K[X] →ₐ[K] E).toRingHom.comp flat = fieldEval E y := by
    apply MvPolynomial.ringHom_ext
    · intro a; simp [flat_C, fieldEval]
    · intro i; fin_cases i <;> simp [flat_X0, flat_X1, fieldEval]
  exact DFunLike.congr_fun he g

lemma natDegree_flat_H_le (c d : ℂ) : (flat (H c d)).natDegree ≤ 4 := by
  rw [H, map_word, flat_C, flat_C, flat_C, flat_C, flat_X0, flat_X1]
  unfold word elim num quad; compute_degree

/-- A finite set of first hubs admitting a shared nonvertical divisor.
Even if `g` is reducible, one irreducible factor of `flat g` works for every
word. The adjoining field is built before choosing any of the second hubs. -/
theorem card_firsts_le (F : Finset ℂ) (g : Plane) (hgy : 0 < g.degreeOf 1)
    (hw : ∀ c ∈ F, c.im ≠ 0 ∧ ∃ d : ℂ, d.im ≠ 0 ∧ c.re ≠ d.re ∧ g ∣ H c d) :
    F.card ≤ 4 * g.degreeOf 1 := by
  have hflat : 0 < (flat g).natDegree := (natDegree_flat g).symm ▸ hgy
  obtain ⟨p, hp, hpg⟩ := exists_irreducible_of_natDegree_pos hflat
  let : Fact (Irreducible p) := ⟨hp⟩
  let : FiniteDimensional K (AdjoinRoot p) := (AdjoinRoot.powerBasis hp.ne_zero).finite
  have hc := card_firsts_field (AdjoinRoot p) F (AdjoinRoot.root p) <| by
    intro c hc
    obtain ⟨hn, d, hd, hcd, hdvd⟩ := hw c hc
    refine ⟨hn, d, hd, hcd, ?_⟩
    rw [← aeval_flat, AdjoinRoot.aeval_eq, AdjoinRoot.mk_eq_zero]
    exact hpg.trans (map_dvd flat hdvd)
  rw [(AdjoinRoot.powerBasis hp.ne_zero).finrank, AdjoinRoot.powerBasis_dim] at hc
  have hn : flat g ≠ 0 := by intro h; simp [h] at hflat
  exact hc.trans (Nat.mul_le_mul_left _ ((natDegree_le_of_dvd hpg hn).trans_eq (natDegree_flat g)))

lemma totalDegree_le_of_dvd_H {c d : ℂ} {g : Plane} (hc : c.im ≠ 0) (hd : d.im ≠ 0)
    (hg : g ∣ H c d) : g.totalDegree ≤ 8 :=
  (MvPolynomial.totalDegree_le_of_dvd_of_isDomain hg (H_ne_zero hc hd)).trans (totalDegree_H_le ..)

lemma degreeOf_le_of_dvd_H {c d : ℂ} {g : Plane} (hc : c.im ≠ 0) (hd : d.im ≠ 0)
    (hg : g ∣ H c d) : g.degreeOf 1 ≤ 4 := by
  have hH := H_ne_zero hc hd
  obtain ⟨q, e⟩ := hg
  have hn : g * q ≠ 0 := e ▸ hH
  have hb := natDegree_flat_H_le c d
  rw [natDegree_flat, e, MvPolynomial.degreeOf_mul_eq (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn)] at hb
  omega

/-- Each complex vertical line has a witness where `H` does not vanish. -/
lemma exists_second_eval_ne {c d : ℂ} (hc : c.im ≠ 0) (hd : d.im ≠ 0) (x : ℂ) :
    ∃ y : ℂ, MvPolynomial.eval ![x,y] (H c d) ≠ 0 := by
  by_cases hA : quad (c.re : ℂ) ((c.im : ℂ)^2) x = 0
  · refine ⟨d.re, ?_⟩
    rw [eval_H, word, hA]
    norm_num [elim, num, quad, hc, hd]
  · refine ⟨d, ?_⟩
    rw [eval_H, word, quad_self]
    norm_num [elim, num, hA, hd]

/-- In fact every nonunit divisor is nonvertical. Its complex zero locus is
nonempty, while a vertical divisor would force an entire vertical line of
zeros of `H`. -/
theorem degreeOf_pos_of_dvd_H {c d : ℂ} {g : Plane} (hc : c.im ≠ 0) (hd : d.im ≠ 0)
    (hnu : ¬ IsUnit g) (hg : g ∣ H c d) : 0 < g.degreeOf 1 := by
  classical
  by_contra hy
  have hn : (1 : Fin 2) ∉ g.vars := fun hm =>
    MvPolynomial.mem_vars_iff_degreeOf_ne_zero.mp hm (Nat.eq_zero_of_not_pos hy)
  obtain ⟨I, hI, hle⟩ := Ideal.exists_le_maximal (Ideal.span {g}) (hnu ∘ Ideal.span_singleton_eq_top.mp)
  obtain ⟨p, hp⟩ := MvPolynomial.eq_vanishingIdeal_singleton_of_isMaximal ℂ hI
  have hmem := hle (Ideal.subset_span (Set.mem_singleton g))
  rw [hp, MvPolynomial.mem_vanishingIdeal_singleton_iff] at hmem
  obtain ⟨y, hne⟩ := exists_second_eval_ne hc hd (p 0)
  have hzero : MvPolynomial.eval ![p 0,y] g = MvPolynomial.eval p g := by
    apply MvPolynomial.hom_congr_vars (by ext a; simp) _ rfl
    intro i hi _
    fin_cases i
    · simp
    · exact (hn hi).elim
  obtain ⟨q, e⟩ := hg
  apply hne
  rw [e, map_mul, hzero, (show MvPolynomial.eval p g = 0 from hmem), zero_mul]

/-- Absolute bound, with no need to prove irreducibility, nonverticality,
richness of real hits, or a degree hypothesis for the common nonunit. -/
theorem card_firsts_le_sixteen (F : Finset ℂ) (g : Plane) (hnu : ¬ IsUnit g)
    (hw : ∀ c ∈ F, c.im ≠ 0 ∧ ∃ d : ℂ, d.im ≠ 0 ∧ c.re ≠ d.re ∧ g ∣ H c d) :
    F.card ≤ 16 := by
  rcases F.eq_empty_or_nonempty with hF | ⟨c, hc⟩
  · simp [hF]
  obtain ⟨h₁, d, h₂, _, hdvd⟩ := hw c hc
  exact (card_firsts_le F g (degreeOf_pos_of_dvd_H h₁ h₂ hnu hdvd) hw).trans
    (Nat.mul_le_mul_left 4 (degreeOf_le_of_dvd_H h₁ h₂ hdvd))

/-- Swapping both axes and both hubs preserves the eliminant itself, not just
its real zero set. This allows the first-hub bound to be applied at the other
end with the correspondingly swapped common factor. -/
theorem swap_H (c d : ℂ) :
    MvPolynomial.renameEquiv ℂ (Equiv.swap (0 : Fin 2) 1) (H c d) = H d c := by
  let f := (MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (R := ℂ)).toRingHom
  change f (H c d) = H d c
  rw [H, map_word]
  simp only [f, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.rename_C,
    MvPolynomial.rename_X, Equiv.swap_apply_left, Equiv.swap_apply_right, H, word, elim]
  ring

end Erdos104.LineWord20
