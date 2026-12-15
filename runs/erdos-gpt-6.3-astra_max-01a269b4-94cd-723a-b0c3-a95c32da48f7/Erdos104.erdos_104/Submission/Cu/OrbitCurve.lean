import Submission.Cu.OrbitPair

/-! The irreducible equation of the center.  At a generic point it generates all
relations, by Gauss's lemma over the field of the first coordinate. -/
noncomputable section
namespace Erdos104.Cu.Orbit
open Polynomial Polynomial.Bivariate
open scoped IntermediateField.algebraAdjoinAdjoin

variable {K : Type} [Field K] {k : Subfield K} {a b p : Pt K} {x y z w : K}
variable {F G : k[X][Y]}

private theorem adjoin_eq (k : Subfield K) (x : K) :
    (IntermediateField.adjoin k {x}).toSubfield = Adj k {x} := by
  have h : Set.range (algebraMap k K) = k := by
    ext z
    exact ⟨by rintro ⟨t, rfl⟩; exact t.2, fun hz ↦ ⟨⟨z, hz⟩, rfl⟩⟩
  rw [IntermediateField.adjoin_toSubfield, h]

private theorem ev_adj (hx : Transcendental k x) (F : k[X][Y]) :
    aeval y (Transcendental.algEquivAdjoin hx F) = ev k x y F := by
  change _ = aevalAeval x y F
  induction F using Polynomial.induction_on' with
  | add _ _ h g => rw [map_add, map_add, map_add, h, g]
  | monomial n r => simp [← C_mul_X_pow_eq_monomial, Transcendental.algEquivAdjoin]

private theorem adj_degree (hx : Transcendental k x) (F : k[X][Y]) :
    (Transcendental.algEquivAdjoin hx F).natDegree = F.natDegree :=
  natDegree_map_eq_of_injective (f := (algEquivOfTranscendental k x hx).toRingEquiv.toRingHom)
    (algEquivOfTranscendental k x hx).injective _

theorem equation (hx : ¬ Alg k x) (hy : Alg (Adj k {x}) y) :
    ∃ F : k[X][Y], Irreducible F ∧ ev k x y F = 0 := by
  rw [← adjoin_eq] at hy
  change IsAlgebraic (IntermediateField.adjoin k {x}) y at hy
  obtain ⟨P, hP, hr⟩ := IntermediateField.isAlgebraic_adjoin_iff.mp hy
  obtain ⟨G, rfl⟩ := (Transcendental.algEquivAdjoin hx).surjective P
  rw [ev_adj hx] at hr
  have hG : G ≠ 0 := by intro h; rw [h, map_zero] at hP; contradiction
  clear hP
  induction G using WfDvdMonoid.induction_on_irreducible with
  | zero => contradiction
  | unit u hu => exact ((hu.map (ev k x y)).ne_zero hr).elim
  | mul g f hg hf ih =>
    rw [map_mul, mul_eq_zero] at hr
    exact hr.elim (fun h ↦ ⟨f, hf, h⟩) (fun h ↦ ih h hg)

theorem deg_pos (hF : F ≠ 0) (hx : ¬ Alg k x) (hr : ev k x y F = 0) : 0 < F.natDegree := by
  by_contra! h
  have he := eq_C_of_natDegree_le_zero h
  rw [he] at hr
  change aevalAeval x y (C (F.coeff 0)) = 0 at hr
  rw [aevalAeval_C] at hr
  have hn : F.coeff 0 ≠ 0 := fun h ↦ hF (he.trans (by rw [h, map_zero]))
  exact hx ⟨_, hn, hr⟩

theorem ev_iff (hF : Irreducible F) (hx : ¬ Alg k x) (hr : ev k x y F = 0) (G : k[X][Y]) :
    ev k x y G = 0 ↔ F ∣ G := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · let A := Algebra.adjoin k {x}
    let L := IntermediateField.adjoin k {x}
    have := Transcendental.uniqueFactorizationMonoid_adjoin k hx
    let e := Transcendental.algEquivAdjoin hx
    have hI : Irreducible (e F) := hF.map e
    have hP := hI.isPrimitive ((adj_degree hx F).symm ▸ (deg_pos hF.ne_zero hx hr).ne')
    have hL := (hP.irreducible_iff_irreducible_map_fraction_map (K := L)).mp hI
    have hY : aeval y ((e F).map (algebraMap A L)) = 0 := by
      rw [aeval_map_algebraMap, ev_adj hx, hr]
    have hG : aeval y ((e G).map (algebraMap A L)) = 0 := by
      rw [aeval_map_algebraMap, ev_adj hx, h]
    have hA : IsAlgebraic L y := ⟨_, hL.ne_zero, hY⟩
    have hd := (minpoly.irreducible hA.isIntegral).dvd_symm hL (minpoly.dvd L y hY)
    exact (map_dvd_iff e).mp (hP.dvd_of_fraction_map_dvd_fraction_map
      (hd.trans (minpoly.dvd L y hG)))
  · rintro ⟨q, rfl⟩
    rw [map_mul, hr, zero_mul]

theorem same_rel (hF : Irreducible F) (hx : ¬ Alg k x) (hr : ev k x y F = 0)
    (hz : ¬ Alg k z) (hs : ev k z w F = 0) (G : k[X][Y]) :
    ev k x y G = 0 ↔ ev k z w G = 0 :=
  (ev_iff hF hx hr G).trans (ev_iff hF hz hs G).symm

private theorem ev_map (e : K →+* K) (f : k →+* k) (h : ∀ r, (f r : K) = e r) (P : k[X][Y]) :
    ev k (e x) (e y) (P.map (mapRingHom f)) = e (ev k x y P) := by
  rw [ev_eval₂, ev_eval₂, eval₂_map, hom_eval₂]
  have he : (aeval (e x)).toRingHom.comp (mapRingHom f) = e.comp (aeval (R := k) x).toRingHom := by
    ext r
    · change aeval (e x) ((C r).map f) = e (aeval x (C r))
      rw [Polynomial.map_C, aeval_C, aeval_C]
      exact h r
    · change aeval (e x) (X.map f) = e (aeval x X)
      rw [Polynomial.map_X, aeval_X, aeval_X]
  rw [he]

/-- A setwise symmetry suffices: the equation can be twisted by an automorphism of k. -/
theorem equal_degrees (ha : Arc k a) (hF : Irreducible F) (hr : ev k a.1 a.2 F = 0) :
    (swap F).natDegree = F.natDegree := by
  obtain ⟨e, he, h₁, h₂⟩ := ha.symm
  let f := e.restrict k k fun z ↦ (he z).symm
  let G := mapEquiv (mapEquiv f) (swap F)
  have hG : Irreducible G := (hF.map swap).map (mapEquiv (mapEquiv f))
  have hg : ev k a.1 a.2 G = 0 := by
    have h := ev_map (x := a.2) (y := a.1) e.toRingHom f.toRingHom (fun _ ↦ rfl) (swap F)
    rw [ev_swap, hr, map_zero] at h
    change ev k (e a.2) (e a.1) G = 0 at h
    rwa [h₁, h₂] at h
  have hd := (ev_iff hF ha.fst hr G).mp hg
  have hdeg : G.natDegree = (swap F).natDegree :=
    natDegree_map_eq_of_injective (f := (mapEquiv f).toRingHom) (mapEquiv f).injective _
  rw [← hdeg]
  exact le_antisymm (natDegree_le_of_dvd (hF.dvd_symm hG hd) hF.ne_zero)
    (natDegree_le_of_dvd hd hG.ne_zero)

variable [CharZero K]

/-- The circle cannot meet the curve at a point algebraic over k. Using the
swapped equation if necessary, both coordinates are therefore generic. -/
theorem fst_generic (hp : plane k p) (ha : Arc k a) (hF : Irreducible F)
    (hr : ev k a.1 a.2 F = 0) (hi : onC b p) (hs : ev k b.1 b.2 F = 0) : ¬ Alg k b.1 := by
  rcases one_generic hp hi with hx | hy
  · exact hx
  have ha' : ev k a.2 a.1 (swap F) = 0 := by rw [ev_swap, hr]
  have hb' : ev k b.2 b.1 (swap F) = 0 := by rw [ev_swap, hs]
  rintro ⟨P, hn, hP⟩
  apply ha.fst
  refine ⟨P, hn, ?_⟩
  have h := same_rel (hF.map swap) ha.snd ha' hy hb' (swap (C P))
  rw [ev_swap, ev_swap] at h
  change aevalAeval a.1 a.2 (C P) = 0 ↔ aevalAeval b.1 b.2 (C P) = 0 at h
  rw [aevalAeval_C, aevalAeval_C] at h
  exact h.mpr hP

theorem fiber_deriv (hF : Irreducible F) (hx : ¬ Alg k x) (hr : ev k x y F = 0) :
    eval y (derivative (fiber x F)) ≠ 0 := by
  have hd := (deg_pos hF.ne_zero hx hr).ne'
  rw [fiber, derivative_map]
  intro h
  have h' : ev k x y (derivative F) = 0 := by rw [ev_eval]; exact h
  exact (natDegree_derivative_lt hd).not_ge
    (natDegree_le_of_dvd ((ev_iff hF hx hr _).mp h') (derivative_ne_zero.mpr hd))

end Erdos104.Cu.Orbit
