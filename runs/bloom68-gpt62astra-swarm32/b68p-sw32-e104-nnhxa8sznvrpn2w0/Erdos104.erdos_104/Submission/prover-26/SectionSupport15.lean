import Submission.SectionAt15
/-! Matching genuine unary supports via vertical projections, including real bidegree symmetry. -/
open Polynomial Polynomial.Bivariate IntermediateField
open scoped Polynomial.Bivariate
namespace Erdos104.Section
noncomputable section
variable {k E : Type*} [Field k] [Field E] [Algebra k E]

private abbrev evx (z : E) := (aeval (R:=k) (AdjoinSimple.gen k z)).toRingHom
private def ev (z w : E) := eval₂RingHom (eval₂RingHom (algebraMap k E) z) w
private lemma evx_compat (z : E) : (algebraMap k⟮z⟯ E).comp (evx (k:=k) z) = (aeval z).toRingHom := by
  ext <;> simp [evx]
private lemma evx_rat {z : E} (hz : Transcendental k z) : evx z =
    (RatFunc.algEquivOfTranscendental z hz).toRingHom.comp (algebraMap k[X] (RatFunc k)) :=
  RingHom.ext (fun p => (RatFunc.algEquivOfTranscendental_algebraMap z hz p).symm)

/-- Specialization at a generic first coordinate does not lower vertical degree. -/
lemma degree_specialize {z : E} (hz : Transcendental k z) (p : k[X][Y]) : (p.map (evx z)).natDegree = p.natDegree := by
  rw [evx_rat hz,natDegree_map_eq_of_injective ((RatFunc.algEquivOfTranscendental z hz).injective.comp
    (IsFractionRing.injective k[X] (RatFunc k)))]

lemma outer_degree_ne_zero {p : k[X][Y]} (hp : p ≠ 0) {z w : E} (hz : Transcendental k z)
    (h : curveVal (algebraMap k E) z w p = 0) : p.natDegree ≠ 0 := by
  intro h0
  obtain ⟨q,rfl⟩ := natDegree_eq_zero.mp h0
  rw [curveVal,eval₂_C] at h
  exact hp (by rw [show q=0 from (transcendental_iff_injective.mp hz) (h.trans (map_zero _).symm),C_0])

private lemma irreducible_specialize {p : k[X][Y]} (hp : Irreducible p) (hn : p.natDegree ≠ 0)
    {z : E} (hz : Transcendental k z) : Irreducible (p.map (evx z)) := by
  let e := (RatFunc.algEquivOfTranscendental z hz).toRingEquiv
  have hi : Irreducible (p.map (algebraMap k[X] (RatFunc k))) :=
    ((hp.isPrimitive hn).irreducible_iff_irreducible_map_fraction_map).mp hp
  rw [evx_rat hz,←Polynomial.map_map]; exact (MulEquiv.irreducible_iff (mapEquiv e)).mpr hi
private lemma aeval_specialize (z w : E) (p : k[X][Y]) :
    aeval w (p.map (evx z)) = curveVal (algebraMap k E) z w p := by
  rw [aeval_def,eval₂_map,evx_compat]; rfl

/-- Recover the degree over the actual simple rational-function field. -/
theorem minpoly_degree_snd {p : k[X][Y]} (hp : Irreducible p) {z w : E} (hz : Transcendental k z)
    (h : curveVal (algebraMap k E) z w p = 0) : (minpoly k⟮z⟯ w).natDegree = p.natDegree := by
  have hi := irreducible_specialize hp (outer_degree_ne_zero hp.ne_zero hz h) hz
  have H := minpoly.eq_of_irreducible hi ((aeval_specialize z w p).trans h)
  rw [←H,natDegree_mul_C (inv_ne_zero (leadingCoeff_ne_zero.mpr hi.ne_zero)),degree_specialize hz]

/-- On a vertically generic point of an irreducible support, every other vanishing
polynomial is a multiple of the support. -/
theorem support_dvd {p q : k[X][Y]} (hp : Irreducible p) {z w : E} (hz : Transcendental k z)
    (h : curveVal (algebraMap k E) z w p = 0) (h' : curveVal (algebraMap k E) z w q = 0) : p ∣ q := by
  have hn := outer_degree_ne_zero hp.ne_zero hz h
  have hi := irreducible_specialize hp hn hz
  have H := minpoly.eq_of_irreducible hi ((aeval_specialize z w p).trans h)
  have hh := minpoly.dvd k⟮z⟯ w ((aeval_specialize z w q).trans h')
  have ht : p.map (evx z) ∣ q.map (evx z) := (show p.map (evx z) ∣ minpoly k⟮z⟯ w by rw [←H]; exact dvd_mul_right ..).trans hh
  rw [evx_rat hz,←Polynomial.map_map,←Polynomial.map_map, Polynomial.map_dvd_map'] at ht
  exact (hp.isPrimitive hn).dvd_of_fraction_map_dvd_fraction_map ht

lemma support_associated {p q : k[X][Y]} (hp : Irreducible p) (hq : Irreducible q) {z w : E} (hz : Transcendental k z)
    (h : curveVal (algebraMap k E) z w p = 0) (h' : curveVal (algebraMap k E) z w q = 0) : Associated p q :=
  hp.associated_of_dvd hq (support_dvd hp hz h h')

lemma associated_fiber {p q : k[X][Y]} (h : Associated p q) (u v : E) : fiber u v p = fiber u v q := by
  ext ⟨z,w⟩
  change (_ ∧ ev z w p = 0) ↔ (_ ∧ ev z w q = 0)
  exact and_congr_right' (Associated.eq_zero_iff ((h.map (ev z w))))

/-- If conjugating the base and point fields exchanges split primary coordinates,
the irreducible support through that generic point has equal horizontal and vertical degrees. -/
theorem real_bidegree {p : k[X][Y]} (hp : Irreducible p) {z w : E} (hz : Transcendental k z)
    (h : curveVal (algebraMap k E) z w p = 0) (c : k ≃+* k) (τ : E ≃+* E)
    (hC : τ.toRingHom.comp (algebraMap k E) = (algebraMap k E).comp c.toRingHom)
    (hzw : τ z = w) (hwz : τ w = z) : p.natDegree = (swap p).natDegree := by
  let f := c.toRingHom
  let q := swap (p.map (mapRingHom f))
  have he : (ev (k:=k) z w).comp (swap.toRingHom.comp (mapRingHom (mapRingHom f))) = τ.toRingHom.comp (ev z w) := by
    ext i <;> simp [ev,swap_X,swap_Y,swap_C_C,f,hzw,hwz]
    exact (DFunLike.congr_fun hC i).symm
  have hq : curveVal (algebraMap k E) z w q = 0 :=
    (DFunLike.congr_fun he p).trans (by change τ (ev z w p) = 0; change ev z w p = 0 at h; rw [h,map_zero])
  have hi : Irreducible q := (MulEquiv.irreducible_iff swap).mpr ((MulEquiv.irreducible_iff (mapEquiv (mapEquiv c))).mpr hp)
  have ha := support_associated hp hi hz h hq
  exact ((natDegree_le_of_dvd ha.dvd hi.ne_zero).antisymm (natDegree_le_of_dvd ha.dvd' hp.ne_zero)).trans
    (natDegree_swap_map p f c.injective)

end
end Erdos104.Section
