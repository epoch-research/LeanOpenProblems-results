import Submission.SectionHall19
import Submission.SectionTrace19

/-! # Joining the all-lifts orbit fork to the generic-section obstruction

The three `RatFunc k`-places corresponding to the actual primaries in an algebraic
incidence surface are separate: the embeddings of `RatFunc.X` are three different
coordinates. `SlotBridge.of_embeddings` realizes both the generic one-coordinate view
and the original surface view of each unary field, without identifying the projections.
-/
namespace Erdos104.SectionJoin19
open Polynomial SectionHall19 SectionTrace19

variable {k Ω L : Type*} [Field k] [Field Ω] [Algebra (RatFunc k) Ω] [Field L] [Algebra k L]

noncomputable def genericPoly (f : k[X][X]) : (RatFunc k)[X] :=
  f.map (algebraMap k[X] (RatFunc k))

/-- Over the generic scalar `t`, a nonvertical absolutely irreducible support has its
original ordinate degree, and is a unit multiple of the actual minimal polynomial. -/
theorem minpoly_degree {f : k[X][X]} (hir : Irreducible f) (hd : f.natDegree ≠ 0)
    {w : Ω} (hw : aeval w (genericPoly f) = 0) : (minpoly (RatFunc k) w).natDegree = f.natDegree := by
  have hi : Irreducible (genericPoly f) := (hir.isPrimitive hd).irreducible_iff_irreducible_map_fraction_map.mp hir
  rw [← minpoly.eq_of_irreducible hi hw, natDegree_mul_C (inv_ne_zero (leadingCoeff_ne_zero.mpr hi.ne_zero))]
  exact natDegree_map_eq_of_injective (IsFractionRing.injective k[X] (RatFunc k)) f

/-- Equality of residue minimal polynomials means the irreducible plane supports agree
up to associates, not merely at a single shared value. This direction gives divisibility. -/
theorem support_dvd {f g : k[X][X]} (hir : Irreducible f) (hd : f.natDegree ≠ 0)
    {v w : Ω} (hv : aeval v (genericPoly f) = 0) (hw : aeval w (genericPoly g) = 0)
    (h : minpoly (RatFunc k) v = minpoly (RatFunc k) w) : f ∣ g := by
  have hi : Irreducible (genericPoly f) := (hir.isPrimitive hd).irreducible_iff_irreducible_map_fraction_map.mp hir
  apply (hir.isPrimitive hd).dvd_of_fraction_map_dvd_fraction_map (K:=RatFunc k)
  change genericPoly f ∣ genericPoly g
  apply dvd_trans (b := minpoly (RatFunc k) v)
  · rw [← minpoly.eq_of_irreducible hi hv]; exact dvd_mul_right ..
  · rw [h]; exact minpoly.dvd _ _ hw

/-- The `Ω`-fiber and the actual `L`-slot are faithful realizations of the same unary
field over its own first coordinate. Two consequences are used: predicates on the
primary, and polynomial expressions for its differential coefficient. -/
structure SlotBridge (k : Type*) [Field k] (Ω : Type*) [Field Ω] [Algebra (RatFunc k) Ω]
    {L : Type*} [Field L] [Algebra k L] (z w a : L) (w₀ a₀ : Ω) where
  param : RatFunc k →ₐ[k] L
  param_X : param RatFunc.X = z
  root : ∀ F : k[X][X], F.eval₂ (aeval z).toRingHom w = 0 → aeval w₀ (genericPoly F) = 0
  coeff : ∀ P : (RatFunc k)[X], a₀ = aeval w₀ P → a = P.eval₂ param.toRingHom w

section Embed
variable {T : Type*} [Field T] [Algebra k T] [Algebra (RatFunc k) T] [IsScalarTower k (RatFunc k) T]

/-- Construct the bridge by injecivity, given the two field embeddings. This requires
no choice of an identification of the whole surface with a specialized one-curve field. -/
noncomputable def SlotBridge.of_embeddings (φ : T →ₐ[k] L) (ε : T →ₐ[RatFunc k] Ω) (w a : T) :
    SlotBridge k Ω (φ (algebraMap (RatFunc k) T RatFunc.X)) (φ w) (φ a) (ε w) (ε a) := by
  let ψ := φ.comp (IsScalarTower.toAlgHom k (RatFunc k) T)
  refine { param:=ψ, param_X:=rfl, root:=?_, coeff:=?_ }
  · intro F h
    have hh : (ψ.toRingHom.comp (algebraMap k[X] (RatFunc k))) = (aeval (ψ RatFunc.X)).toRingHom := by
      apply RingHom.ext; intro p
      change ψ (algebraMap k[X] (RatFunc k) p) = aeval (ψ RatFunc.X) p
      rw [aeval_algHom_apply,RatFunc.aeval_X_left_eq_algebraMap]
    have hw : φ (aeval w (genericPoly F)) = 0 := by
      change φ.toRingHom ((genericPoly F).eval₂ (algebraMap (RatFunc k) T) w) = 0
      rw [hom_eval₂]
      change (genericPoly F).eval₂ ψ.toRingHom (φ w) = 0
      rw [genericPoly, eval₂_map,hh]; exact h
    rw [aeval_algHom_apply,(map_eq_zero_iff _ φ.injective).mp hw,map_zero]
  · intro P h
    have ha : a = aeval w P := ε.injective (h.trans (aeval_algHom_apply ε w P))
    rw [ha]; change φ.toRingHom (P.eval₂ (algebraMap (RatFunc k) T) w) = _
    rw [hom_eval₂]; rfl

end Embed

variable {K : Type*} [Field K] [Algebra k K] [Algebra K L] [IsScalarTower k K L]

/-- A polynomial certificate for the generic unit section. The symmetric-bidegree
size is used only through the displayed equality; support coefficients are arbitrary. -/
structure SectionCert (u v : K) (Γ : k[X][X]) (L : Type*) [Field L] [Algebra K L] [Algebra k L] where
  poly : K[X]
  irred : Irreducible poly
  degree_eq : poly.natDegree = 2 * Γ.natDegree
  fiber_iff : ∀ x : L, aeval x poly=0 ↔ x≠algebraMap K L u ∧ Γ.eval₂ (aeval x).toRingHom (second u v x) = 0

omit [Algebra k K] [IsScalarTower k K L] in
theorem SectionCert.supports {u v : K} {Γ : k[X][X]} (s : SectionCert u v Γ L) : Supports u v Γ s.poly L :=
  fun x h => (s.fiber_iff x).mp (mem_fiber.mp h).2

/-- The generic proper circle-section conclusion of the all-lifts differential argument.
The hypotheses apply to three separate unary covers of the primary supports, via
`SlotBridge.of_embeddings`. The section certificates can come from the cleared
irreducible section polynomial of the actual support over the generic center field. -/
theorem no_pair_rule [IsAlgClosed Ω] [Algebra.IsAlgebraic (RatFunc k) Ω] [CharZero k]
    [Normal K L] [IsAlgClosed L] [CharZero K] [CharZero L]
    {u v : K} (hgen : AlgebraicIndependent k ![algebraMap K L u,algebraMap K L v])
    {z w a : Fin 3 → L} (hz : Function.Injective z) (hunit : ∀ i, (z i-algebraMap K L u)*(w i-algebraMap K L v)=1)
    (Γ : Fin 3 → k[X][X]) (hir : ∀ i, Irreducible (Γ i)) (hd : ∀ i, (Γ i).natDegree ≠ 0)
    (hroot : ∀ i, (Γ i).eval₂ (aeval (z i)).toRingHom (w i) = 0) (Q : ∀ i, SectionCert u v (Γ i) L)
    {w₀ a₀ : Fin 3 → Ω} (b : ∀ i, SlotBridge k Ω (z i) (w i) (a i) (w₀ i) (a₀ i))
    (ha : ∀ i, a i ≠ 0) (ha₀ : ∀ i, a₀ i ≠ 0) (hrel : ∀ D : Derivation k L L, ∑ i, a i * D (z i) = 0) :
    ¬ PairRule (RatFunc k) w₀ a₀ := by
  intro hpair
  classical
  have : IsAlgClosure (RatFunc k) Ω := ⟨inferInstance, inferInstance⟩
  have genroot i := (b i).root _ (hroot i)
  have deg i : (minpoly (RatFunc k) (w₀ i)).natDegree = (Γ i).natDegree := minpoly_degree (hir i) (hd i) (genroot i)
  have hone i : w i = second u v (z i) := section_eq_second (hunit i)
  have unc i (P : (RatFunc k)[X]) (h : a₀ i = aeval (w₀ i) P) : unaryCoeff P u v (z i) = a i :=
    (unaryCoeff_eq P u v (b i).param (b i).param_X (hone i)).trans ((b i).coeff P h).symm
  have member (i j : Fin 3) (hh : minpoly (RatFunc k) (w₀ i) = minpoly (RatFunc k) (w₀ j)) :
      aeval (z i) (Q j).poly = 0 := by
    apply ((Q j).fiber_iff _).mpr
    refine ⟨?_,?_⟩
    · intro h; have := hunit i; simp [h] at this
    · obtain ⟨g,hg⟩ := support_dvd (hir i) (hd i) (genroot i) (genroot j) hh
      rw [← hone i,hg,eval₂_mul,hroot i,zero_mul]
  rcases algebraicClosure_alternative hpair ha₀ with hall | ⟨e,c,he,he',_,_,hec⟩ | ⟨hs,P,_,_,hP⟩
  · obtain ⟨p,hp⟩ := hall
    have hw (i : Fin 3) : w₀ i = p := Set.mem_singleton_iff.mp (hp i ▸ MulAction.mem_orbit_self (a := w₀ i))
    have hsingle : wOrbit (RatFunc k) (w₀ 0) = {w₀ 0} := (hp 0).trans (congrArg Set.singleton (hw 0).symm)
    have hΓ := (deg 0).symm.trans (natDegree_minpoly_of_singleton hsingle)
    apply too_many_roots (Q 0).irred (by rw [(Q 0).degree_eq,hΓ]; decide) z hz
    exact fun i => member i 0 (by rw [hw i,hw 0])
  · have hΓ := (deg (e 0)).symm.trans (natDegree_minpoly_of_singleton he')
    have hj := (Q (e 2)).degree_eq
    have hd2 := hd (e 2)
    have hdeg2 : 2 ≤ (Q (e 2)).poly.natDegree := by omega
    have hc0 := (hec 1).1
    have hc1 := (hec 1).2.1
    have hc2 := (hec 1).2.2
    have h0 := unc (e 0) (C c) (by simpa using hc0)
    have h1 := unc (e 1) (C c) (by simpa using hc1)
    have h2 := unc (e 2) (C (-c)) (by simpa using hc2)
    refine two_root_obstruction (hs := (Q (e 2)).supports) hgen (hir _) (hd _) (Q (e 0)).irred
      (by rw [(Q _).degree_eq,hΓ]) (Q (e 2)).irred hdeg2 (hz.ne (e.injective.ne (by decide : (0:Fin 3) ≠ 1)))
      (member _ _ rfl) (member (e 1) (e 0) (by rw [he])) (member (e 2) (e 2) rfl)
      (C c) (C (-c)) (h2 ▸ ha _) ?_
    intro D; rw [h0,h1,h2]
    have H := (Equiv.sum_comp e (fun j => a j * D (z j))).trans (hrel D)
    simpa only [Fin.sum_univ_three] using H
  · have hΓ := (deg 0).symm.trans (hs.natDegree_minpoly 0)
    have hco i : unaryCoeff P u v (z i) = a i := unc i _ (hP i 1)
    refine four_root_obstruction (Q 0).supports hgen (hir _) (hd _) (Q 0).irred
      (by rw [(Q _).degree_eq,hΓ]) z hz (fun i => member i 0 (hs.minpoly_eq i 0))
      P ((hco 0) ▸ ha 0) ?_
    intro D; simpa only [hco] using hrel D

end Erdos104.SectionJoin19
