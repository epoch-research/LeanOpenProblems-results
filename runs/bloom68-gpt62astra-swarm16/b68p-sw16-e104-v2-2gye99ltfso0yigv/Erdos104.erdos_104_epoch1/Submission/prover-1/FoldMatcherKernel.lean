import Mathlib
noncomputable section
open Polynomial
namespace Erdos104.FoldMatcher
abbrev Bi (k : Type*) [Semiring k] := Polynomial (Polynomial k)
abbrev Tri (k : Type*) [Semiring k] := Polynomial (Bi k)
variable {k S T : Type*} [CommRing k] [CommRing S] [CommRing T]
def eval2 (f : k →+* S) (x y : S) : Bi k →+* S :=
  eval₂RingHom (eval₂RingHom f x) y
def eval3 (f : k →+* S) (a b c : S) : Tri k →+* S := eval₂RingHom (eval2 f a b) c
lemma comp_eval2 (g : S →+* T) (f : k →+* S) (x y : S) :
    g.comp (eval2 f x y) = eval2 (g.comp f) (g x) (g y) := by
  ext <;> simp [eval2]
lemma comp_eval3 (g : S →+* T) (f : k →+* S) (a b c : S) :
    g.comp (eval3 f a b c) = eval3 (g.comp f) (g a) (g b) (g c) := by
  ext <;> simp [eval3, eval2]
abbrev PairIndependent (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S]
    (x y : S) := AlgebraicIndependent k ![x, y]
theorem pairIndependent_iff [Algebra k S] (x y : S) :
    PairIndependent k x y ↔ Function.Injective (eval2 (algebraMap k S) x y) := by
  let i : Bi k →+* MvPolynomial (Fin 2) k := eval2 MvPolynomial.C (MvPolynomial.X 0) (MvPolynomial.X 1)
  let j : MvPolynomial (Fin 2) k →+* Bi k := (MvPolynomial.aeval ![(C X : Bi k), X]).toRingHom
  have hj : j.comp i = RingHom.id _ := by ext <;> simp [j, i, eval2, Polynomial.algebraMap_apply]
  have hi : i.comp j = RingHom.id _ := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [i, j, eval2, Polynomial.algebraMap_apply]
    · intro n; fin_cases n <;> simp [i, j, eval2]
  let f := (MvPolynomial.aeval ![x, y] : MvPolynomial (Fin 2) k →ₐ[k] S).toRingHom
  have h : f.comp i = eval2 (algebraMap k S) x y := by ext <;> simp [i, f, eval2]
  have h' : (eval2 (algebraMap k S) x y).comp j = f := by rw [← h, RingHom.comp_assoc, hi, RingHom.comp_id]
  constructor
  · intro hf
    rw [← h]
    exact (show Function.Injective f from hf).comp
      (show Function.LeftInverse j i from fun z => DFunLike.congr_fun hj z).injective
  · intro he
    change Function.Injective f
    rw [← h']
    exact he.comp <| (show Function.LeftInverse i j from fun z => DFunLike.congr_fun hi z).injective
lemma natDegree_ne_zero_of_root {D F : Type*} [CommRing D] [Field F] {f : D →+* F}
    (hf : Function.Injective f) {z : F} {H : D[X]} (hn : H ≠ 0) (hz : H.eval₂ f z = 0) :
    H.natDegree ≠ 0 := by
  intro hd
  have h := eq_C_of_natDegree_eq_zero hd
  rw [h, eval₂_C] at hz
  exact hn (h.trans (by rw [(map_eq_zero_iff f hf).mp hz, C_0]))
theorem eval₂_eq_zero_iff_dvd {D F : Type*} [CommRing D] [IsDomain D] [IsGCDMonoid D] [Field F]
    {f : D →+* F} (hf : Function.Injective f) (z : F) {H : D[X]} (hir : Irreducible H)
    (hon : H.eval₂ f z = 0) (P : D[X]) : P.eval₂ f z = 0 ↔ H ∣ P := by
  let E := FractionRing D
  let g : E →+* F := IsFractionRing.lift hf
  have hl : g.comp (algebraMap D E) = f := RingHom.ext (IsFractionRing.lift_algebraMap hf)
  have hE (Q : D[X]) : (Q.map (algebraMap D E)).eval₂ g z = Q.eval₂ f z := by rw [eval₂_map, hl]
  have hprim := hir.isPrimitive (natDegree_ne_zero_of_root hf hir.ne_zero hon)
  have hirE : Irreducible (H.map (algebraMap D E)) := hprim.irreducible_iff_irreducible_map_fraction_map.mp hir
  constructor
  · intro hp
    apply hprim.dvd_of_fraction_map_dvd_fraction_map (K := E)
    refine (hirE.isCoprime_or_dvd _).resolve_left fun ⟨u, v, huv⟩ => ?_
    have hbad := congrArg (eval₂RingHom g z) huv
    simp only [map_add, map_mul, coe_eval₂RingHom, hE, hon, hp, mul_zero, add_zero, map_one] at hbad
    exact zero_ne_one hbad
  · rintro ⟨Q, rfl⟩; rw [eval₂_mul, hon, zero_mul]
section Reorder
def swapBC (k : Type*) [CommSemiring k] : Tri k ≃+* Tri k :=
  (Bivariate.swap (R := k[X])).toRingEquiv
def rotate (k : Type*) [CommSemiring k] : Tri k ≃+* Tri k :=
  (mapEquiv (Bivariate.swap (R := k)).toRingEquiv).trans (swapBC k)
lemma eval3_swapBC (f : k →+* S) (a b c : S) :
    (eval3 f a c b).comp (swapBC k).toRingHom = eval3 f a b c := by
  ext <;> simp [swapBC, eval3, eval2, Bivariate.swap_C_C, Bivariate.swap_Y, Bivariate.swap_X]
lemma eval3_rotate (f : k →+* S) (a b c : S) :
    (eval3 f b c a).comp (rotate k).toRingHom = eval3 f a b c := by
  ext <;> simp [rotate, swapBC, eval3, eval2, mapEquiv_apply, Bivariate.swap_C_C,
    Bivariate.swap_Y, Bivariate.swap_X]
end Reorder
abbrev HasIndependentPair (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S]
    (a b c : S) := PairIndependent k a b ∨ PairIndependent k a c ∨ PairIndependent k b c
section Surface
variable {k K : Type*} [Field k] [Field K] [Algebra k K]
theorem eval3_eq_zero_iff_dvd {H : Tri k} (hir : Irreducible H) {a b c : K}
    (hon : eval3 (algebraMap k K) a b c H = 0) (hind : HasIndependentPair k a b c) (P : Tri k) :
    eval3 (algebraMap k K) a b c P = 0 ↔ H ∣ P := by
  let f := algebraMap k K
  have reordered (e : Tri k ≃+* Tri k) (x y z : K) (hi : PairIndependent k x y)
      (he : (eval3 f x y z).comp e.toRingHom = eval3 f a b c) :
      eval3 f a b c P = 0 ↔ H ∣ P := by
    have he' (Q : Tri k) : eval3 f x y z (e Q) = eval3 f a b c Q := DFunLike.congr_fun he Q
    rw [← he']
    have h := eval₂_eq_zero_iff_dvd ((pairIndependent_iff x y).mp hi) z
      (hir.map e) ((he' H).trans hon) (e P)
    refine h.trans ⟨fun hdiv => ?_, fun hdiv => _root_.map_dvd e hdiv⟩
    simpa only [RingEquiv.symm_apply_apply] using _root_.map_dvd e.symm hdiv
  rcases hind with hab | hac | hbc
  · exact eval₂_eq_zero_iff_dvd ((pairIndependent_iff _ _).mp hab) c hir hon P
  · exact reordered (swapBC k) a c b hac (eval3_swapBC f a b c)
  · exact reordered (rotate k) b c a hbc (eval3_rotate f a b c)
theorem ker_eval3 {H : Tri k} (hir : Irreducible H) {a b c : K}
    (hon : eval3 (algebraMap k K) a b c H = 0) (hind : HasIndependentPair k a b c) :
    RingHom.ker (eval3 (algebraMap k K) a b c) = Ideal.span {H} := by
  ext P
  exact (eval3_eq_zero_iff_dvd hir hon hind P).trans (Ideal.mem_span_singleton (x := P) (y := H)).symm
end Surface
end Erdos104.FoldMatcher
