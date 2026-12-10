import Mathlib

/-! Complexification of real field maps into compatible split-coordinate maps. -/

namespace Erdos104.Gaussian

open QuadraticAlgebra

abbrev G (R : Type*) [CommRing R] := QuadraticAlgebra R (-1) 0

/-- No ordered base has a square root of `-1`. This is the `Fact` used by the
quadratic-algebra field instance. -/
scoped instance nonsplit (R : Type*) [Field R] [LinearOrder R] [IsStrictOrderedRing R] :
    Fact (∀ r : R, r ^ 2 ≠ -1 + 0 * r) :=
  ⟨fun r ↦ by simpa only [zero_mul,add_zero] using (show (0:R) > -1 by norm_num).trans_le (sq_nonneg r) |>.ne'⟩

variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]

/-- Extend a map by sending the distinguished square root of `-1` to itself. -/
def complexify (f : R →+* S) : G R →+* G S where
  toFun z := ⟨f z.re,f z.im⟩
  map_zero' := by ext <;> simp
  map_one' := by ext <;> simp
  map_add' _ _ := by ext <;> simp
  map_mul' _ _ := by ext <;> simp

variable (R S) in
scoped instance liftAlg [Algebra R S] : Algebra (G R) (G S) :=
  (complexify (algebraMap R S)).toAlgebra

variable (R S) in
scoped instance realTower [Algebra R S] : IsScalarTower R (G R) (G S) :=
  IsScalarTower.of_algebraMap_eq fun r ↦ by
    change (⟨_,0⟩ : G S) = ⟨_,_⟩
    ext <;> simp

/-- A map of real placements fixing `R` gives a map of placements fixing `R[i]`. -/
def complexifyAlg [Algebra R S] [Algebra R T] (f : S →ₐ[R] T) : G S →ₐ[G R] G T :=
  { complexify f.toRingHom with commutes' := fun z ↦ QuadraticAlgebra.ext (f.commutes z.re) (f.commutes z.im) }

/-- Complex conjugation, as an involutive field equivalence compatible with every real map. -/
def bar (R : Type*) [CommRing R] : G R ≃+* G R := starRingAut

@[simp] theorem bar_re (z : G R) : (bar _ z).re = z.re := by simp [bar]
@[simp] theorem bar_im (z : G R) : (bar _ z).im = -z.im := by simp [bar]
@[simp] theorem bar_twice (z : G R) : bar _ (bar _ z) = z := star_star _

theorem complexify_bar (f : R →+* S) (z : G R) : complexify f (bar _ z) = bar _ (complexify f z) := by
  ext <;> simp [complexify]
theorem bar_algebraMap [Algebra R S] (z : G R) :
    bar S (algebraMap (G R) (G S) z) = algebraMap (G R) (G S) (bar R z) :=
  (complexify_bar (algebraMap R S) z).symm

variable {B U : Type*} [Field B] [LinearOrder B] [IsStrictOrderedRing B]
    [Field U] [LinearOrder U] [IsStrictOrderedRing U] [Algebra B U]

/-- If B is algebraically closed in the real family U and U[i] is algebraically closed,
then B[i] is algebraically closed. -/
theorem isAlgClosed_of_relativelyClosed (hB : algebraicClosure B U = ⊥) [IsAlgClosed (G U)] :
    IsAlgClosed (G B) := by
  apply (IsAlgClosed.algebraicClosure_eq_bot_iff (G B) (G U)).mp
  apply bot_unique
  intro z hz
  have hz' : IsAlgebraic B z := (mem_algebraicClosure_iff.mp hz).restrictScalars B
  let e : G U →ₐ[B] G U :=
    { (bar U).toRingHom with
      commutes' := fun u ↦ by
        change bar U (⟨algebraMap B U u,0⟩ : G U) = ⟨_,0⟩
        ext <;> simp }
  have hzc : IsAlgebraic B (bar _ z) := hz'.algHom e
  let ofU := IsScalarTower.toAlgHom B U (G U)
  have fromB (a : U) (ha : IsAlgebraic B (ofU a)) : ∃ c : B, algebraMap B U c = a :=
    IntermediateField.mem_bot.mp (hB ▸ mem_algebraicClosure_iff.mpr
      ((isAlgebraic_algHom_iff ofU ofU.injective).mp ha))
  have htwo : (2:G U) ≠ 0 := by norm_num
  have two_alg : IsAlgebraic B (2:G U) := isAlgebraic_natCast (R := B) 2
  have hrea : ofU z.re = (z+bar U z)/2 := by
    apply (eq_div_iff htwo).mpr
    ext <;> simp [ofU]; ring
  have hima : ofU z.im = (-QuadraticAlgebra.omega : G U)*(z-bar U z)/2 := by
    apply (eq_div_iff htwo).mpr
    ext <;> simp [ofU]; ring
  have hp : IsAlgebraic B (-QuadraticAlgebra.omega : G U) := by
    have h := isAlgebraic_algebraMap (A := G U) (-QuadraticAlgebra.omega : G B)
    convert h.restrictScalars B using 1
    change _ = complexify (algebraMap B U) _; ext <;> simp [complexify]
  obtain ⟨x,hx⟩ := fromB z.re (by rw [hrea,div_eq_mul_inv]; exact (hz'.add hzc).mul two_alg.inv)
  obtain ⟨y,hy⟩ := fromB z.im (by rw [hima,div_eq_mul_inv]; exact (hp.mul (hz'.sub hzc)).mul two_alg.inv)
  exact IntermediateField.mem_bot.mpr ⟨⟨x,y⟩,QuadraticAlgebra.ext hx hy⟩

end Erdos104.Gaussian
