import Submission.CircleSectionDegree8

/-!
# Algebraicity on a split circle with a transcendental center coordinate

Over a field tower `k → B → L`, let the nonzero `k`-polynomial `P(S,W)` vanish at
`(s,w) : L × L`. If `(s-u)(w-v) = 1` with `u,v : B` and `u` transcendental over
`k`, then both `s` and `w` are algebraic over `B`. The same holds when `u,v : L`
are merely algebraic over `B`. No characteristic or closedness hypothesis is needed.
-/

set_option autoImplicit false
noncomputable section

namespace Erdos104.CircleAlgebraicity8

open Polynomial Erdos104.GenericSection8
open scoped Polynomial.Bivariate

variable {k B : Type*} [Field k] [Field B] [Algebra k B]

/-- Read indices `0,1` as `S,W`, respectively, and extend the coefficients to `B`. -/
private def supportOver (P : MvPolynomial (Fin 2) k) : B[X][Y] :=
  ((Bivariate.equivMvPolynomial k).symm P).map (mapRingHom (algebraMap k B))

/-- The univariate polynomial in `S` obtained by clearing the shift and specializing `V = v`. -/
def circlePolynomial (u v : B) (P : MvPolynomial (Fin 2) k) : B[X] :=
  (Bivariate.swap (clearedShift u (supportOver P))).map (evalRingHom v)

/-- Its value at the pole is the top `W`-coefficient of `P`, evaluated at `u`. -/
theorem eval_circlePolynomial (u v : B) (P : MvPolynomial (Fin 2) k) :
    (circlePolynomial u v P).eval u =
      aeval u ((Bivariate.equivMvPolynomial k).symm P).leadingCoeff := by
  rw [circlePolynomial, eval_map]
  calc
    _ = (supportOver (B := B) P).leadingCoeff.eval u := by
      simpa only [coe_evalRingHom, eval_C] using
        eval₂_swap_at_u (F := supportOver P) (u := u) rfl (evalRingHom v)
    _ = _ := by
      unfold supportOver
      rw [leadingCoeff_map_of_injective (Polynomial.map_injective _ (algebraMap k B).injective)]
      exact eval_map_algebraMap _ _

/-- In particular the specialization in `v` cannot make the entire section vanish. -/
theorem eval_circlePolynomial_ne_zero {u : B} (v : B) {P : MvPolynomial (Fin 2) k}
    (hu : Transcendental k u) (hP : P ≠ 0) : (circlePolynomial u v P).eval u ≠ 0 := by
  rw [eval_circlePolynomial]
  have hF : (Bivariate.equivMvPolynomial k).symm P ≠ 0 := by simpa using hP
  exact fun h ↦ hu ⟨_, leadingCoeff_ne_zero.mpr hF, h⟩

variable {L : Type*} [Field L] [Algebra B L] [Algebra k L] [IsScalarTower k B L]

private theorem eval_supportOver (P : MvPolynomial (Fin 2) k) (s w : L) :
    (supportOver (B := B) P).eval₂ (eval₂RingHom (algebraMap B L) s) w =
      MvPolynomial.aeval ![s, w] P := by
  have h : ((eval₂RingHom (eval₂RingHom (algebraMap B L) s) w).comp
      (mapRingHom (mapRingHom (algebraMap k B)))).comp
        (Bivariate.equivMvPolynomial k).symm.toRingHom =
      (MvPolynomial.aeval ![s, w]).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [IsScalarTower.algebraMap_apply k B L]
    · intro i
      fin_cases i <;> simp
  exact DFunLike.congr_fun h P

/-- A simultaneous zero of the circle and the support is a root of the specialized section. -/
theorem aeval_circlePolynomial_eq_zero {u v : B} {s w : L} {P : MvPolynomial (Fin 2) k}
    (hc : (s - algebraMap B L u) * (w - algebraMap B L v) = 1)
    (hz : MvPolynomial.aeval ![s, w] P = 0) : aeval s (circlePolynomial u v P) = 0 := by
  let ι := (algebraMap B L).comp (evalRingHom v)
  have hc' : (s - ι (C u)) * (w - ι X) = 1 := by simpa [ι] using hc
  have hι : ι.comp C = algebraMap B L := by ext; simp [ι]
  have hw : ι X + (s - ι (C u))⁻¹ = w := by rw [← eq_inv_of_mul_eq_one_right hc']; abel
  rw [circlePolynomial, aeval_def, eval₂_map, eval₂_swap_away rfl ι
    (sub_ne_zero.mp (left_ne_zero_of_mul_eq_one hc')), hw, hι, eval_supportOver, hz, mul_zero]

/-- For a center in `B²` with transcendental first coordinate over `k`, both coordinates of
an intersection with a nonzero `k`-support are algebraic over `B`. -/
theorem isAlgebraic_of_splitCircle {u v : B} {s w : L} {P : MvPolynomial (Fin 2) k}
    (hu : Transcendental k u) (hP : P ≠ 0)
    (hc : (s - algebraMap B L u) * (w - algebraMap B L v) = 1)
    (hz : MvPolynomial.aeval ![s, w] P = 0) : IsAlgebraic B s ∧ IsAlgebraic B w := by
  have hQ : circlePolynomial u v P ≠ 0 := fun h ↦
    eval_circlePolynomial_ne_zero v hu hP (by rw [h, eval_zero])
  have hs : IsAlgebraic B s := ⟨_, hQ, aeval_circlePolynomial_eq_zero hc hz⟩
  refine ⟨hs, mem_algebraicClosure_iff.mp ?_⟩
  rw [sub_eq_iff_eq_add.mp (eq_inv_of_mul_eq_one_right hc)]
  let A := algebraicClosure B L
  exact A.add_mem (A.inv_mem (A.sub_mem (mem_algebraicClosure_iff.mpr hs) (A.algebraMap_mem u)))
    (A.algebraMap_mem v)

/-- Relative-closure form: the center may lie in `L²`, with each coordinate algebraic over `B`. -/
theorem isAlgebraic_of_splitCircle_of_isAlgebraic {u v s w : L} {P : MvPolynomial (Fin 2) k}
    (hu : Transcendental k u) (huB : IsAlgebraic B u) (hvB : IsAlgebraic B v) (hP : P ≠ 0)
    (hc : (s - u) * (w - v) = 1) (hz : MvPolynomial.aeval ![s, w] P = 0) :
    IsAlgebraic B s ∧ IsAlgebraic B w := by
  let A := algebraicClosure B L
  let u' : A := ⟨u, mem_algebraicClosure_iff.mpr huB⟩
  let v' : A := ⟨v, mem_algebraicClosure_iff.mpr hvB⟩
  let : IsScalarTower k A L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hu' : Transcendental k u' := fun h ↦ hu (h.algebraMap (A := L))
  obtain ⟨hs, hw⟩ := isAlgebraic_of_splitCircle (u := u') (v := v') hu' hP hc hz
  exact ⟨hs.restrictScalars B, hw.restrictScalars B⟩

end Erdos104.CircleAlgebraicity8
