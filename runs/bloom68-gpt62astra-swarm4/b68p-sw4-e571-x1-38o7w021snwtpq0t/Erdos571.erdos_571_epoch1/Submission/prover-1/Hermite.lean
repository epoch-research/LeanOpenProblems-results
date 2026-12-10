import FormalConjecturesUtil

/-!
# Finite multivariate Hermite interpolation

At distinct points one may prescribe the values of a bounded-degree multivariate polynomial
and one directional derivative at each point with nonzero direction. Over a finite field,
all fibers of this linear map have the same cardinality.
-/

namespace Erdos571

open MvPolynomial

/-- Over finite coefficients and finitely many variables the polynomial sample space is finite.
In particular `Fintype.ofFinite` can be used when a concrete finite enumeration is needed. -/
instance finite_restrictTotalDegree (V K : Type*) [Finite V] [CommSemiring K] [Finite K] (D : ℕ) :
    Finite (restrictTotalDegree V K D) := Module.finite_of_finite K

variable {V I K : Type*} [Field K] [Fintype V] [Fintype I]

/-- The directional derivative of `p` at `x` in direction `h`. -/
noncomputable def directionalEval (x h : V → K) (p : MvPolynomial V K) : K :=
  ∑ j, h j * eval x (pderiv j p)

/-- The directional derivative at a fixed point and in a fixed direction is linear in `p`. -/
noncomputable def directionalEvalLinear (x h : V → K) : MvPolynomial V K →ₗ[K] K where
  toFun := directionalEval x h
  map_add' p q := by simp [directionalEval, mul_add, Finset.sum_add_distrib]
  map_smul' a p := by
    simp [directionalEval, smul_eval, Finset.mul_sum, mul_left_comm]

@[simp] theorem directionalEvalLinear_apply (x h : V → K) (p : MvPolynomial V K) :
    directionalEvalLinear x h p = directionalEval x h p := rfl

@[simp] theorem directionalEval_zero_dir (x : V → K) (p : MvPolynomial V K) :
    directionalEval x 0 p = 0 := by simp [directionalEval]

@[simp] theorem directionalEval_C (x h : V → K) (a : K) :
    directionalEval x h (C a) = 0 := by simp [directionalEval]

@[simp] theorem directionalEval_X (x h : V → K) (j : V) :
    directionalEval x h (X j) = h j := by
  classical
  simp [directionalEval, Pi.single_apply, apply_ite]

@[simp] theorem directionalEval_add (x h : V → K) (p q : MvPolynomial V K) :
    directionalEval x h (p + q) = directionalEval x h p + directionalEval x h q :=
  (directionalEvalLinear x h).map_add p q

@[simp] theorem directionalEval_sub (x h : V → K) (p q : MvPolynomial V K) :
    directionalEval x h (p - q) = directionalEval x h p - directionalEval x h q :=
  map_sub (directionalEvalLinear x h) p q

/-- Product rule after evaluating in a fixed direction. -/
theorem directionalEval_mul (x h : V → K) (p q : MvPolynomial V K) :
    directionalEval x h (p * q) =
      directionalEval x h p * eval x q + eval x p * directionalEval x h q := by
  simp only [directionalEval, pderiv_mul, map_add, map_mul, mul_add, Finset.sum_add_distrib,
    Finset.sum_mul, Finset.mul_sum]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro j _ <;> ring

omit [Fintype V] in
/-- The normalized difference of two coordinates used in a Lagrange factor has degree at most 1. -/
private theorem affineFactor_degree (j : V) (c a : K) :
    (C c * (X j - C a) : MvPolynomial V K).totalDegree ≤ 1 := by
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_C, zero_add]
  exact (totalDegree_sub_C_le _ _).trans_eq (totalDegree_X j)

/-- A Lagrange separator at `i`: for each other point select just one separating coordinate. -/
private theorem exists_lagrange_separator (x : I → V → K) (hx : Function.Injective x) (i : I) :
    ∃ L : MvPolynomial V K, L.totalDegree ≤ Fintype.card I - 1 ∧ eval (x i) L = 1 ∧
      ∀ k, k ≠ i → eval (x k) L = 0 := by
  classical
  let J := {k : I // k ≠ i}
  have separates (k : J) : ∃ j : V, x i j ≠ x k.val j := by
    by_contra! he
    exact k.property (hx (funext he)).symm
  choose j hj using separates
  let g (k : J) : MvPolynomial V K :=
    C ((x i (j k) - x k (j k))⁻¹) * (X (j k) - C (x k (j k)))
  refine ⟨∏ k : J, g k, ?_, ?_, ?_⟩
  · calc
      (∏ k : J, g k).totalDegree ≤ ∑ k : J, (g k).totalDegree := totalDegree_finsetProd _ _
      _ ≤ ∑ _k : J, 1 := Finset.sum_le_sum fun k _ => affineFactor_degree _ _ _
      _ = Fintype.card I - 1 := by simp [J]
  · rw [map_prod]
    exact Finset.prod_eq_one fun k _ => by simp [g, sub_ne_zero.mpr (hj k)]
  · intro k hki
    rw [map_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ (⟨k, hki⟩ : J)) (by simp [g])

/-- At a single point an affine polynomial realizes both a value and a compatible derivative. -/
private theorem exists_affine_jet (x h : V → K) (a b : K) (hb : h = 0 → b = 0) :
    ∃ q : MvPolynomial V K, q.totalDegree ≤ 1 ∧ eval x q = a ∧ directionalEval x h q = b := by
  classical
  by_cases h0 : h = 0
  · exact ⟨C a, by simp, by simp, by simp [hb h0]⟩
  have some_coord : ∃ j, h j ≠ 0 := by
    by_contra! hall
    exact h0 (funext hall)
  obtain ⟨j, hj⟩ := some_coord
  refine ⟨C a + C (b / h j) * (X j - C (x j)), ?_, by simp, ?_⟩
  · exact (totalDegree_add _ _).trans (max_le (by simp) (affineFactor_degree _ _ _))
  · simp [directionalEval_mul, hj]

/-- Squaring a separator kills its first-order data off the diagonal. An affine factor corrects
its first-order data on the diagonal without losing this vanishing. -/
private theorem exists_local_hermite (x h : I → V → K) (hx : Function.Injective x) (i : I)
    (a b : K) (hb : h i = 0 → b = 0) :
    ∃ p : MvPolynomial V K, p.totalDegree ≤ 2 * Fintype.card I + 1 ∧
      eval (x i) p = a ∧ directionalEval (x i) (h i) p = b ∧
      ∀ k, k ≠ i → eval (x k) p = 0 ∧ directionalEval (x k) (h k) p = 0 := by
  obtain ⟨L, hL, eL, zL⟩ := exists_lagrange_separator x hx i
  let s := L * L
  have es : eval (x i) s = 1 := by simp [s, eL]
  obtain ⟨q, hq, eq, dq⟩ := exists_affine_jet (x i) (h i) a
    (b - directionalEval (x i) (h i) s * a) (fun hz => by simp [hz, hb hz])
  refine ⟨s * q, ?_, by simp [es, eq], ?_, ?_⟩
  · have hs : s.totalDegree ≤ L.totalDegree + L.totalDegree := totalDegree_mul _ _
    have hp := totalDegree_mul s q
    omega
  · rw [directionalEval_mul, es, eq, dq]
    ring
  · intro k hki
    simp [s, zL k hki, directionalEval_mul]

/-- A bounded-degree polynomial realizes arbitrary values and compatible directional derivatives.
Compatibility only asks that a zero direction be assigned derivative zero. -/
theorem exists_hermite_interpolant (D : ℕ) (x h : I → V → K) (hx : Function.Injective x)
    (hD : 2 * Fintype.card I + 1 ≤ D) (a b : I → K) (hb : ∀ i, h i = 0 → b i = 0) :
    ∃ p : restrictTotalDegree V K D, (∀ i, eval (x i) p.val = a i) ∧
      ∀ i, directionalEval (x i) (h i) p.val = b i := by
  classical
  choose L dL vL tL zL using fun i => exists_local_hermite x h hx i (a i) (b i) (hb i)
  refine ⟨⟨∑ i, L i, (mem_restrictTotalDegree _ _ _).2
    ((totalDegree_finsetSum_le fun i _ => dL i).trans hD)⟩, ?_, ?_⟩
  · intro i
    change eval (x i) (∑ k, L k) = a i
    rw [map_sum]
    exact (Finset.sum_eq_single_of_mem i (Finset.mem_univ _) fun k _ hki =>
      (zL k i hki.symm).1).trans (vL i)
  · intro i
    change directionalEvalLinear (x i) (h i) (∑ k, L k) = b i
    rw [map_sum]
    exact (Finset.sum_eq_single_of_mem i (Finset.mem_univ _) fun k _ hki =>
      (zL k i hki.symm).2).trans (tL i)

/-- Values at every point and directional derivatives at the points with nonzero direction.
The domain consists of all polynomials of total degree at most `D`. -/
noncomputable def hermiteMap (D : ℕ) (x h : I → V → K) :
    restrictTotalDegree V K D →ₗ[K] ((I → K) × ({i : I // h i ≠ 0} → K)) :=
  ((LinearMap.pi fun i : I => (aeval (x i) : MvPolynomial V K →ₐ[K] K).toLinearMap).prod
    (LinearMap.pi fun i : {i : I // h i ≠ 0} => directionalEvalLinear (x i) (h i))).comp
      (restrictTotalDegree V K D).subtype

omit [Fintype I] in
@[simp] theorem hermiteMap_fst_apply (D : ℕ) (x h : I → V → K)
    (p : restrictTotalDegree V K D) (i : I) : (hermiteMap D x h p).1 i = eval (x i) p.val := rfl

omit [Fintype I] in
@[simp] theorem hermiteMap_snd_apply (D : ℕ) (x h : I → V → K)
    (p : restrictTotalDegree V K D) (i : {i : I // h i ≠ 0}) :
    (hermiteMap D x h p).2 i = directionalEval (x i) (h i) p.val := rfl

omit [Fintype I] in
/-- Pointwise description of a fiber of the Hermite map. -/
theorem hermiteMap_eq_iff (D : ℕ) (x h : I → V → K) (p : restrictTotalDegree V K D)
    (a : I → K) (b : {i : I // h i ≠ 0} → K) :
    hermiteMap D x h p = (a, b) ↔ (∀ i, eval (x i) p.val = a i) ∧
      ∀ i : {i : I // h i ≠ 0}, directionalEval (x i) (h i) p.val = b i := by
  constructor
  · intro e
    exact ⟨fun i => congrFun (congrArg Prod.fst e) i, fun i => congrFun (congrArg Prod.snd e) i⟩
  · rintro ⟨ha, hb⟩
    exact Prod.ext (funext ha) (funext hb)

/-- Finite Hermite interpolation, as the surjectivity of a linear map. -/
theorem hermiteMap_surjective (D : ℕ) (x h : I → V → K) (hx : Function.Injective x)
    (hD : 2 * Fintype.card I + 1 ≤ D) : Function.Surjective (hermiteMap D x h) := by
  classical
  rintro ⟨a, b⟩
  let b' (i : I) := if hi : h i ≠ 0 then b ⟨i, hi⟩ else 0
  obtain ⟨p, hp, hd⟩ := exists_hermite_interpolant D x h hx hD a b'
    (fun i hi => by simp [b', hi])
  refine ⟨p, (hermiteMap_eq_iff D x h p a b).2 ⟨hp, fun i => ?_⟩⟩
  simpa [b', i.property] using hd i.val

/-- Fibers are translates of the additive kernel, whose index is the size of the target. -/
private theorem card_fiber_mul_of_surjective {M N : Type*} [AddGroup M] [AddGroup N]
    (f : M →+ N) (hf : Function.Surjective f) (y : N) :
    Nat.card {p : M // f p = y} * Nat.card N = Nat.card M := by
  change Nat.card (f ⁻¹' ({y} : Set N)) * Nat.card N = Nat.card M
  rw [Nat.card_congr (AddMonoidHom.fiberEquivKerOfSurjective hf y),
    ← Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective f hf).toEquiv]
  exact f.ker.card_mul_index

/-- Every fiber has the same cardinality: one factor of `#K` for each scalar constraint. -/
theorem card_hermite_fiber [Fintype K] (D : ℕ) (x h : I → V → K) (hx : Function.Injective x)
    (hD : 2 * Fintype.card I + 1 ≤ D) (y : (I → K) × ({i : I // h i ≠ 0} → K)) :
    Nat.card {p : restrictTotalDegree V K D // hermiteMap D x h p = y} *
      Fintype.card K ^ (Fintype.card I + Nat.card {i : I // h i ≠ 0}) =
        Nat.card (restrictTotalDegree V K D) := by
  have hc := card_fiber_mul_of_surjective (hermiteMap D x h).toAddMonoidHom
    (hermiteMap_surjective D x h hx hD) y
  rwa [Nat.card_prod, Nat.card_fun, Nat.card_fun, ← pow_add,
    Nat.card_eq_fintype_card (α := K), Nat.card_eq_fintype_card (α := I)] at hc

/-- Exact event count with prescribed values and zero directional derivatives at *all* the
points. Directions which are themselves zero impose no additional constraint. -/
theorem card_hermite_zero [Fintype K] (D : ℕ) (x h : I → V → K) (hx : Function.Injective x)
    (hD : 2 * Fintype.card I + 1 ≤ D) (a : I → K) :
    Nat.card {p : restrictTotalDegree V K D // (∀ i, eval (x i) p.val = a i) ∧
      ∀ i, directionalEval (x i) (h i) p.val = 0} *
        Fintype.card K ^ (Fintype.card I + Nat.card {i : I // h i ≠ 0}) =
          Nat.card (restrictTotalDegree V K D) := by
  have e (p : restrictTotalDegree V K D) :
      ((∀ i, eval (x i) p.val = a i) ∧ ∀ i, directionalEval (x i) (h i) p.val = 0) ↔
        hermiteMap D x h p = (a, 0) := by
    rw [hermiteMap_eq_iff]
    apply and_congr_right
    intro _
    constructor
    · exact fun t i => t i.val
    · intro t i
      by_cases hi : h i = 0
      · simp [hi]
      · exact t ⟨i, hi⟩
  rw [Nat.card_congr (Equiv.subtypeEquivRight e)]
  exact card_hermite_fiber D x h hx hD (a, 0)

/-- Independent tuples of polynomials: impose the same point/direction constraints on each
coordinate, allowing its prescribed values to vary. -/
theorem card_hermite_zero_family [Fintype K] {A : Type*} [Fintype A] (D : ℕ)
    (x h : I → V → K) (hx : Function.Injective x) (hD : 2 * Fintype.card I + 1 ≤ D)
    (a : A → I → K) :
    Nat.card {P : A → restrictTotalDegree V K D // ∀ t,
      (∀ i, eval (x i) (P t).val = a t i) ∧ ∀ i, directionalEval (x i) (h i) (P t).val = 0} *
      Fintype.card K ^ (Fintype.card A * (Fintype.card I + Nat.card {i : I // h i ≠ 0})) =
        Nat.card (A → restrictTotalDegree V K D) := by
  let n := Fintype.card I + Nat.card {i : I // h i ≠ 0}
  let R (t : A) (p : restrictTotalDegree V K D) : Prop :=
    (∀ i, eval (x i) p.val = a t i) ∧ ∀ i, directionalEval (x i) (h i) p.val = 0
  change Nat.card {P : A → restrictTotalDegree V K D // ∀ t, R t (P t)} *
    Fintype.card K ^ (Fintype.card A * n) = _
  rw [Nat.card_congr (Equiv.subtypePiEquivPi (p := R)), Nat.card_pi, mul_comm (Fintype.card A) n,
    pow_mul]
  calc
    (∏ t : A, Nat.card {p // R t p}) * (Fintype.card K ^ n) ^ Fintype.card A =
        ∏ t : A, (Nat.card {p // R t p} * Fintype.card K ^ n) := by simp [Finset.prod_mul_distrib]
    _ = ∏ _t : A, Nat.card (restrictTotalDegree V K D) :=
      Finset.prod_congr rfl fun t _ => card_hermite_zero D x h hx hD (a t)
    _ = Nat.card (A → restrictTotalDegree V K D) := Nat.card_pi.symm

end Erdos571
