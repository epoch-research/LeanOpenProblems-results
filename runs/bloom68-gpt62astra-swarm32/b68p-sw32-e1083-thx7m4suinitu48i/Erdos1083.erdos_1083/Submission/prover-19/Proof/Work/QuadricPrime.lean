import Submission.Proof.Work.QuadricCore

/-! # Irreducibility of the spanning null trace

Over any characteristic-zero field the ideal of polynomials vanishing on all rational
points of the rank-at-least-three hyperbolic null section is prime. The proof uses a
polynomial parametrization, a quadratic arc through every exceptional null point, and
polynomial identities over an infinite field. No Nullstellensatz or topology is needed.
-/

noncomputable section
namespace Erdos1083.QuadricCore
open MvPolynomial LinearMap Module
open scoped BigOperators Polynomial

variable {K ι σ τ : Type*} [Field K]

private def subPoly (p : σ → MvPolynomial ι K) : MvPolynomial σ K →+* MvPolynomial ι K :=
  eval₂Hom C p

private lemma eval_subPoly (p : σ → MvPolynomial ι K) (x : ι → K) (f : MvPolynomial σ K) :
    eval x (subPoly p f) = eval (fun i => eval x (p i)) f := by
  apply DFunLike.congr_fun (f := (eval x).comp (subPoly p))
  ext <;> simp [subPoly]

private lemma mem_vanishing_eval {S : Set (σ → K)} {p : MvPolynomial σ K} :
    p ∈ vanishingIdeal K S ↔ ∀ x ∈ S, eval x p = 0 := by
  simp only [mem_vanishingIdeal_iff, aeval_eq_eval]

/-- Prime ideals of actual point sets stay prime on polynomial images. No algebraic
closedness of the image is required. -/
theorem prime_poly_image (S : Set (ι → K)) (hS : (vanishingIdeal K S).IsPrime)
    (p : σ → MvPolynomial ι K) :
    (vanishingIdeal K ((fun x i => eval x (p i)) '' S)).IsPrime := by
  have he : vanishingIdeal K ((fun x i => eval x (p i)) '' S) =
      (vanishingIdeal K S).comap (subPoly p) := by
    ext f
    simp only [Ideal.mem_comap, mem_vanishing_eval, Set.forall_mem_image, eval_subPoly]
  rw [he]
  exact hS.comap _

section Coordinates
variable [Fintype ι] [DecidableEq ι]

private lemma coords_sum (x : ι → K) : x = ∑ i, x i • (Pi.single i (1 : K)) := by
  rw [← Finset.univ_sum_single x]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.univ_sum_single]
  funext j
  by_cases h : j=i <;> simp [h, Pi.single_eq_of_ne]

private def bilPoly (B : LinearMap.BilinForm K (ι → K)) (a b : ι → MvPolynomial σ K) :=
  ∑ i, a i * ∑ j, b j * C (B (Pi.single i 1) (Pi.single j 1))

private lemma eval_bilPoly (B : LinearMap.BilinForm K (ι → K)) (a b : ι → MvPolynomial σ K)
    (t : σ → K) : eval t (bilPoly B a b) = B (fun i => eval t (a i)) (fun i => eval t (b i)) := by
  conv_rhs => rw [coords_sum (fun i => eval t (a i)), coords_sum (fun i => eval t (b i))]
  simp only [bilPoly,map_sum,map_mul,eval_C,map_smul,LinearMap.sum_apply,
    LinearMap.smul_apply,smul_eq_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => ?_))
  ring

private def rayP (B : LinearMap.BilinForm K (ι → K)) (f : ι → K) (i : ι) :
    MvPolynomial (Option ι) K :=
  let Z := fun j : ι => X (some j)
  X none * (bilPoly B Z Z * C (f i) - (2 * bilPoly B (fun j => C (f j)) Z) * Z i)

private lemma eval_rayP (B : LinearMap.BilinForm K (ι → K)) (f : ι → K) (x : Option ι → K) :
    (fun i => eval x (rayP B f i)) = x none • ray B f (fun i => x (some i)) := by
  funext i
  simp only [rayP, map_mul, map_sub, map_ofNat, eval_X, eval_C, eval_bilPoly,
    ray, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]

private def onArc (p : MvPolynomial ι K) (x a b : ι → K) : K[X] :=
  eval₂Hom Polynomial.C (fun i => Polynomial.C (x i) + Polynomial.X * Polynomial.C (a i) +
    Polynomial.X^2 * Polynomial.C (b i)) p

omit [Fintype ι] [DecidableEq ι] in
private lemma eval_onArc (p : MvPolynomial ι K) (x a b : ι → K) (t : K) :
    (onArc p x a b).eval t = eval (x + t • a + t^2 • b) p := by
  apply DFunLike.congr_fun (f := (Polynomial.evalRingHom t).comp (eval₂Hom _ _))
  ext <;> simp
  ring

variable [CharZero K]

omit [Fintype ι] [DecidableEq ι] in
/-- Vanishing on the explicit polynomial parametrization forces vanishing on the
entire rational null trace, including radical points and points where the chart fails. -/
theorem Good.vanish_of_ray {B : LinearMap.BilinForm K (ι → K)} (H : Good B) (hs : B.IsSymm)
    {p : MvPolynomial ι K} (hp : ∀ r : K, ∀ y, eval (r • ray B H.f y) p = 0) :
    p ∈ vanishingIdeal K (cone B) := by
  apply mem_vanishing_eval.mpr
  intro x hx
  have span_zero {v : ι → K} (hv : v ∈ cone B) (hfv : B H.f v ≠ 0) : eval v p = 0 := by
    obtain ⟨r,hr⟩ := ray_surj_at hv hfv
    simpa only [hr] using hp r v
  obtain ⟨a,b,hn,⟨t₀,ht⟩⟩ := H.quadratic_arc hs x hx
  let g : K[X] := Polynomial.C (B H.f x) + Polynomial.X * Polynomial.C (B H.f a) +
    Polynomial.X^2 * Polynomial.C (B H.f b)
  have hg (t : K) : g.eval t = B H.f (x + t • a + t^2 • b) := by
    simp [g]
    ring
  have hg₀ : g ≠ 0 := fun hh => ht (by rw [← hg, hh]; simp)
  have hmul : g * onArc p x a b = 0 := by
    apply Polynomial.funext
    intro t
    rw [Polynomial.eval_mul, Polynomial.eval_zero, eval_onArc, hg]
    by_cases ht' : B H.f (x+t•a+t^2•b) = 0
    · exact mul_eq_zero_of_left ht' _
    · exact mul_eq_zero_of_right _ (span_zero (hn t) ht')
  have hz := (mul_eq_zero.mp hmul).resolve_left hg₀
  simpa only [hz, Polynomial.eval_zero, zero_smul, add_zero, zero_pow (by decide : 2≠0)]
    using (eval_onArc p x a b 0).symm

/-- Irreducibility in the actual-point sense (over the specified ground field). -/
theorem Good.isPrime_cone {B : LinearMap.BilinForm K (ι → K)} (H : Good B) (hs : B.IsSymm) :
    (vanishingIdeal K (cone B)).IsPrime := by
  rw [Ideal.isPrime_iff]
  constructor
  · rw [Ideal.ne_top_iff_one,mem_vanishing_eval]
    intro h
    apply (one_ne_zero (α := K))
    simpa using h H.e H.ee
  · intro p q hpq
    let F := subPoly (rayP B H.f)
    have hmult : F p * F q = 0 := by
      apply MvPolynomial.funext
      intro x
      simp only [← map_mul, F, eval_subPoly, eval_rayP, map_zero]
      apply mem_vanishing_eval.mp hpq
      simp only [mem_cone,map_smul,LinearMap.smul_apply,smul_eq_mul,ray_null hs H.ff,mul_zero]
    have hz (g : MvPolynomial ι K) (h : F g = 0) : g ∈ vanishingIdeal K (cone B) := by
      apply H.vanish_of_ray hs
      intro r z
      have ex := eval_subPoly (rayP B H.f) (fun j : Option ι => j.elim r z) g
      rw [eval_rayP] at ex
      have ht : eval (fun j : Option ι => j.elim r z) (subPoly (rayP B H.f) g) = 0 := by
        change eval _ (F g) = 0
        rw [h, map_zero]
      rw [ex] at ht
      exact ht
    exact (mul_eq_zero.mp hmult).imp (hz p) (hz q)

/-- Explicit density over an infinite subfield: even with coefficients in the
larger field, the parametrized subfield points have the same vanishing ideal as the
entire larger-field canonical section. In particular this applies to real null
points in the complex quadric of a real-defined hyperbolic form. -/
theorem Good.ideal_eq_of_subfield_rays {F : Type*} [Field F] [Infinite F] [Algebra F K]
    {B : LinearMap.BilinForm K (ι → K)} (H : Good B) (hs : B.IsSymm)
    (S : Set (ι → K)) (hle : S ⊆ cone B)
    (hsites : ∀ r : F, ∀ z : ι → F,
      algebraMap F K r • ray B H.f (algebraMap F K ∘ z) ∈ S) :
    vanishingIdeal K S = vanishingIdeal K (cone B) := by
  ext p
  constructor
  · intro hp
    have ha : subPoly (rayP B H.f) p = 0 := by
      apply MvPolynomial.funext_set (fun _ => Set.range (algebraMap F K))
        (fun _ => Set.infinite_range_of_injective (algebraMap F K).injective)
      intro x hx
      have hh := Set.mem_pi.mp hx
      choose z hz using fun j => hh j (Set.mem_univ j)
      rw [eval_subPoly, eval_rayP, map_zero]
      apply mem_vanishing_eval.mp hp
      convert hsites (z none) (fun i => z (some i)) using 1
      simp [Function.comp_def,hz]
    apply H.vanish_of_ray hs
    intro r z
    have he := eval_subPoly (rayP B H.f) (fun j : Option ι => j.elim r z) p
    rw [ha, map_zero, eval_rayP] at he
    exact he.symm
  · exact fun hp => mem_vanishing_eval.mpr (fun x h => mem_vanishing_eval.mp hp x (hle h))

end Coordinates

private lemma linear_poly {n : Type*} [Fintype n] [DecidableEq n] (A : (n → K) →ₗ[K] (σ → K)) :
    ∃ p : σ → MvPolynomial n K, ∀ x i, eval x (p i) = A x i := by
  refine ⟨fun i => ∑ j, X j * C (A (Pi.single j 1) i), fun x i => ?_⟩
  conv_rhs => rw [coords_sum x]
  simp [Finset.sum_apply]

/-- A linear space in any set of linear coordinates also has a prime vanishing ideal. -/
theorem prime_linear_range {V : Type*} [AddCommGroup V] [Module K V]
    [Infinite K] [FiniteDimensional K V] (A : V →ₗ[K] (σ → K)) :
    (vanishingIdeal K (Set.range A)).IsPrime := by
  classical
  let n := finrank K V
  let T : V ≃ₗ[K] (Fin n → K) := (Module.finBasis K V).equivFun
  have hp : (vanishingIdeal K (Set.univ : Set (Fin n → K))).IsPrime := by
    have hbot : vanishingIdeal K (Set.univ : Set (Fin n → K)) = ⊥ := by
      ext p
      rw [mem_vanishing_eval, Submodule.mem_bot]
      exact ⟨fun h => MvPolynomial.funext (fun v => by simpa using h v trivial),
        (fun h v _ => by rw [h,map_zero])⟩
    rw [hbot]
    infer_instance
  obtain ⟨p,hp'⟩ := linear_poly (A.comp T.symm.toLinearMap)
  convert prime_poly_image _ hp p using 2
  ext x
  constructor
  · rintro ⟨v,rfl⟩
    refine ⟨T v,trivial,funext (fun i => ?_)⟩
    change eval (T v) (p i) = _
    rw [hp']
    simp
  · rintro ⟨v,_,rfl⟩
    exact ⟨T.symm v,funext (fun i => (hp' v i).symm)⟩

/-- Irreducibility in ambient coordinates for arbitrary finite-dimensional source
spaces and arbitrary linear parametrizations, including the inclusion of a subspace. -/
theorem Good.isPrime_linear_image {V : Type*} [AddCommGroup V] [Module K V]
    [CharZero K] [FiniteDimensional K V] {B : LinearMap.BilinForm K V}
    (H : Good B) (hs : B.IsSymm) (A : V →ₗ[K] (σ → K)) :
    (vanishingIdeal K (A '' cone B)).IsPrime := by
  classical
  let T := (Module.finBasis K V).equivFun
  let I := T.symm.toLinearMap
  let C : LinearMap.BilinForm K (Fin (finrank K V) → K) := B.compl₁₂ I I
  have eq (x y : V) : C (T x) (T y) = B x y := by
    change B (T.symm (T x)) (T.symm (T y)) = _
    simp
  let hC : Good C :=
    ⟨⟨T H.e,T H.f,(eq ..).trans H.ee,(eq ..).trans H.ff,(eq ..).trans H.ef⟩,
     T H.z, (eq ..).trans H.ez,(eq ..).trans H.fz, fun h => H.zz ((eq ..).symm.trans h)⟩
  have hsym : C.IsSymm := ⟨fun x y => hs.eq (I x) (I y)⟩
  have hprime := hC.isPrime_cone hsym
  obtain ⟨p,hp⟩ := linear_poly (A.comp I)
  convert prime_poly_image (cone C) hprime p using 2
  ext x
  constructor
  · rintro ⟨u,hu,rfl⟩
    refine ⟨T u,(eq u u).trans hu,funext (fun i => ?_)⟩
    change eval (T u) (p i) = _
    rw [hp]
    change A (T.symm (T u)) i = _
    rw [T.symm_apply_apply]
  · rintro ⟨v,hv,rfl⟩
    exact ⟨I v,hv,funext (fun i => (hp v i).symm)⟩

end Erdos1083.QuadricCore
