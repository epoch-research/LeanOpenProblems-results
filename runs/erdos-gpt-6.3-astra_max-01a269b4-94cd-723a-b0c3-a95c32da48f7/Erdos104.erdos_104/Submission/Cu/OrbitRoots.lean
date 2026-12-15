import Submission.Cu.OrbitPolynomial

/-! Separability and root counts.  Moving `p₂` by a formal parameter rules out
ramification: at a multiple root the first-order term would have to vanish. -/
noncomputable section
namespace Erdos104.Cu.Orbit
open Polynomial
open scoped Polynomial.Bivariate

variable {K : Type} [Field K] {k : Subfield K} {x y : K} {a p : Pt K} {F : k[X][Y]}

private theorem linear_term (f : K[X]) (y : K) :
    PowerSeries.coeff 1 (eval₂ PowerSeries.C (PowerSeries.C y + PowerSeries.X) f) =
    eval y (derivative f) := by
  induction f using Polynomial.induction_on' with
  | add f g ihf ihg => rw [eval₂_add, map_add, ihf, ihg, map_add, eval_add]
  | monomial n a =>
    rw [eval₂_monomial, PowerSeries.coeff_C_mul, PowerSeries.coeff_one_pow, derivative_monomial,
      eval_monomial]
    simp
    ring

private theorem double_zero {P : K[X]} {σ : K →+* PowerSeries K}
    (h0 : ∀ z, PowerSeries.constantCoeff (σ z) = z) (hd : (X - C x)^2 ∣ P) :
    PowerSeries.coeff 1 (eval₂ σ (PowerSeries.C x) P) = 0 := by
  obtain ⟨q, rfl⟩ := hd
  rw [eval₂_mul, eval₂_pow, eval₂_sub, eval₂_X, eval₂_C, PowerSeries.coeff_one_mul,
    PowerSeries.coeff_one_pow]
  simp [h0]

theorem mem_roots {f : K[X]} (h : f ≠ 0) : x ∈ f.rootSet K ↔ eval x f = 0 := by
  rw [mem_rootSet_of_ne h, coe_aeval_eq_eval]

theorem count_roots [IsAlgClosed K] (f : K[X])
    (hs : ∀ x, eval x f = 0 → eval x (derivative f) ≠ 0) :
    (f.rootSet K).ncard = f.natDegree := by
  have hsep : f.Separable := by
    refine (isCoprime_iff_aeval_ne_zero_of_isAlgClosed K K f f.derivative).mpr ?_
    intro x
    rw [coe_aeval_eq_eval]
    exact or_iff_not_imp_left.mpr fun h ↦ hs x (not_not.mp h)
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  exact card_rootSet_eq_natDegree hsep (IsAlgClosed.splits _)

variable [CharZero K]

theorem poly_simple (hp : plane k p) (ha : Arc k a) (hF : Irreducible F)
    (hr : ev k a.1 a.2 F = 0) (x : K) (hx : eval x (poly p F) = 0) :
    eval x (derivative (poly p F)) ≠ 0 := by
  obtain ⟨y, hi, hs⟩ := root_center hp.1 hF.ne_zero hx
  have ht := fst_generic hp ha hF hr hi hs
  have hdy := fiber_deriv hF ht hs
  have hne : x - p.1 ≠ 0 := sub_ne_zero.mpr fun h ↦ poly_pole hp.1 hF.ne_zero (h ▸ hx)
  intro hd
  have hm : 2 ≤ (poly p F).rootMultiplicity x :=
    (one_lt_rootMultiplicity_iff_isRoot (poly_ne hp.1 hF.ne_zero)).mpr ⟨hx, hd⟩
  have hdiv := (pow_dvd_pow (X - C x) hm).trans ((poly p F).pow_rootMultiplicity_dvd x)
  -- Keep x fixed but deform the coefficients: p₂ goes to p₂ + T.
  obtain ⟨σ, h0, hk, h2⟩ := exists_deform _ _ hp.2
  have hz := double_zero h0 hdiv
  have hv := poly_base_change σ PowerSeries.C (k := k) (fun z h ↦ hk z (mem_k h))
    (hk _ (mem_s rfl)) hi F
  rw [hv, h2, add_sub_cancel_left, PowerSeries.coeff_C_mul, linear_term] at hz
  exact mul_ne_zero (pow_ne_zero _ hne) hdy hz

variable [IsAlgClosed K]

theorem poly_count (hp : plane k p) (ha : Arc k a) (hF : Irreducible F)
    (hr : ev k a.1 a.2 F = 0) :
    ((poly p F).rootSet K).ncard = F.natDegree + F.natDegree := by
  have ht : ¬ Alg k p.2 := by
    intro h
    apply hp.2
    exact (alg_iff_der _ _).mpr fun D hk ↦ (alg_iff_der _ _).mp h D (fun z h ↦ hk z (mem_k h))
  rw [count_roots _ (poly_simple hp ha hF hr), poly_degree ht hF.ne_zero, equal_degrees ha hF hr]

theorem fiber_count (hF : Irreducible F) (hx : ¬ Alg k x) :
    ((fiber x F).rootSet K).ncard = F.natDegree := by
  have hd : (fiber x F).natDegree = F.natDegree :=
    natDegree_map_eq_of_injective (f := (aeval (R := k) x).toRingHom)
      (transcendental_iff_injective.mp hx) _
  refine (count_roots _ ?_).trans hd
  intro y hy
  exact fiber_deriv hF hx (by rw [ev_eval]; exact hy)

end Erdos104.Cu.Orbit
