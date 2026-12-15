import Submission.Cu.OrbitCurve

/-! Substitution into the equation of a center along the hyperbola of the vertex.
The coefficient at infinity reads off the leading X-coefficient of the curve, and
the value at the pole reads off its leading Y-coefficient. -/
noncomputable section
namespace Erdos104.Cu.Orbit
open Polynomial Polynomial.Bivariate

variable {K : Type} [Field K] {k : Subfield K} {p : Pt K} {x y : K} {F : k[X][Y]}

private def weight (p : Pt K) (d i : ℕ) : K[X] :=
  (C p.2 * (X - C p.1) + 1) ^ i * (X - C p.1) ^ (d - i)

/-- `(X-p₁)^d * F(X, p₂+1/(X-p₁))`, with `d = deg_Y F`. -/
def poly (p : Pt K) (F : k[X][Y]) : K[X] :=
  ∑ i ∈ Finset.range (F.natDegree + 1),
    (F.coeff i).map (algebraMap k K) * weight p F.natDegree i

private theorem swap_coeff (F : k[X][Y]) (i j : ℕ) :
    ((swap F).coeff i).coeff j = (F.coeff j).coeff i := by
  induction F using Polynomial.induction_on' with
  | add f g hf hg => rw [map_add, coeff_add, coeff_add, hf, hg, coeff_add, coeff_add]
  | monomial n r =>
    induction r using Polynomial.induction_on' with
    | add f g hf hg => rw [map_add, map_add, coeff_add, coeff_add, hf, hg, coeff_add, coeff_add]
    | monomial m r =>
      rw [swap_monomial_monomial]
      by_cases h : n = j <;> by_cases h' : m = i <;> simp [coeff_monomial, h, h']

private theorem coeff_deg (F : k[X][Y]) (i : ℕ) : (F.coeff i).natDegree ≤ (swap F).natDegree := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rw [← swap_coeff, coeff_eq_zero_of_natDegree_lt hj, coeff_zero]

private theorem leading_deg (F : k[X][Y]) : (swap F).leadingCoeff.natDegree ≤ F.natDegree := by
  simpa only [swap_swap_apply, coeff_natDegree] using coeff_deg (swap F) (swap F).natDegree

private theorem linear_pow {P : K[X]} (h : P.natDegree ≤ 1) (n : ℕ) :
    (P ^ n).natDegree ≤ n ∧ (P ^ n).coeff n = (P.coeff 1) ^ n := by
  simpa only [Nat.mul_one] using And.intro (natDegree_pow_le_of_le n h)
    (coeff_pow_of_natDegree_le (m := n) h)

private theorem weight_top (p : Pt K) {d i : ℕ} (hi : i ≤ d) :
    (weight p d i).natDegree ≤ d ∧ (weight p d i).coeff d = p.2 ^ i := by
  have h : (X - C p.1).natDegree ≤ 1 := (natDegree_X_sub_C _).le
  have h' : (C p.2 * (X - C p.1) + 1).natDegree ≤ 1 := by
    exact (natDegree_add_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans h)
      (by rw [natDegree_one]; omega))
  obtain ⟨hN, hc⟩ := linear_pow h' i
  obtain ⟨hD, he⟩ := linear_pow h (d - i)
  have ht := coeff_mul_add_eq_of_natDegree_le hN hD
  rw [Nat.add_sub_of_le hi, hc, he] at ht
  refine ⟨(natDegree_mul_le_of_le hN hD).trans_eq (Nat.add_sub_of_le hi), ?_⟩
  simpa [weight, coeff_C_mul, coeff_sub, coeff_C, coeff_one] using ht

private theorem poly_top (p : Pt K) (F : k[X][Y]) :
    (poly p F).coeff ((swap F).natDegree + F.natDegree) = aeval p.2 (swap F).leadingCoeff := by
  rw [poly, finsetSum_coeff, aeval_def, eval₂_eq_sum_range' _ (Nat.lt_succ_of_le (leading_deg F))]
  apply Finset.sum_congr rfl
  intro i hi
  obtain ⟨hd, hc⟩ := weight_top p (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
  have he : ((F.coeff i).map (algebraMap k K)).natDegree ≤ (swap F).natDegree :=
    natDegree_map_le.trans (coeff_deg F i)
  rw [coeff_mul_add_eq_of_natDegree_le he hd, hc, coeff_map, leadingCoeff, swap_coeff]

theorem poly_degree (hp : ¬ Alg k p.2) (hF : F ≠ 0) :
    (poly p F).natDegree = (swap F).natDegree + F.natDegree := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · apply natDegree_sum_le_of_forall_le
    intro i hi
    exact natDegree_mul_le_of_le (natDegree_map_le.trans (coeff_deg F i))
      (weight_top p (Nat.le_of_lt_succ (Finset.mem_range.mp hi))).1
  · rw [poly_top]
    exact fun h ↦ hp ⟨_, leadingCoeff_ne_zero.mpr ((map_ne_zero_iff swap swap.injective).mpr hF), h⟩

theorem poly_pole (hp : ¬ Alg k p.1) (hF : F ≠ 0) : eval p.1 (poly p F) ≠ 0 := by
  rw [poly, eval_finsetSum, Finset.sum_eq_single_of_mem F.natDegree (by simp)]
  · simp only [weight, eval_mul, eval_add, eval_pow, eval_sub, eval_C, eval_X, eval_one,
      sub_self, mul_zero, zero_add, one_pow, Nat.sub_self, pow_zero, mul_one, eval_map]
    exact fun h ↦ hp ⟨_, leadingCoeff_ne_zero.mpr hF, h⟩
  · intro i hi hne
    have hlt := (Nat.le_of_lt_succ (Finset.mem_range.mp hi)).lt_of_ne hne
    simp [weight, zero_pow (Nat.sub_pos_of_lt hlt).ne']

theorem poly_ne (hp : ¬ Alg k p.1) (hF : F ≠ 0) : poly p F ≠ 0 := by
  intro h
  exact poly_pole hp hF (by rw [h, eval_zero])

/-- Evaluation formula, also allowing a deformation of `p₂` independent of the
coordinates `(x,y)`. This form will be used to prove that all roots are simple. -/
theorem poly_base_change {S : Type} [CommRing S] (σ τ : K →+* S)
    (hk : ∀ z ∈ k, σ z = τ z) (h1 : σ p.1 = τ p.1) (hi : onC (x,y) p) (F : k[X][Y]) :
    eval₂ σ (τ x) (poly p F) = τ ((x - p.1) ^ F.natDegree) *
      eval₂ τ (τ y + (σ p.2 - τ p.2)) (fiber x F) := by
  have hmap : σ.comp (algebraMap k K) = τ.comp (algebraMap k K) :=
    RingHom.ext fun r ↦ hk _ r.2
  have hcoeff (r : k[X]) : eval₂ σ (τ x) (r.map (algebraMap k K)) = τ (aeval x r) := by
    rw [eval₂_map, hmap, aeval_def, hom_eval₂]
  have hw : σ p.2 * (τ x - τ p.1) + 1 =
      (τ y + (σ p.2 - τ p.2)) * (τ x - τ p.1) := by
    have hh := congrArg τ (show (p.1 - x) * (p.2 - y) = 1 from hi)
    rw [map_mul, map_sub, map_sub, map_one] at hh
    linear_combination -hh
  have hd : (fiber x F).natDegree < F.natDegree + 1 := Nat.lt_succ_of_le natDegree_map_le
  rw [poly, eval₂_finsetSum, eval₂_eq_sum_range' τ hd, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hir
  have hil := Nat.le_of_lt_succ (Finset.mem_range.mp hir)
  rw [eval₂_mul, hcoeff, fiber, coeff_map]
  simp only [weight, eval₂_mul, eval₂_pow, eval₂_add, eval₂_C, eval₂_X, eval₂_sub, eval₂_one,
    h1, hw, map_pow, map_sub, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, mul_pow]
  have hpow : (τ x - τ p.1) ^ i * (τ x - τ p.1) ^ (F.natDegree - i) =
      (τ x - τ p.1) ^ F.natDegree := by rw [← pow_add, Nat.add_sub_of_le hil]
  rw [mul_assoc (_ ^ i), hpow]
  ring

theorem poly_eval (hi : onC (x,y) p) (F : k[X][Y]) :
    eval x (poly p F) = (x - p.1) ^ F.natDegree * ev k x y F := by
  rw [ev_eval]
  simpa only [RingHom.id_apply, eval₂_id, sub_self, add_zero] using
    poly_base_change (RingHom.id K) (RingHom.id K) (fun _ _ ↦ rfl) rfl hi F

theorem root_center (hp : ¬ Alg k p.1) (hF : F ≠ 0) (hr : eval x (poly p F) = 0) :
    ∃ y, onC (x,y) p ∧ ev k x y F = 0 := by
  have hx : x ≠ p.1 := by rintro rfl; exact poly_pole hp hF hr
  let y := p.2 - (p.1 - x)⁻¹
  have hi : onC (x,y) p := by
    change (p.1 - x) * (p.2 - y) = 1
    rw [show p.2 - y = (p.1 - x)⁻¹ from sub_sub_cancel _ _, mul_inv_cancel₀ (sub_ne_zero.mpr hx.symm)]
  rw [poly_eval hi] at hr
  exact ⟨y, hi, (mul_eq_zero.mp hr).resolve_left (pow_ne_zero _ (sub_ne_zero.mpr hx))⟩

end Erdos104.Cu.Orbit
