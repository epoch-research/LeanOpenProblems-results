import Mathlib

/-!
# The degree and roots of a cleared rational shift

`F : k[S][Y]`, `a = S - u`, `l = deg_Y F`. The polynomial `clearedShift u F`
is `a^l F(S,V + 1/a)` before swapping variables. After swapping, `sectionPoly`
embeds the coefficient ring `k[V]` into `k(V)`, leaving `S` as the polynomial variable.
The degree formula holds in all characteristics. Counting distinct roots additionally
requires separability and a field in which the section splits.
-/

set_option autoImplicit false
noncomputable section

namespace Erdos104.GenericSection8
open Polynomial
open scoped Polynomial.Bivariate

variable {k : Type*} [Field k]

/-- Clear the denominator in the substitution `Y = V + 1/(S-u)`. -/
def clearedShift (u : k) (F : k[X][Y]) : k[X][Y] :=
  let a : k[X] := X - C u
  ∑ i ∈ Finset.range (F.natDegree + 1),
    C (F.coeff i * a ^ (F.natDegree - i)) * (C a * X + 1) ^ i

/-- Read `G(S,V)` as a univariate polynomial in `S` over `k(V)`. -/
def sectionPoly (G : k[X][Y]) : (RatFunc k)[X] :=
  (Bivariate.swap G).map (algebraMap k[X] (RatFunc k))

@[simp] theorem clearedShift_C (u : k) (f : k[X]) : clearedShift u (C f) = C f := by
  simp [clearedShift]

/-! ## The top coefficient in `S` -/

private lemma coeff_coeff_swap (F : k[X][Y]) (n i : ℕ) :
    ((Bivariate.swap F).coeff n).coeff i = (F.coeff i).coeff n := by
  induction F using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, coeff_add, hp, hq]
  | monomial j p =>
    rw [Bivariate.swap_monomial, coeff_mul_C, coeff_map, C_mul_X_pow_eq_monomial]
    by_cases h : j = i <;> simp [coeff_monomial, h]

private lemma coeff_degree_bound (F : k[X][Y]) (i : ℕ) :
    ((F.coeff i).map (C : k →+* k[X])).natDegree ≤ (Bivariate.swap F).natDegree := by
  apply natDegree_map_le.trans
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  rw [← coeff_coeff_swap, coeff_eq_zero_of_natDegree_lt hn, coeff_zero]

private lemma swap_coeff_as_sum (F : k[X][Y]) (n : ℕ) :
    (Bivariate.swap F).coeff n = ∑ i ∈ Finset.range (F.natDegree + 1),
      C ((F.coeff i).coeff n) * X ^ i := by
  conv_lhs => rw [F.as_sum_range]
  simp only [map_sum, Bivariate.swap_monomial, finsetSum_coeff, coeff_mul_C, coeff_map]

-- After swapping, the weight of the i-th term has S-degree at most l,
-- and its coefficient at S^l is V^i (including i = 0 and l = 0).
private def weight (u : k) (l i : ℕ) : k[X][Y] :=
  let b : k[X][Y] := X - C (C u)
  b ^ (l - i) * (b * C X + 1) ^ i

private lemma weight_top (u : k) {l i : ℕ} (hi : i ≤ l) :
    (weight u l i).natDegree ≤ l ∧ (weight u l i).coeff l = X ^ i := by
  let b : k[X][Y] := X - C (C u)
  let c : k[X][Y] := b * C X + 1
  have hb : b.natDegree ≤ 1 := natDegree_X_sub_C_le _
  have hc : c.natDegree ≤ 1 :=
    natDegree_add_le_of_degree_le ((natDegree_mul_C_le _ _).trans hb) (by simp)
  have hb' : (b ^ (l - i)).natDegree ≤ l - i := by
    simpa only [Nat.mul_one] using natDegree_pow_le_of_le (l - i) hb
  have hc' : (c ^ i).natDegree ≤ i := by
    simpa only [Nat.mul_one] using natDegree_pow_le_of_le i hc
  have top (p : k[X][Y]) (hp : p.natDegree ≤ 1) (m : ℕ) :
      (p ^ m).coeff m = p.coeff 1 ^ m := by
    simpa only [Nat.mul_one] using coeff_pow_of_natDegree_le (m := m) hp
  change (b ^ (l - i) * c ^ i).natDegree ≤ l ∧ (b ^ (l - i) * c ^ i).coeff l = X ^ i
  constructor
  · simpa only [Nat.sub_add_cancel hi] using natDegree_mul_le_of_le hb' hc'
  · calc
      _ = (b ^ (l - i)).coeff (l - i) * (c ^ i).coeff i := by
        simpa only [Nat.sub_add_cancel hi] using coeff_mul_add_eq_of_natDegree_le hb' hc'
      _ = _ := by simp [top _ hb, top _ hc, b, c, coeff_mul_C, coeff_sub, coeff_one]

private lemma swap_clearedShift (u : k) (F : k[X][Y]) :
    Bivariate.swap (clearedShift u F) = ∑ i ∈ Finset.range (F.natDegree + 1),
      (F.coeff i).map C * weight u F.natDegree i := by
  simp [clearedShift, weight, Bivariate.swap_C, Bivariate.swap_Y, mul_assoc]

private lemma degree_top (u : k) (F : k[X][Y]) :
    (Bivariate.swap (clearedShift u F)).natDegree ≤ (Bivariate.swap F).natDegree + F.natDegree ∧
    (Bivariate.swap (clearedShift u F)).coeff ((Bivariate.swap F).natDegree + F.natDegree) =
      (Bivariate.swap F).leadingCoeff := by
  rw [swap_clearedShift]
  constructor
  · refine natDegree_sum_le_of_forall_le _ _ fun i hi ↦ ?_
    exact natDegree_mul_le_of_le (coeff_degree_bound F i)
      (weight_top u (Nat.le_of_lt_succ (Finset.mem_range.mp hi))).1
  · rw [finsetSum_coeff, ← coeff_natDegree, swap_coeff_as_sum F]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hw := weight_top u (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
    rw [coeff_mul_add_eq_of_natDegree_le (coeff_degree_bound F i) hw.1, hw.2, coeff_map]

/-- The exact `S`-degree. The equality hypothesis also accepts the defining finite sum. -/
theorem natDegree_swap_of_eq_clearedShift {u : k} {F G : k[X][Y]} (hG : G = clearedShift u F)
    (hF : F ≠ 0) : (Bivariate.swap G).natDegree = (Bivariate.swap F).natDegree + F.natDegree := by
  subst G
  obtain ⟨hdeg, htop⟩ := degree_top u F
  apply natDegree_eq_of_le_of_coeff_ne_zero hdeg
  rw [htop, ne_eq, leadingCoeff_eq_zero, EmbeddingLike.map_eq_zero_iff]
  exact hF

/-- In fact the leading `S` coefficient, as a polynomial in `V`, is unchanged. -/
theorem leadingCoeff_swap_of_eq_clearedShift {u : k} {F G : k[X][Y]} (hG : G = clearedShift u F)
    (hF : F ≠ 0) : (Bivariate.swap G).leadingCoeff = (Bivariate.swap F).leadingCoeff := by
  rw [← coeff_natDegree, natDegree_swap_of_eq_clearedShift hG hF, hG]
  exact (degree_top u F).2

/-- Embedding coefficients into `k(V)` does not alter the degree. -/
theorem natDegree_sectionPoly {u : k} {F G : k[X][Y]} (hG : G = clearedShift u F) (hF : F ≠ 0) :
    (sectionPoly G).natDegree = (Bivariate.swap F).natDegree + F.natDegree :=
  (natDegree_map_eq_of_injective (RatFunc.algebraMap_injective k) _).trans
    (natDegree_swap_of_eq_clearedShift hG hF)

/-! ## Evaluation and the rational characterization of the cleared shift -/

section Evaluation
variable {B : Type*} [CommRing B]

/-- Specializing `a` to zero leaves only the top outer coefficient of `F`. -/
theorem eval₂_clearedShift_of_zero (u : k) (F : k[X][Y]) (φ : k[X] →+* B) (v : B)
    (h : φ (X - C u) = 0) : (clearedShift u F).eval₂ φ v = φ F.leadingCoeff := by
  simp only [clearedShift, eval₂_finsetSum, eval₂_mul, eval₂_add, eval₂_pow, eval₂_X, eval₂_one,
    eval₂_C, map_mul, map_pow, h, zero_mul, zero_add, one_pow, mul_one, Finset.sum_range_succ,
    Nat.sub_self, pow_zero, coeff_natDegree]
  rw [Finset.sum_eq_zero, zero_add]
  intro i hi
  rw [zero_pow (by have := Finset.mem_range.mp hi; omega : F.natDegree - i ≠ 0), mul_zero]

/-- The shift identity after any specialization where `a` admits inverse `z`.
The target may be a polynomial ring, so this gives a polynomial identity, not just values. -/
theorem eval₂_clearedShift_of_mul_eq_one (u : k) (F : k[X][Y]) (φ : k[X] →+* B) (v z : B)
    (hz : φ (X - C u) * z = 1) :
    (clearedShift u F).eval₂ φ v = φ (X - C u) ^ F.natDegree * F.eval₂ φ (v + z) := by
  have hlin : φ (X - C u) * v + 1 = φ (X - C u) * (v + z) := by rw [mul_add, hz]
  rw [eval₂_eq_sum_range (p := F), Finset.mul_sum]
  simp only [clearedShift, eval₂_finsetSum, eval₂_mul, eval₂_add, eval₂_pow, eval₂_X, eval₂_one,
    eval₂_C, map_mul, map_pow, hlin, mul_pow]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have he := Nat.sub_add_cancel (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
  calc
    _ = φ (X - C u) ^ (F.natDegree - i + i) * (φ (F.coeff i) * (v + z) ^ i) := by
      rw [pow_add]; ring
    _ = _ := by rw [he]

/-- The outside evaluation of `swap` is the two-variable evaluation with the variables exchanged. -/
theorem eval₂_swap (φ : k[X] →+* B) (s : B) (P : k[X][Y]) :
    (Bivariate.swap P).eval₂ φ s = P.eval₂ (eval₂RingHom (φ.comp C) s) (φ X) := by
  have h : (eval₂RingHom φ s).comp Bivariate.swap.toRingHom =
      eval₂RingHom (eval₂RingHom (φ.comp C) s) (φ X) := by
    ext <;> simp [Bivariate.swap_X, Bivariate.swap_Y, Bivariate.swap_C_C]
  exact DFunLike.congr_fun h P

/-- Exact value at the putative pole, before or after any coefficient specialization. -/
theorem eval₂_swap_at_u {u : k} {F G : k[X][Y]} (hG : G = clearedShift u F) (φ : k[X] →+* B) :
    (Bivariate.swap G).eval₂ φ (φ (C u)) = φ (C (F.leadingCoeff.eval u)) := by
  rw [hG, eval₂_swap, eval₂_clearedShift_of_zero]
  · exact eval₂_hom (φ.comp C) u
  · simp

end Evaluation

/-- The exact identity in `k(S)[V]` in the original variable order. -/
theorem map_clearedShift (u : k) (F : k[X][Y]) :
    let j := algebraMap k[X] (RatFunc k)
    let d := j (X - C u)
    (clearedShift u F).map j = C (d ^ F.natDegree) * (F.map j).comp (X + C d⁻¹) := by
  let j := algebraMap k[X] (RatFunc k)
  let d := j (X - C u)
  have hd : d ≠ 0 := RatFunc.algebraMap_ne_zero (X_sub_C_ne_zero u)
  have hz : (C.comp j) (X - C u) * C d⁻¹ = (1 : (RatFunc k)[X]) := by
    change C d * C d⁻¹ = 1
    rw [← C_mul, mul_inv_cancel₀ hd, C_1]
  simpa only [← eval₂_map, eval₂_C_X, RingHom.comp_apply, ← C_pow, comp] using
    eval₂_clearedShift_of_mul_eq_one u F (C.comp j) X (C d⁻¹) hz

/-- A polynomial known only by the rational shift identity is the finite-sum cleared shift. -/
theorem eq_clearedShift_iff {u : k} {F G : k[X][Y]} :
    let j := algebraMap k[X] (RatFunc k)
    let d := j (X - C u)
    G = clearedShift u F ↔ G.map j = C (d ^ F.natDegree) * (F.map j).comp (X + C d⁻¹) := by
  dsimp only
  rw [← map_clearedShift u F]
  exact (Polynomial.map_injective _ (RatFunc.algebraMap_injective k)).eq_iff.symm

/-- Over the generic coefficient field, evaluation at `u` is the constant `F.leadingCoeff(u)`. -/
theorem eval_sectionPoly_at_u {u : k} {F G : k[X][Y]} (hG : G = clearedShift u F) :
    (sectionPoly G).eval (RatFunc.C u) = RatFunc.C (F.leadingCoeff.eval u) := by
  rw [sectionPoly, eval_map]
  exact eval₂_swap_at_u hG (algebraMap k[X] (RatFunc k))

theorem eval_sectionPoly_at_u_ne_zero {u : k} {F G : k[X][Y]} (hG : G = clearedShift u F)
    (hu : F.leadingCoeff.eval u ≠ 0) : (sectionPoly G).eval (RatFunc.C u) ≠ 0 := by
  rw [eval_sectionPoly_at_u hG]
  simpa only [map_zero] using RatFunc.C_injective.ne hu

/-! ## The root equation over an arbitrary coefficient overfield -/

section Overfield
variable {K : Type*} [Field K] {u : k} {F G : k[X][Y]}

/-- `ι` sends the coefficient variable `V` to `ι X`. No injectivity assumption on `ι`
is needed for the specialization formula. -/
theorem eval₂_swap_away (hG : G = clearedShift u F) (ι : k[X] →+* K) {s : K} (hs : s ≠ ι (C u)) :
    (Bivariate.swap G).eval₂ ι s = (s - ι (C u)) ^ F.natDegree *
      F.eval₂ (eval₂RingHom (ι.comp C) s) (ι X + (s - ι (C u))⁻¹) := by
  rw [hG, eval₂_swap]
  have hd : eval₂RingHom (ι.comp C) s (X - C u) = s - ι (C u) := by simp
  simpa only [hd] using eval₂_clearedShift_of_mul_eq_one u F (eval₂RingHom (ι.comp C) s)
    (ι X) (s - ι (C u))⁻¹ (by rw [hd, mul_inv_cancel₀ (sub_ne_zero.mpr hs)])

/-- No spurious pole root: the section vanishes exactly at the shifted solutions of `F = 0`. -/
theorem eval₂_swap_eq_zero_iff (hG : G = clearedShift u F) (hu : F.leadingCoeff.eval u ≠ 0)
    (ι : k[X] →+* K) (s : K) :
    (Bivariate.swap G).eval₂ ι s = 0 ↔ s ≠ ι (C u) ∧
      F.eval₂ (eval₂RingHom (ι.comp C) s) (ι X + (s - ι (C u))⁻¹) = 0 := by
  by_cases hs : s = ι (C u)
  · subst s
    have hval : ι (C (F.leadingCoeff.eval u)) ≠ 0 := by
      simpa only [RingHom.comp_apply, map_zero] using (ι.comp C).injective.ne hu
    simp [eval₂_swap_at_u hG, hval]
  · rw [eval₂_swap_away hG ι hs]
    simp [hs, sub_ne_zero.mpr hs]

/-- Equivalent two-equation form, without division. -/
theorem eval₂_swap_eq_zero_iff_exists (hG : G = clearedShift u F) (hu : F.leadingCoeff.eval u ≠ 0)
    (ι : k[X] →+* K) (s : K) :
    (Bivariate.swap G).eval₂ ι s = 0 ↔
      ∃ w : K, (s - ι (C u)) * (w - ι X) = 1 ∧ F.eval₂ (eval₂RingHom (ι.comp C) s) w = 0 := by
  rw [eval₂_swap_eq_zero_iff hG hu]
  constructor
  · rintro ⟨hs, hw⟩
    exact ⟨_, by rw [add_sub_cancel_left, mul_inv_cancel₀ (sub_ne_zero.mpr hs)], hw⟩
  · rintro ⟨w, h, hw⟩
    have hd : s - ι (C u) ≠ 0 := fun he ↦ zero_ne_one (by simpa only [he, zero_mul] using h)
    have he : w - ι X = (s - ι (C u))⁻¹ := by
      calc
        _ = (s - ι (C u))⁻¹ * ((s - ι (C u)) * (w - ι X)) := by rw [← mul_assoc, inv_mul_cancel₀ hd, one_mul]
        _ = _ := by rw [h, mul_one]
    exact ⟨sub_ne_zero.mp hd, by rwa [show ι X + (s - ι (C u))⁻¹ = w by rw [← he]; abel]⟩

/-- Version directly for the polynomial over `k(V)` and any embedding into a field. -/
theorem eval₂_sectionPoly_eq_zero_iff (hG : G = clearedShift u F) (hu : F.leadingCoeff.eval u ≠ 0)
    (j : RatFunc k →+* K) (s : K) :
    (sectionPoly G).eval₂ j s = 0 ↔ s ≠ j (RatFunc.C u) ∧
      F.eval₂ (eval₂RingHom (j.comp RatFunc.C) s) (j RatFunc.X + (s - j (RatFunc.C u))⁻¹) = 0 := by
  rw [sectionPoly, eval₂_map]
  exact eval₂_swap_eq_zero_iff hG hu (j.comp (algebraMap k[X] (RatFunc k))) s

/-- Actual root-set membership over an arbitrary field extension of `k(V)`. -/
theorem mem_sectionPoly_rootSet_iff [Algebra (RatFunc k) K] (hG : G = clearedShift u F)
    (hu : F.leadingCoeff.eval u ≠ 0) (s : K) :
    let j := algebraMap (RatFunc k) K
    s ∈ (sectionPoly G).rootSet K ↔ s ≠ j (RatFunc.C u) ∧
      F.eval₂ (eval₂RingHom (j.comp RatFunc.C) s) (j RatFunc.X + (s - j (RatFunc.C u))⁻¹) = 0 := by
  have hn : sectionPoly G ≠ 0 := fun h ↦ eval_sectionPoly_at_u_ne_zero hG hu (by simp [h])
  exact (mem_rootSet_of_ne hn).trans (eval₂_sectionPoly_eq_zero_iff hG hu _ s)

/-- In a compatible `k`-algebra tower, express the same root criterion using the ordinary
bivariate algebra evaluation `F(s,w)`. -/
theorem mem_sectionPoly_rootSet_iff_aevalAeval [Algebra (RatFunc k) K] [Algebra k K]
    [IsScalarTower k (RatFunc k) K] (hG : G = clearedShift u F) (hu : F.leadingCoeff.eval u ≠ 0)
    (s : K) : s ∈ (sectionPoly G).rootSet K ↔ s ≠ algebraMap k K u ∧
      aevalAeval s (algebraMap (RatFunc k) K RatFunc.X + (s - algebraMap k K u)⁻¹) F = 0 := by
  have hmap : (algebraMap (RatFunc k) K).comp RatFunc.C = algebraMap k K :=
    (IsScalarTower.algebraMap_eq k (RatFunc k) K).symm
  have hconst := DFunLike.congr_fun hmap u
  change algebraMap (RatFunc k) K (RatFunc.C u) = algebraMap k K u at hconst
  have ev (w : K) : eval₂RingHom (eval₂RingHom (algebraMap k K) s) w =
      (aevalAeval s w : k[X][Y] →ₐ[k] K).toRingHom := by ext <;> simp
  have h := mem_sectionPoly_rootSet_iff hG hu s
  dsimp only at h
  rw [h, hconst, hmap]
  exact and_congr_right' (congrArg (· = 0) (DFunLike.congr_fun (ev _) F)).to_iff

end Overfield

/-! ## Distinct simple roots: a splitting hypothesis and a separability hypothesis -/

/-- For positive `S`-degree, one may instead supply irreducibility in the bivariate ring. -/
theorem irreducible_sectionPoly {G : k[X][Y]} (hirr : Irreducible G)
    (hdeg : (Bivariate.swap G).natDegree ≠ 0) : Irreducible (sectionPoly G) := by
  have hs : Irreducible (Bivariate.swap G) := hirr.map Bivariate.swap
  exact ((hs.isPrimitive hdeg).irreducible_iff_irreducible_map_fraction_map).mp hs

section Roots
variable {K : Type*} [Field K] [Algebra (RatFunc k) K] {u : k} {F G : k[X][Y]}

/-- Over *any* extension, every root that exists is simple if the section is separable. -/
theorem rootMultiplicity_sectionPoly (hsep : (sectionPoly G).Separable) {s : K}
    (hs : s ∈ (sectionPoly G).rootSet K) :
    rootMultiplicity s ((sectionPoly G).map (algebraMap (RatFunc k) K)) = 1 := by
  apply le_antisymm (rootMultiplicity_le_one_of_separable hsep.map s)
  apply rootMultiplicity_pos'.mpr
  simpa only [IsRoot.def, eval_map_algebraMap] using mem_rootSet'.mp hs

/-- A separable section has exactly `r + l` distinct roots in any field where it splits,
and each has multiplicity one. No pole-avoidance hypothesis is needed for the count. -/
theorem distinct_simple_roots (hG : G = clearedShift u F) (hF : F ≠ 0)
    (hsep : (sectionPoly G).Separable)
    (hsplit : ((sectionPoly G).map (algebraMap (RatFunc k) K)).Splits) :
    Fintype.card ((sectionPoly G).rootSet K) = (Bivariate.swap F).natDegree + F.natDegree ∧
      ∀ s ∈ (sectionPoly G).rootSet K,
        rootMultiplicity s ((sectionPoly G).map (algebraMap (RatFunc k) K)) = 1 :=
  ⟨(card_rootSet_eq_natDegree hsep hsplit).trans (natDegree_sectionPoly hG hF),
    fun _ hs ↦ rootMultiplicity_sectionPoly hsep hs⟩

/-- With irreducibility supplied, the nonzero-derivative condition is both necessary and
sufficient for the full distinct-root count in a splitting overfield. -/
theorem card_rootSet_iff_derivative_ne_zero (hG : G = clearedShift u F) (hF : F ≠ 0)
    (hirr : Irreducible (sectionPoly G))
    (hsplit : ((sectionPoly G).map (algebraMap (RatFunc k) K)).Splits) :
    Fintype.card ((sectionPoly G).rootSet K) = (Bivariate.swap F).natDegree + F.natDegree ↔
      (sectionPoly G).derivative ≠ 0 := by
  rw [← natDegree_sectionPoly hG hF, card_rootSet_eq_natDegree_iff_of_splits hirr.ne_zero hsplit,
    separable_iff_derivative_ne_zero hirr]

/-- In characteristic zero the supplied irreducibility suffices in a splitting overfield. -/
theorem distinct_simple_roots_of_irreducible [CharZero k] (hG : G = clearedShift u F) (hF : F ≠ 0)
    (hirr : Irreducible (sectionPoly G))
    (hsplit : ((sectionPoly G).map (algebraMap (RatFunc k) K)).Splits) :
    Fintype.card ((sectionPoly G).rootSet K) = (Bivariate.swap F).natDegree + F.natDegree ∧
      ∀ s ∈ (sectionPoly G).rootSet K,
        rootMultiplicity s ((sectionPoly G).map (algebraMap (RatFunc k) K)) = 1 :=
  distinct_simple_roots hG hF hirr.separable hsplit

/-- In particular, in any algebraically closed overfield in characteristic zero. -/
theorem distinct_simple_roots_of_isAlgClosed [CharZero k] [IsAlgClosed K]
    (hG : G = clearedShift u F) (hF : F ≠ 0) (hirr : Irreducible (sectionPoly G)) :
    Fintype.card ((sectionPoly G).rootSet K) = (Bivariate.swap F).natDegree + F.natDegree ∧
      ∀ s ∈ (sectionPoly G).rootSet K,
        rootMultiplicity s ((sectionPoly G).map (algebraMap (RatFunc k) K)) = 1 :=
  distinct_simple_roots_of_irreducible hG hF hirr (IsAlgClosed.splits _)

end Roots

/-! ## Why irreducibility alone does not suffice in arbitrary characteristic -/

section Counterexample
local notation "k₂" => RatFunc (ZMod 2)

/-- Over `k = 𝔽₂(t)`, take `F(S,Y) = S² - t` and `u = 0`. The section satisfies the
nonvanishing assumption and is irreducible of degree two, but does not have two distinct
roots even in its own splitting field. -/
theorem inseparable_section_example :
    ∃ F : k₂[X][Y], F ≠ 0 ∧ F.leadingCoeff.eval 0 ≠ 0 ∧
      let P := sectionPoly (clearedShift 0 F)
      Irreducible P ∧ P.natDegree = 2 ∧ Fintype.card (P.rootSet P.SplittingField) ≠ 2 := by
  let f : k₂[X] := X ^ 2 - C RatFunc.X
  have hi : Irreducible f := by
    apply X_pow_sub_C_irreducible_of_prime Nat.prime_two
    intro b hb
    have h : b ≠ 0 := fun he ↦ RatFunc.X_ne_zero (by simpa [he] using hb.symm)
    have hd := congrArg RatFunc.intDegree hb
    rw [pow_two, RatFunc.intDegree_mul h h, RatFunc.intDegree_X] at hd
    omega
  let F : k₂[X][Y] := C f
  let P := sectionPoly (clearedShift 0 F)
  have hp : P = X ^ 2 - C (RatFunc.C (RatFunc.X : k₂)) := by
    simp only [P, F, f, clearedShift_C, sectionPoly, Bivariate.swap_C, Polynomial.map_sub,
      Polynomial.map_pow, map_C, map_X, RatFunc.algebraMap_C]
  have hd : P.natDegree = 2 := hp ▸ natDegree_X_pow_sub_C
  have hiP : Irreducible P := by
    apply irreducible_sectionPoly
    · rw [show clearedShift 0 F = C f from clearedShift_C 0 f]
      exact (prime_C_iff.mpr hi.prime).irreducible
    · rw [← natDegree_map_eq_of_injective (RatFunc.algebraMap_injective k₂)
        (Bivariate.swap (clearedShift 0 F))]
      change P.natDegree ≠ 0
      omega
  have hD : P.derivative = 0 := by
    have h2 : (2 : RatFunc k₂) = 0 := CharP.cast_eq_zero _ 2
    rw [hp, derivative_sub, derivative_C, sub_zero, derivative_X_sq, h2, C_0, zero_mul]
  refine ⟨F, fun h ↦ hi.ne_zero (C_eq_zero.mp h), ?_, hiP, hd, fun hcard ↦ ?_⟩
  · change (C f : k₂[X][Y]).leadingCoeff.eval 0 ≠ 0
    rw [leadingCoeff_C]
    simp [f, RatFunc.X_ne_zero]
  · have hsep := (card_rootSet_eq_natDegree_iff_of_splits hiP.ne_zero (SplittingField.splits P)).mp
        (hcard.trans hd.symm)
    exact (separable_iff_derivative_ne_zero hiP).mp hsep hD

end Counterexample

end Erdos104.GenericSection8
