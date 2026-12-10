import Submission.Hyperbola
import Submission.RationalReduction

/-!
# Half-size extraction at arbitrary positive hyperbola characteristic

For any positive rational `N`, an injective positive rational family of length `2 * n + 1`
with rational off-diagonal roots of `(t i * t j)^2 + N` yields an `n`-point finite
integer-distance set in full general position. Unlike the full-size construction in
`Submission.Hyperbola`, this does not require `N` to be nonsquare.

Sort the parameters and let `q` be the median. If `q^4 ≤ N`, retain the first `n` parameters;
otherwise retain the last `n`. Every product of four retained parameters is respectively
strictly less or strictly greater than `N`, even if indices repeat. This excludes the circle
obstruction without choosing a fourth root. The original off-diagonal root conditions descend
along the selected index embedding, and a common dilation makes all distances integral.

These are sufficient criteria under explicit hypotheses, not assertions that suitable tuples
exist for unbounded cardinalities. There are no conditions on diagonal roots.
-/

open EuclideanGeometry
open scoped EuclideanGeometry

namespace Erdos213HyperbolaExtraction

open Erdos213Hyperbola

/-- A quartet whose parameter product is not `N` cannot be cospherical on the hyperbola. -/
lemma not_cospherical_point_of_product_ne {N a b c d : ℚ} (hN : 0 < N)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hprod : a * b * c * d ≠ N) :
    ¬ Cospherical ({point N a, point N b, point N c, point N d} : Set ℝ²) := by
  intro hcos
  have hN' : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have heq := product_eq_sq_of_cospherical (ne_of_gt (Real.sqrt_pos.mpr hN'))
    (by exact_mod_cast ne_of_gt ha) (by exact_mod_cast ne_of_gt hb)
    (by exact_mod_cast ne_of_gt hc) (by exact_mod_cast ne_of_gt hd)
    (by exact_mod_cast hab) (by exact_mod_cast hac) (by exact_mod_cast had)
    (by exact_mod_cast hbc) (by exact_mod_cast hbd) (by exact_mod_cast hcd) hcos
  rw [Real.sq_sqrt hN'.le] at heq
  apply hprod
  exact_mod_cast heq

/-- The hyperbola realization has the required rational-distance general position whenever
products of four pairwise distinct parameters avoid `N`. No nonsquare assumption is needed. -/
theorem realization_spec_of_product_ne {n : ℕ} {N : ℚ}
    {t : Fin n → ℚ} {w : Fin n → Fin n → ℚ}
    (hN : 0 < N) (ht : ∀ i, 0 < t i) (hinj : Function.Injective t)
    (hw : ∀ i j, i ≠ j → 0 ≤ w i j)
    (hsq : ∀ i j, i ≠ j → (w i j) ^ 2 = (t i * t j) ^ 2 + N)
    (hquartet : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l →
      j ≠ k → j ≠ l → k ≠ l → t i * t j * t k * t l ≠ N) :
    (realization N t).Finite ∧ (realization N t).ncard = n ∧
      NonTrilinear (realization N t) ∧
      (∀ Q : Set ℝ², Q ⊆ realization N t ∧ Q.ncard = 4 → ¬ Cospherical Q) ∧
      ((realization N t).Pairwise fun a b => dist a b ∈ Set.range (Rat.cast : ℚ → ℝ)) := by
  refine ⟨realization_finite N t, ?_, ?_, ?_, ?_⟩
  · have hreal : Function.Injective (fun i => point N (t i)) :=
      (point_injective N).comp hinj
    rw [realization, Set.ncard_range_of_injective hreal]
    simp
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _ ⟨k, rfl⟩ hij hjk hik
    exact not_collinear_point hN (ht i) (ht j) (ht k)
      (fun e => hij (congrArg (point N) e)) (fun e => hik (congrArg (point N) e))
      (fun e => hjk (congrArg (point N) e))
  · rintro Q ⟨hQ, hc⟩
    obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, rfl⟩ := Set.ncard_eq_four.mp hc
    obtain ⟨i, rfl⟩ := hQ (by simp : a ∈ ({a, b, c, d} : Set ℝ²))
    obtain ⟨j, rfl⟩ := hQ (by simp : b ∈ ({point N (t i), b, c, d} : Set ℝ²))
    obtain ⟨k, rfl⟩ := hQ
      (by simp : c ∈ ({point N (t i), point N (t j), c, d} : Set ℝ²))
    obtain ⟨l, rfl⟩ := hQ
      (by simp : d ∈ ({point N (t i), point N (t j), point N (t k), d} : Set ℝ²))
    apply not_cospherical_point_of_product_ne hN (ht i) (ht j) (ht k) (ht l)
      (fun e => hab (congrArg (point N) e)) (fun e => hac (congrArg (point N) e))
      (fun e => had (congrArg (point N) e)) (fun e => hbc (congrArg (point N) e))
      (fun e => hbd (congrArg (point N) e)) (fun e => hcd (congrArg (point N) e))
    exact hquartet i j k l
      (fun e => hab (congrArg (fun r => point N (t r)) e))
      (fun e => hac (congrArg (fun r => point N (t r)) e))
      (fun e => had (congrArg (fun r => point N (t r)) e))
      (fun e => hbc (congrArg (fun r => point N (t r)) e))
      (fun e => hbd (congrArg (fun r => point N (t r)) e))
      (fun e => hcd (congrArg (fun r => point N (t r)) e))
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hij
    have hij' : i ≠ j := fun e => hij (congrArg (fun r => point N (t r)) e)
    exact ⟨|t i - t j| * w i j / (t i * t j),
      (dist_point_eq hN (ht i) (ht j) (hw i j hij') (hsq i j hij')).symm⟩

private lemma mul_four_lt_mul_four {a b c d A B C D : ℚ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (haA : a < A) (hbB : b < B) (hcC : c < C) (hdD : d < D) :
    a * b * c * d < A * B * C * D := by
  have hab : a * b < A * B := mul_lt_mul haA hbB.le hb (ha.trans haA).le
  have hcd : c * d < C * D := mul_lt_mul hcC hdD.le hd (hc.trans hcC).le
  have h := mul_lt_mul hab hcd.le (mul_pos hc hd)
    (mul_pos (ha.trans haA) (hb.trans hbB)).le
  simpa only [mul_assoc] using h

/-- Among `2 * n + 1` distinct positive rational parameters, one can retain `n` such that
no product of four retained parameters equals `N`. This stronger conclusion allows repeated
indices and holds for arbitrary rational `N`, without root hypotheses. -/
theorem exists_half_product_ne {n : ℕ} (N : ℚ) {t : Fin (2 * n + 1) → ℚ}
    (ht : ∀ i, 0 < t i) (hinj : Function.Injective t) :
    ∃ e : Fin n ↪ Fin (2 * n + 1),
      ∀ i j k l, t (e i) * t (e j) * t (e k) * t (e l) ≠ N := by
  let σ := Tuple.sort t
  have hmono : StrictMono (t ∘ σ) :=
    (Tuple.monotone_sort t).strictMono_of_injective (hinj.comp σ.injective)
  let c : Fin (2 * n + 1) := ⟨n, by omega⟩
  let q : ℚ := t (σ c)
  have hq : 0 < q := ht _
  by_cases hqN : q ^ 4 ≤ N
  · let e : Fin n ↪ Fin (2 * n + 1) :=
      { toFun := fun i => σ ⟨i.val, by omega⟩
        inj' := by
          intro i j h
          exact Fin.ext (congrArg (fun r : Fin (2 * n + 1) => r.val) (σ.injective h)) }
    have hlt (i : Fin n) : t (e i) < q := by
      apply hmono
      exact i.isLt
    refine ⟨e, fun i j k l => ?_⟩
    have hprod : t (e i) * t (e j) * t (e k) * t (e l) < q ^ 4 := by
      convert mul_four_lt_mul_four (ht (e i)) (ht (e j)) (ht (e k)) (ht (e l))
        (hlt i) (hlt j) (hlt k) (hlt l) using 1
      ring
    exact ne_of_lt (hprod.trans_le hqN)
  · let e : Fin n ↪ Fin (2 * n + 1) :=
      { toFun := fun i => σ ⟨n + 1 + i.val, by omega⟩
        inj' := by
          intro i j h
          apply Fin.ext
          have hval := congrArg Fin.val (σ.injective h)
          dsimp at hval
          omega }
    have hlt (i : Fin n) : q < t (e i) := by
      apply hmono
      change n < n + 1 + i.val
      omega
    refine ⟨e, fun i j k l => ?_⟩
    have hprod : q ^ 4 < t (e i) * t (e j) * t (e k) * t (e l) := by
      convert mul_four_lt_mul_four hq hq hq hq (hlt i) (hlt j) (hlt k) (hlt l)
        using 1
      ring
    exact ne_of_gt ((lt_of_not_ge hqN).trans hprod)

/-- Off-diagonal rational pair roots at any positive characteristic give a half-size finite
rational-distance configuration in full general position. -/
theorem exists_rational_configuration_of_hypotheses {n : ℕ} {N : ℚ}
    {t : Fin (2 * n + 1) → ℚ} {w : Fin (2 * n + 1) → Fin (2 * n + 1) → ℚ}
    (hN : 0 < N) (ht : ∀ i, 0 < t i) (hinj : Function.Injective t)
    (hw : ∀ i j, i ≠ j → 0 ≤ w i j)
    (hsq : ∀ i j, i ≠ j → (w i j) ^ 2 = (t i * t j) ^ 2 + N) :
    ∃ S : Set ℝ², S.Finite ∧ S.ncard = n ∧ NonTrilinear S ∧
      (∀ Q : Set ℝ², Q ⊆ S ∧ Q.ncard = 4 → ¬ Cospherical Q) ∧
      (S.Pairwise fun a b => dist a b ∈ Set.range (Rat.cast : ℚ → ℝ)) := by
  obtain ⟨e, hprod⟩ := exists_half_product_ne N ht hinj
  refine ⟨realization N (t ∘ e), realization_spec_of_product_ne
    (w := fun i j => w (e i) (e j)) hN (fun i => ht (e i)) (hinj.comp e.injective)
    (fun i j hij => hw (e i) (e j) (e.injective.ne hij))
    (fun i j hij => hsq (e i) (e j) (e.injective.ne hij)) ?_⟩
  exact fun i j k l _ _ _ _ _ _ => hprod i j k l

/-- The integer-distance sufficient criterion at arbitrary positive rational characteristic.
Only `2 * n + 1` positive distinct parameters and off-diagonal roots are assumed; neither
nonsquareness of `N` nor any diagonal root condition is needed. The conclusion is the exact
finite integer-distance general-position assertion, including its cardinality `n`. -/
theorem exists_integer_configuration_of_hypotheses {n : ℕ} {N : ℚ}
    {t : Fin (2 * n + 1) → ℚ} {w : Fin (2 * n + 1) → Fin (2 * n + 1) → ℚ}
    (hN : 0 < N) (ht : ∀ i, 0 < t i) (hinj : Function.Injective t)
    (hw : ∀ i j, i ≠ j → 0 ≤ w i j)
    (hsq : ∀ i j, i ≠ j → (w i j) ^ 2 = (t i * t j) ^ 2 + N) :
    ∃ S : Set ℝ², S.Finite ∧ S.ncard = n ∧ NonTrilinear S ∧
      (∀ Q : Set ℝ², Q ⊆ S ∧ Q.ncard = 4 → ¬ Cospherical Q) ∧
      (S.Pairwise fun a b => dist a b ∈ Set.range (Int.cast : ℤ → ℝ)) :=
  (Erdos213Rational.exists_rational_iff_exists_integer n).mp
    (exists_rational_configuration_of_hypotheses hN ht hinj hw hsq)

/-- The same sufficient construction from any larger family: first restrict to
`2 * n + 1` indices, then perform the median extraction. -/
theorem exists_integer_configuration_of_card_ge {m n : ℕ} {N : ℚ}
    {t : Fin m → ℚ} {w : Fin m → Fin m → ℚ} (hcard : 2 * n + 1 ≤ m)
    (hN : 0 < N) (ht : ∀ i, 0 < t i) (hinj : Function.Injective t)
    (hw : ∀ i j, i ≠ j → 0 ≤ w i j)
    (hsq : ∀ i j, i ≠ j → (w i j) ^ 2 = (t i * t j) ^ 2 + N) :
    ∃ S : Set ℝ², S.Finite ∧ S.ncard = n ∧ NonTrilinear S ∧
      (∀ Q : Set ℝ², Q ⊆ S ∧ Q.ncard = 4 → ¬ Cospherical Q) ∧
      (S.Pairwise fun a b => dist a b ∈ Set.range (Int.cast : ℤ → ℝ)) := by
  let e : Fin (2 * n + 1) ↪ Fin m := Fin.castLEEmb hcard
  exact exists_integer_configuration_of_hypotheses (t := t ∘ e)
    (w := fun i j => w (e i) (e j)) hN (fun i => ht (e i)) (hinj.comp e.injective)
    (fun i j hij => hw (e i) (e j) (e.injective.ne hij))
    (fun i j hij => hsq (e i) (e j) (e.injective.ne hij))

/-- A version of the construction requiring only squarehood, not a chosen table of roots. -/
theorem exists_integer_configuration_of_squares {m n : ℕ} {N : ℚ}
    {t : Fin m → ℚ} (hcard : 2 * n + 1 ≤ m)
    (hN : 0 < N) (ht : ∀ i, 0 < t i) (hinj : Function.Injective t)
    (hsq : ∀ i j, i ≠ j → IsSquare ((t i * t j) ^ 2 + N)) :
    ∃ S : Set ℝ², S.Finite ∧ S.ncard = n ∧ NonTrilinear S ∧
      (∀ Q : Set ℝ², Q ⊆ S ∧ Q.ncard = 4 → ¬ Cospherical Q) ∧
      (S.Pairwise fun a b => dist a b ∈ Set.range (Int.cast : ℤ → ℝ)) := by
  classical
  have hroots : ∀ i j, ∃ x : ℚ, 0 ≤ x ∧
      (i ≠ j → x ^ 2 = (t i * t j) ^ 2 + N) := by
    intro i j
    by_cases hij : i = j
    · exact ⟨0, le_rfl, fun h => (h hij).elim⟩
    · obtain ⟨x, hx⟩ := (isSquare_iff_exists_sq _).mp (hsq i j hij)
      exact ⟨|x|, abs_nonneg x, fun _ => by simpa only [sq_abs] using hx.symm⟩
  choose w hwpos hw using hroots
  exact exists_integer_configuration_of_card_ge hcard hN ht hinj
    (fun i j _ => hwpos i j) hw


-- Transitive axiom checks: only propext, Classical.choice, and Quot.sound are used.
#print axioms not_cospherical_point_of_product_ne
#print axioms realization_spec_of_product_ne
#print axioms exists_half_product_ne
#print axioms exists_rational_configuration_of_hypotheses
#print axioms exists_integer_configuration_of_hypotheses
#print axioms exists_integer_configuration_of_card_ge
#print axioms exists_integer_configuration_of_squares

end Erdos213HyperbolaExtraction
