import Submission.AlgebraicLowerIncidence
import Submission.AlgebraicLowerInterpolation

/-!
# Finite sampling and discarding bad polynomial coefficients

The coefficient sample space is the complete monomial coefficient space used by
`Incidence.polynomialGraph`. Singleton interpolation makes evaluation onto in every
coefficient block, over every finite field and for every degree, including degree zero.
Thus each left/right pair is an edge for exactly `q^(P-a)` coefficient tuples. Tags
ensure that these pairs count unordered edges exactly once.

The second part is a finite averaging argument. Discarding an entire bad graph costs
at most `q^(2*b)` edges per bad coefficient tuple. If there are at most
`C*q^(P-a-1)` bad tuples and `2*C ≤ q`, some good graph has at least
`(1/2)*q^(2*b-a)` edges. No independence between different edge events is used.
The generic projection lemmas allow later applications to bad coefficient/root pairs.
-/

noncomputable section

set_option autoImplicit false

namespace Erdos571.AlgebraicLower.Averaging

open MvPolynomial SimpleGraph LinearDimension Incidence
open scoped BigOperators

section CoefficientEvaluation

variable {σ κ K : Type*} [Finite σ] [Field K]

/-- Evaluate every complete coefficient block at a single affine point. -/
def coefficientEvaluationMap (d : ℕ) (x : σ → K) :
    (κ → DegreeMonomial σ d → K) →ₗ[K] (κ → K) where
  toFun c j := eval x (coefficientPolynomial d (c j))
  map_add' c c' := by
    ext j
    simp [eval_coefficientPolynomial, mul_add, Finset.sum_add_distrib]
  map_smul' r c := by
    ext j
    simp [eval_coefficientPolynomial, Finset.mul_sum, mul_left_comm]

@[simp] theorem coefficientEvaluationMap_apply (d : ℕ) (x : σ → K)
    (c : κ → DegreeMonomial σ d → K) (j : κ) :
    coefficientEvaluationMap d x c j = eval x (coefficientPolynomial d (c j)) := rfl

@[simp] theorem coefficientEvaluationMap_eq_zero (d : ℕ) (x : σ → K)
    (c : κ → DegreeMonomial σ d → K) :
    coefficientEvaluationMap d x c = 0 ↔
      ∀ j, eval x (coefficientPolynomial d (c j)) = 0 := by
  simp [funext_iff]

/-- Only singleton interpolation is needed; there is no positive-degree or
field-size hypothesis, nor any assumption about other edge evaluation points. -/
theorem coefficientEvaluationMap_surjective (d : ℕ) (x : σ → K) :
    Function.Surjective (coefficientEvaluationMap (κ := κ) d x) := by
  have hs := monomialEvaluationMatrix_surjective d (fun _ : Unit => x)
    (fun _ _ _ => Subsingleton.elim _ _) (by simp)
  intro y
  choose c hc using fun j : κ => hs (fun _ : Unit => y j)
  refine ⟨c, funext fun j => ?_⟩
  simpa only [coefficientEvaluationMap_apply, eval_coefficientPolynomial,
    Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, monomialEvaluationMatrix]
    using congrFun (hc j) ()

/-- The constant monomial is always present. This justifies the natural subtraction
in the exact fiber count, even when there are no variables or no coefficient blocks. -/
theorem card_blocks_le_coefficient_count [Fintype κ] (d : ℕ) :
    Fintype.card κ ≤ Fintype.card κ * Fintype.card (DegreeMonomial σ d) := by
  have hM : 1 ≤ Fintype.card (DegreeMonomial σ d) := by
    let t : DegreeMonomial σ d := ⟨0, by simp⟩
    let : Nonempty (DegreeMonomial σ d) := ⟨t⟩
    exact Fintype.card_pos
  simpa only [mul_one] using Nat.mul_le_mul_left (Fintype.card κ) hM

/-- Exact finite fiber count in the coefficient coordinates used by the graph. -/
theorem card_coefficientEvaluation_fiber [Fintype κ] [Fintype K]
    (d : ℕ) (x : σ → K) (y : κ → K) :
    Nat.card {c : κ → DegreeMonomial σ d → K // coefficientEvaluationMap d x c = y} =
      Fintype.card K ^
        (Fintype.card κ * Fintype.card (DegreeMonomial σ d) - Fintype.card κ) := by
  classical
  have hf := card_fiber_mul_card_of_surjective
    (coefficientEvaluationMap (κ := κ) d x).toAddMonoidHom
    (coefficientEvaluationMap_surjective d x) y
  have hcard : Nat.card (κ → DegreeMonomial σ d → K) =
      Fintype.card K ^ (Fintype.card κ * Fintype.card (DegreeMonomial σ d)) := by
    simp [Nat.card_eq_fintype_card, ← pow_mul, Nat.mul_comm]
  have htarget : Nat.card (κ → K) = Fintype.card K ^ Fintype.card κ := by
    simp [Nat.card_eq_fintype_card]
  rw [hcard, htarget] at hf
  apply Nat.mul_right_cancel (pow_pos (Fintype.card_pos (α := K)) (Fintype.card κ))
  exact hf.trans (pow_sub_mul_pow _ (card_blocks_le_coefficient_count (σ := σ) d)).symm

end CoefficientEvaluation

/-- With at least one variable and degree at least one, the constant and a linear
monomial are distinct available coefficients. -/
theorem two_le_card_degreeMonomial {σ : Type*} [Finite σ] [Nonempty σ]
    {d : ℕ} (hd : 0 < d) :
    2 ≤ Fintype.card (DegreeMonomial σ d) := by
  obtain ⟨s⟩ := ‹Nonempty σ›
  let t₀ : DegreeMonomial σ d := ⟨0, by simp⟩
  let t₁ : DegreeMonomial σ d := ⟨Finsupp.single s 1, by simpa using Nat.succ_le_of_lt hd⟩
  have hne : t₀ ≠ t₁ := by
    intro h
    have hval := congrArg (fun t : DegreeMonomial σ d => t.val s) h
    simp [t₀, t₁] at hval
  let : Nontrivial (DegreeMonomial σ d) := ⟨⟨t₀, t₁, hne⟩⟩
  exact Fintype.one_lt_card

section GraphEdges

variable {κ K : Type*} {b d : ℕ}

/-- Number of scalar coefficient parameters: `a` blocks of `M` monomials. -/
abbrev coefficientDimension (κ : Type*) [Fintype κ] (b d : ℕ) : ℕ :=
  Fintype.card κ * Fintype.card (DegreeMonomial (EdgeVariable b) d)

/-- A useful sufficient condition for the extra coefficient needed in the discard
bound. Main applications have a nonempty block type and positive `b` and `d`. -/
theorem card_blocks_add_one_le_coefficientDimension [Fintype κ] [Nonempty κ]
    (hb : 0 < b) (hd : 0 < d) :
    Fintype.card κ + 1 ≤ coefficientDimension κ b d := by
  let : Nonempty (EdgeVariable b) := ⟨Sum.inl ⟨0, hb⟩⟩
  have hM := two_le_card_degreeMonomial (σ := EdgeVariable b) hd
  have hmul := Nat.mul_le_mul_left (Fintype.card κ) hM
  have ha : 0 < Fintype.card κ := Fintype.card_pos
  dsimp only [coefficientDimension]
  omega

open scoped Classical in
/-- The full coefficient sample space has exactly `q^P` elements. -/
theorem card_coefficients [Fintype κ] [Fintype K] :
    Fintype.card (Coefficients κ b d K) =
      Fintype.card K ^ coefficientDimension κ b d := by
  simp [Coefficients, coefficientDimension, ← pow_mul, Nat.mul_comm]

/-- An ordered pair of coordinate vectors, with the left and right tags suppressed. -/
abbrev EdgePair (b : ℕ) (K : Type*) := (Fin b → K) × (Fin b → K)

theorem card_edgePair [Fintype K] :
    Fintype.card (EdgePair b K) = Fintype.card K ^ (2 * b) := by
  simp [EdgePair, ← pow_add, two_mul]

/-- Admissible left/right pairs are precisely the oriented edges. Equal coordinate
vectors still give two distinct tagged vertices. -/
def leftRightOrientedEdgeEquiv [Field K] (c : Coefficients κ b d K) :
    {p : EdgePair b K // coefficientEvaluationMap d (Sum.elim p.1 p.2) c = 0} ≃
      OrientedEdge (polynomialGraph c) (sideColoring c) where
  toFun p := ⟨((false, p.1.1), (true, p.1.2)),
    (polynomialGraph_adj_left_right c _ _).mpr
      ((coefficientEvaluationMap_eq_zero d _ c).mp p.2), rfl, rfl⟩
  invFun := fun ⟨⟨⟨s, x⟩, ⟨t, y⟩⟩, h, hs, ht⟩ => ⟨(x, y), by
    change s = false at hs
    change t = true at ht
    subst s
    subst t
    exact (coefficientEvaluationMap_eq_zero d _ c).mpr
      ((polynomialGraph_adj_left_right c x y).mp h)⟩
  left_inv := by rintro ⟨⟨x, y⟩, h⟩; rfl
  right_inv := by
    rintro ⟨⟨⟨s, x⟩, ⟨t, y⟩⟩, h, hs, ht⟩
    change s = false at hs
    change t = true at ht
    subst s
    subst t
    rfl

/-- Each unordered edge has exactly one left/right representative, not two. -/
def polynomialGraphEdgeEquiv [Field K] (c : Coefficients κ b d K) :
    {p : EdgePair b K // coefficientEvaluationMap d (Sum.elim p.1 p.2) c = 0} ≃
      (polynomialGraph c).edgeSet :=
  (leftRightOrientedEdgeEquiv c).trans
    (orientedEdgeEquiv (polynomialGraph c) (sideColoring c))

open scoped Classical in
/-- Count edges by admissible left/right pairs. -/
theorem polynomialGraph_edgeFinset_card [Field K] [Fintype K]
    (c : Coefficients κ b d K) :
    (polynomialGraph c).edgeFinset.card =
      (Finset.univ.filter fun p : EdgePair b K =>
        coefficientEvaluationMap d (Sum.elim p.1 p.2) c = 0).card := by
  rw [SimpleGraph.edgeFinset_card, ← Fintype.card_congr (polynomialGraphEdgeEquiv c),
    Fintype.card_subtype]

open scoped Classical in
/-- The maximum cost of discarding a whole coefficient tuple is `q^(2*b)`. -/
theorem polynomialGraph_edgeFinset_card_le [Field K] [Fintype K]
    (c : Coefficients κ b d K) :
    (polynomialGraph c).edgeFinset.card ≤ Fintype.card K ^ (2 * b) := by
  rw [polynomialGraph_edgeFinset_card]
  exact (Finset.card_filter_le _ _).trans_eq (by simp only [Finset.card_univ, card_edgePair])

open scoped Classical in
/-- Exact total edge count over the entire finite coefficient sample space.
This is linearity of finite sums, using only the one-point evaluation fiber count. -/
theorem sum_polynomialGraph_edgeFinset_card [Field K] [Fintype κ] [Fintype K] :
    (∑ c : Coefficients κ b d K, (polynomialGraph c).edgeFinset.card) =
      Fintype.card K ^ (2 * b) *
        Fintype.card K ^ (coefficientDimension κ b d - Fintype.card κ) := by
  classical
  simp_rw [polynomialGraph_edgeFinset_card, Finset.card_filter]
  rw [Finset.sum_comm]
  have hfiber (p : EdgePair b K) :
      (∑ c : Coefficients κ b d K,
        if coefficientEvaluationMap d (Sum.elim p.1 p.2) c = 0 then 1 else 0) =
        Fintype.card K ^ (coefficientDimension κ b d - Fintype.card κ) := by
    rw [← Finset.card_filter, ← Fintype.card_subtype]
    exact (Nat.card_eq_fintype_card.symm.trans
      (card_coefficientEvaluation_fiber d (Sum.elim p.1 p.2) 0))
  calc
    _ = ∑ _p : EdgePair b K,
        Fintype.card K ^ (coefficientDimension κ b d - Fintype.card κ) := by
      apply Finset.sum_congr rfl
      intro p _
      convert hfiber p using 3
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, card_edgePair, smul_eq_mul]

end GraphEdges

section FiniteAveraging

variable {Ω : Type*} [Fintype Ω] [Nonempty Ω]

/-- A deterministic finite discard-and-average lemma. A bad sample costs at most
`B`; the average is over the original sample space, not over an assumed number of
good samples. Positivity of the target ensures the chosen sample is not bad. -/
theorem exists_not_mem_of_sum_ge (bad : Finset Ω) (w : Ω → ℝ) {B t : ℝ}
    (ht : 0 < t) (hmax : ∀ c, w c ≤ B)
    (hsum : (Fintype.card Ω : ℝ) * t + (bad.card : ℝ) * B ≤ ∑ c, w c) :
    ∃ c, c ∉ bad ∧ t ≤ w c := by
  classical
  let kept : Ω → ℝ := fun c => if c ∈ bad then 0 else w c
  have hremove : ∑ c ∈ bad, w c ≤ (bad.card : ℝ) * B := by
    calc
      _ ≤ ∑ _c ∈ bad, B := Finset.sum_le_sum (fun c _ => hmax c)
      _ = _ := by simp
  have hsplit : (∑ c, kept c) + ∑ c ∈ bad, w c = ∑ c, w c := by
    have heq : (∑ c, if c ∈ bad then w c else 0) = ∑ c ∈ bad, w c := by simp
    rw [← heq, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro c _
    simp only [kept]
    split_ifs <;> simp
  have hkept : (∑ _c : Ω, t) ≤ ∑ c, kept c := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    linarith
  obtain ⟨c, _, hc⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty hkept
  have hgood : c ∉ bad := by
    intro hbad
    have : t ≤ 0 := by simpa [kept, hbad] using hc
    linarith
  exact ⟨c, hgood, by simpa [kept, hgood] using hc⟩

/-- Generic finite sampling with the exponents needed for the algebraic construction.
All subtractions are natural subtractions, and the displayed hypotheses make their
use exact. The weights may be arbitrary nonnegative integer counts. -/
theorem exists_good_of_card_bad_le (q P a b C : ℕ) (bad : Finset Ω) (w : Ω → ℕ)
    (hcard : Fintype.card Ω = q ^ P)
    (hsum : (∑ c, w c) = q ^ (2 * b) * q ^ (P - a))
    (hmax : ∀ c, w c ≤ q ^ (2 * b))
    (hbad : bad.card ≤ C * q ^ (P - a - 1))
    (hq : 2 ≤ q) (hC : 2 * C ≤ q) (hP : a + 1 ≤ P) (ha : a ≤ 2 * b) :
    ∃ c, c ∉ bad ∧ (1 / 2 : ℝ) * (q : ℝ) ^ (2 * b - a) ≤ (w c : ℝ) := by
  have hqpos : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hsub : P - a - 1 + 1 = P - a := by omega
  have hbad2 : 2 * bad.card ≤ q ^ (P - a) := by
    calc
      2 * bad.card ≤ 2 * (C * q ^ (P - a - 1)) := Nat.mul_le_mul_left _ hbad
      _ = (2 * C) * q ^ (P - a - 1) := by ring
      _ ≤ q * q ^ (P - a - 1) := Nat.mul_le_mul_right _ hC
      _ = q ^ (P - a) := by rw [← pow_succ', hsub]
  have hbad2R : 2 * (bad.card : ℝ) ≤ (q : ℝ) ^ (P - a) := by exact_mod_cast hbad2
  have hbadmul := mul_le_mul_of_nonneg_right hbad2R (pow_nonneg hqpos.le (2 * b))
  have hbalance : (q : ℝ) ^ P * (q : ℝ) ^ (2 * b - a) =
      (q : ℝ) ^ (2 * b) * (q : ℝ) ^ (P - a) := by
    rw [← pow_add, ← pow_add]
    congr 1
    omega
  have hsumR : (∑ c, (w c : ℝ)) = (q : ℝ) ^ (2 * b) * (q : ℝ) ^ (P - a) := by
    exact_mod_cast hsum
  apply exists_not_mem_of_sum_ge bad (fun c => (w c : ℝ))
    (B := (q : ℝ) ^ (2 * b)) (by positivity)
    (fun c => by exact_mod_cast hmax c)
  rw [hcard, Nat.cast_pow, hsumR]
  calc
    _ = (1 / 2 : ℝ) * ((q : ℝ) ^ P * (q : ℝ) ^ (2 * b - a)) +
        (bad.card : ℝ) * (q : ℝ) ^ (2 * b) := by ring
    _ = (1 / 2 : ℝ) * ((q : ℝ) ^ (2 * b) * (q : ℝ) ^ (P - a)) +
        (bad.card : ℝ) * (q : ℝ) ^ (2 * b) := by rw [hbalance]
    _ ≤ (q : ℝ) ^ (2 * b) * (q : ℝ) ^ (P - a) := by nlinarith

end FiniteAveraging

section BadProjections

variable {α β : Type*}

/-- Projection can only decrease the number of bad tuples. Multiple bad root
choices for the same coefficients must not be counted as independent samples. -/
theorem card_bad_projection_le [DecidableEq α] (bad : Finset (α × β)) :
    (bad.image Prod.fst).card ≤ bad.card := Finset.card_image_le

/-- Being outside the projection means that every parameter paired with these
coefficients is good. No finiteness assumption on the second parameter type is needed. -/
theorem not_mem_bad_projection_iff [DecidableEq α] (bad : Finset (α × β)) (c : α) :
    c ∉ bad.image Prod.fst ↔ ∀ r, (c, r) ∉ bad := by
  simp only [Finset.mem_image, not_exists, not_and]
  constructor
  · intro h r hr
    exact h (c, r) hr rfl
  · intro h p hp heq
    exact h p.2 (by simpa only [← heq, Prod.mk.eta] using hp)

/-- The same projection bound for finite sets, directly in the `Nat.card` interface
of the incidence bad-parameter counting theorem. -/
theorem card_bad_set_projection_le (bad : Set (α × β)) [Finite bad] :
    Nat.card {c : α // ∃ r, (c, r) ∈ bad} ≤ Nat.card bad := by
  apply Nat.card_le_card_of_surjective
    (fun p : bad => (⟨p.1.1, p.1.2, p.2⟩ : {c : α // ∃ r, (c, r) ∈ bad}))
  rintro ⟨c, r, hr⟩
  exact ⟨⟨(c, r), hr⟩, rfl⟩

end BadProjections

section PolynomialGraphAveraging

variable {κ K : Type*} [Fintype κ] [Field K] [Fintype K] {b d : ℕ}

open scoped Classical in
/-- Discard all bad coefficient tuples and retain a graph with half the expected
number of edges. The field is arbitrary; its cardinality is automatically at least two. -/
theorem exists_good_polynomialGraph (bad : Finset (Coefficients κ b d K)) (C : ℕ)
    (hbad : bad.card ≤ C * Fintype.card K ^
      (coefficientDimension κ b d - Fintype.card κ - 1))
    (hC : 2 * C ≤ Fintype.card K)
    (hP : Fintype.card κ + 1 ≤ coefficientDimension κ b d)
    (ha : Fintype.card κ ≤ 2 * b) :
    ∃ c : Coefficients κ b d K, c ∉ bad ∧
      (1 / 2 : ℝ) * (Fintype.card K : ℝ) ^ (2 * b - Fintype.card κ) ≤
        ((polynomialGraph c).edgeFinset.card : ℝ) := by
  apply exists_good_of_card_bad_le (Fintype.card K) (coefficientDimension κ b d)
    (Fintype.card κ) b C bad (fun c => (polynomialGraph c).edgeFinset.card)
    card_coefficients sum_polynomialGraph_edgeFinset_card polynomialGraph_edgeFinset_card_le
    hbad _ hC hP ha
  exact Fintype.one_lt_card

open scoped Classical in
/-- A convenient finite-pair interface: the selected coefficient tuple avoids
*every* bad partner while keeping the same edge lower bound. -/
theorem exists_good_polynomialGraph_of_bad_pairs {ρ : Type*}
    (bad : Finset (Coefficients κ b d K × ρ)) (C : ℕ)
    (hbad : bad.card ≤ C * Fintype.card K ^
      (coefficientDimension κ b d - Fintype.card κ - 1))
    (hC : 2 * C ≤ Fintype.card K)
    (hP : Fintype.card κ + 1 ≤ coefficientDimension κ b d)
    (ha : Fintype.card κ ≤ 2 * b) :
    ∃ c : Coefficients κ b d K, (∀ r, (c, r) ∉ bad) ∧
      (1 / 2 : ℝ) * (Fintype.card K : ℝ) ^ (2 * b - Fintype.card κ) ≤
        ((polynomialGraph c).edgeFinset.card : ℝ) := by
  obtain ⟨c, hc, he⟩ := exists_good_polynomialGraph (bad.image Prod.fst) C
    ((card_bad_projection_le bad).trans hbad) hC hP ha
  exact ⟨c, (not_mem_bad_projection_iff bad c).mp hc, he⟩

open scoped Classical in
/-- The finite-set/`Nat.card` version matches the incidence parameter-counting API.
Only the set of bad pairs must be finite; the partner type itself may be infinite. -/
theorem exists_good_polynomialGraph_of_bad_set {ρ : Type*}
    (bad : Set (Coefficients κ b d K × ρ)) [Finite bad] (C : ℕ)
    (hbad : Nat.card bad ≤ C * Fintype.card K ^
      (coefficientDimension κ b d - Fintype.card κ - 1))
    (hC : 2 * C ≤ Fintype.card K)
    (hP : Fintype.card κ + 1 ≤ coefficientDimension κ b d)
    (ha : Fintype.card κ ≤ 2 * b) :
    ∃ c : Coefficients κ b d K, (∀ r, (c, r) ∉ bad) ∧
      (1 / 2 : ℝ) * (Fintype.card K : ℝ) ^ (2 * b - Fintype.card κ) ≤
        ((polynomialGraph c).edgeFinset.card : ℝ) := by
  let : Fintype bad := Fintype.ofFinite _
  have hcard : bad.toFinite.toFinset.card = Nat.card bad := by
    rw [Set.Finite.card_toFinset, Nat.card_eq_fintype_card]
  obtain ⟨c, hc, he⟩ := exists_good_polynomialGraph_of_bad_pairs bad.toFinite.toFinset C
    (hcard.trans_le hbad) hC hP ha
  exact ⟨c, fun r => by simpa only [Set.Finite.mem_toFinset] using hc r, he⟩

end PolynomialGraphAveraging

end Erdos571.AlgebraicLower.Averaging
