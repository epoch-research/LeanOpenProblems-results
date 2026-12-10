import Submission.FiniteConcentration
import Submission.CoreStars
import Submission.CoreLayers
import Submission.CoreStructure
import Submission.CoreScale

/-!
# Uniform vertex colors for robust cores and balanced cross-edge pools

The probability space is the **full** finite product `V → J`. A mask `P : V → J → Prop`
may depend on any fixed vertex data (e.g. eligibility, low status, or a label), but only
on the one coin at that vertex. All the sampling results bound probabilities of *bad*
events; they do not condition the product law on other events or require those events
to be independent.
-/

namespace Erdos184.Core

open Finset FiniteConcentration
open scoped BigOperators

variable {V J : Type*}

/-- Monotonicity of the uniform count probability, also for non-decidable predicates. -/
theorem colorProb_mono {Ω : Type*} [Fintype Ω] {P Q : Ω → Prop} (h : ∀ x, P x → Q x) :
    prob P ≤ prob Q := by
  classical
  unfold prob
  gcongr
  exact h _

/-- Use a concrete decision procedure to count the favorable coin values. -/
theorem colorProb_eq_card_filter {Ω : Type*} [Fintype Ω] (P : Ω → Prop) [DecidablePred P] :
    prob P = ((univ.filter P).card : ℝ) / Fintype.card Ω := by
  rw [prob, filter_congr_decidable univ P (fun x ↦ Classical.propDecidable (P x))]

/-- A sample-dependent subfamily of a fixed finite family. -/
noncomputable def colorFilter {I Ω : Type*} (A : Finset I) (T : I → Ω → Prop) (ω : Ω) : Finset I :=
  open scoped Classical in A.filter fun i ↦ T i ω

@[simp] theorem mem_colorFilter {I Ω : Type*} {A : Finset I} {T : I → Ω → Prop} {ω : Ω} {i : I} :
    i ∈ colorFilter A T ω ↔ i ∈ A ∧ T i ω := by classical exact mem_filter

/-- Linearity applied to counts (no independence required). -/
theorem expect_card_colorFilter {I Ω : Type*} [Fintype Ω] (A : Finset I) (T : I → Ω → Prop) :
    (𝔼 ω, ((colorFilter A T ω).card : ℝ)) = ∑ i ∈ A, prob (T i) := by
  classical
  simp only [prob_eq_expect, ← Finset.expect_sum_comm, Finset.sum_boole, colorFilter]

/-- If membership can change only within `D`, the count can change by at most `#D`. -/
private theorem card_colorFilter_change {I Ω : Type*} (A : Finset I) (T : I → Ω → Prop)
    (ω η : Ω) (D : I → Prop) [DecidablePred D]
    (h : ∀ i ∈ A, ¬ D i → (T i ω ↔ T i η)) :
    |((colorFilter A T ω).card : ℝ) - (colorFilter A T η).card| ≤ (A.filter D).card := by
  classical
  simp only [colorFilter, ← Finset.sum_boole, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun i hi ↦ ?_)
  by_cases hd : D i
  · by_cases hω : T i ω <;> by_cases hη : T i η <;> norm_num [hd, hω, hη]
  · simp [hd, h i hi hd]

section Product
variable [Fintype V] [DecidableEq V] [Fintype J] [Nonempty J]

/-- Independent uniform coordinates, stated for arbitrary restrictions on a finite subset. -/
theorem prob_colorBox (A : Finset V) (P : V → J → Prop) :
    prob (fun ω : V → J ↦ ∀ v ∈ A, P v (ω v)) = ∏ v ∈ A, prob (P v) := by
  classical
  let B (v : V) : Finset J := if v ∈ A then univ.filter (P v) else univ
  have heq : (univ.filter fun ω : V → J ↦ ∀ v ∈ A, P v (ω v)) = Fintype.piFinset B := by
    ext ω
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro h v; by_cases hv : v ∈ A <;> simp [B, hv, h]
    · intro h v hv; simpa [B, hv] using h v
  have hf (v : V) : ((B v).card : ℝ) / Fintype.card J = if v ∈ A then prob (P v) else 1 := by
    by_cases hv : v ∈ A <;> simp [B, hv, prob, Fintype.card_ne_zero]
  rw [colorProb_eq_card_filter, heq, Fintype.card_piFinset, Fintype.card_pi, Nat.cast_prod, Nat.cast_prod,
    ← prod_div_distrib]
  simp only [hf, Fintype.prod_ite_mem]

/-- The marginal law of one vertex's coin. -/
theorem prob_colorOne (v : V) (p : J → Prop) : prob (fun ω : V → J ↦ p (ω v)) = prob p := by
  simpa using prob_colorBox ({v} : Finset V) (fun _ ↦ p)

/-- The two endpoints' coins are independent for *distinct* vertices. -/
theorem prob_colorPair {v w : V} (hvw : v ≠ w) (p q : J → Prop) :
    prob (fun ω : V → J ↦ p (ω v) ∧ q (ω w)) = prob p * prob q := by
  classical
  simpa [hvw, Ne.symm hvw] using
    prob_colorBox ({v, w} : Finset V) (fun x a ↦ if x = v then p a else q a)

end Product

/-- Vertices among the fixed candidates `A` whose own coins pass their masks. -/
noncomputable def colorHits (A : Finset V) (P : V → J → Prop) (ω : V → J) : Finset V :=
  colorFilter A (fun v η ↦ P v (η v)) ω

@[simp] theorem mem_colorHits {A : Finset V} {P : V → J → Prop} {ω : V → J} {v : V} :
    v ∈ colorHits A P ω ↔ v ∈ A ∧ P v (ω v) := mem_colorFilter

/-- Rewriting with a caller's decision procedure instead of the classical one. -/
theorem colorHits_eq_filter (A : Finset V) (P : V → J → Prop) (ω : V → J)
    [DecidablePred fun v ↦ P v (ω v)] : colorHits A P ω = A.filter fun v ↦ P v (ω v) := by
  ext; simp only [mem_filter, mem_colorHits]

/-- Coordinate sensitivity is zero off `A`, and one on `A`, regardless of ambient size. -/
theorem colorHits_boundedDifferences [DecidableEq V] (A : Finset V) (P : V → J → Prop) :
    BoundedDifferences (fun ω ↦ ((colorHits A P ω).card : ℝ)) (fun v ↦ if v ∈ A then 1 else 0) := by
  intro v ω η ha
  have h := card_colorFilter_change A (fun w ζ ↦ P w (ζ w)) ω η (· = v) (fun w _ hw ↦ by rw [ha w hw])
  by_cases hv : v ∈ A <;> simpa [filter_eq', hv, colorHits] using h

section Vertices
variable [Fintype V] [DecidableEq V] [Fintype J] [Nonempty J]

theorem expect_card_colorHits (A : Finset V) (P : V → J → Prop) :
    (𝔼 ω, ((colorHits A P ω).card : ℝ)) = ∑ v ∈ A, prob (P v) := by
  simp only [colorHits, expect_card_colorFilter, prob_colorOne]

/-- One-sided McDiarmid for vertex counts. `a` is the minimum marginal rate, `b`
the requested rate. The failure probability pays for `#A`, not `#V`. -/
theorem prob_colorHits_lt (A : Finset V) (P : V → J → Prop) {a b : ℝ} (hba : b ≤ a)
    (hP : ∀ v ∈ A, a ≤ prob (P v)) :
    prob (fun ω ↦ ((colorHits A P ω).card : ℝ) < b * A.card) ≤
      Real.exp (-(2 * (a - b) ^ 2) * A.card) := by
  have hmean : a * A.card ≤ 𝔼 ω, ((colorHits A P ω).card : ℝ) := by
    rw [expect_card_colorHits]
    simpa [mul_comm] using sum_le_sum hP
  have hs : (∑ v, (if v ∈ A then (1 : ℝ) else 0) ^ 2) ≤ A.card := by
    simp [ite_pow]
  have h := (colorHits_boundedDifferences A P).lower_tail_of_sum_sq_le hs
    (mul_nonneg (sub_nonneg.mpr hba) (Nat.cast_nonneg A.card))
  refine (colorProb_mono (Q := fun ω ↦ (a - b) * A.card ≤ _ - ((colorHits A P ω).card : ℝ))
    (fun ω hω ↦ by linarith only [hω, hmean])).trans (h.trans_eq ?_)
  congr 1
  by_cases h0 : (A.card : ℝ) = 0
  · simp [h0]
  · field_simp

/-- Fixed reserve test. The complement of `#A ≤ 4 * #hits` costs `exp(-#A/72)`. -/
theorem prob_colorHits_quarter (A : Finset V) (P : V → J → Prop)
    (hP : ∀ v ∈ A, 1 / 3 ≤ prob (P v)) :
    prob (fun ω ↦ 4 * (colorHits A P ω).card < A.card) ≤ Real.exp (-(A.card : ℝ) / 72) := by
  have h := prob_colorHits_lt A P (b := 1/4) (by norm_num : (1/4:ℝ) ≤ 1/3) hP
  refine (colorProb_mono (Q := fun ω ↦ ((colorHits A P ω).card : ℝ) < 1 / 4 * A.card)
    (fun ω hω ↦ ?_)).trans (h.trans_eq (congrArg Real.exp (by ring)))
  have hx : 4 * ((colorHits A P ω).card : ℝ) < A.card := by exact_mod_cast hω
  linarith

/-- A rate `1/q` (including `q=1024` and `q=16384`) leaves at least half its
expected fraction on a fixed eligible set. -/
theorem prob_colorHits_half_rate (A : Finset V) (P : V → J → Prop) {q : ℕ} (hq : 0 < q)
    (hP : ∀ v ∈ A, 1 / (q : ℝ) ≤ prob (P v)) :
    prob (fun ω ↦ (2*q) * (colorHits A P ω).card < A.card) ≤
      Real.exp (-(A.card : ℝ) / (2 * (q : ℝ) ^ 2)) := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hb : 1 / (2 * (q : ℝ)) ≤ 1 / q := by gcongr; linarith
  have h := prob_colorHits_lt A P hb hP
  refine (colorProb_mono (Q := fun ω ↦ ((colorHits A P ω).card : ℝ) < 1 / (2 * (q : ℝ)) * A.card)
    (fun ω hω ↦ ?_)).trans (h.trans_eq (congrArg Real.exp (by field_simp; ring)))
  have hx : (2 * (q : ℝ)) * ((colorHits A P ω).card : ℝ) < A.card := by exact_mod_cast hω
  rwa [one_div_mul_eq_div, lt_div_iff₀ (by positivity), mul_comm]

/-- The product formula for independent real-valued local factors on `A`. -/
private theorem expect_colorProduct (A : Finset V) (f : V → J → ℝ) :
    (𝔼 ω : V → J, ∏ v ∈ A, f v (ω v)) = ∏ v ∈ A, 𝔼 a, f v a := by
  let g v a := if v ∈ A then f v a else 1
  have hg : (𝔼 ω : V → J, ∏ v, g v (ω v)) = ∏ v, 𝔼 a, g v a := by
    simp only [Fintype.expect_eq_sum_div_card, prod_div_distrib, Fintype.prod_sum g,
      Fintype.card_pi, Nat.cast_prod]
  have he (v) : (𝔼 a, g v a) = if v ∈ A then (𝔼 a, f v a) else 1 := by
    by_cases hv : v ∈ A <;> simp [g, hv]
  simpa only [he, g, Fintype.prod_ite_mem] using hg

/-- For very rare colors, a multiplicative estimate improves the absolute exponent
from `1/(2q²)` to `1/(8q)`; at `q=1024` this is better than `10⁻⁵`.
Only the masks within `A` are involved. -/
theorem prob_colorHits_half_rate_mul (A : Finset V) (P : V → J → Prop) {q : ℕ} (hq : 0 < q)
    (hP : ∀ v ∈ A, 1 / (q : ℝ) ≤ prob (P v)) :
    prob (fun ω ↦ (2*q) * (colorHits A P ω).card < A.card) ≤ Real.exp (-(A.card : ℝ) / (8*q)) := by
  classical
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  let X (ω : V → J) : ℝ := (colorHits A P ω).card
  let f (v : V) (a : J) := if P v a then Real.exp (-1) else 1
  have hX (ω) : Real.exp (-X ω) = ∏ v ∈ A, f v (ω v) := by
    simp only [f, prod_ite, prod_const_one, mul_one, prod_const, ← Real.exp_nat_mul]
    congr 1; simp [X, colorHits, colorFilter]
  have hf (v) : (𝔼 a, f v a) = 1 - (1 - Real.exp (-1)) * prob (P v) := by
    rw [prob_eq_expect, mul_expect, ← Fintype.expect_one (ι := J), ← expect_sub_distrib]
    apply expect_congr rfl; intro a _; by_cases h : P v a <;> simp [f, h]
  have hc : 5/8 ≤ 1 - Real.exp (-1) := by
    rw [Real.exp_neg, ← one_div]
    have : (1:ℝ)/Real.exp 1 ≤ 3/8 := (div_le_iff₀ (Real.exp_pos _)).mpr (by linarith only [Real.exp_one_gt_d9])
    linarith
  have hg : (𝔼 ω, Real.exp (-X ω)) ≤ Real.exp ((A.card:ℝ) * (-(5/8) / q)) := by
    simp_rw [hX]; rw [expect_colorProduct, Real.exp_nat_mul, ← prod_const]
    apply prod_le_prod
    · intro v _; apply expect_nonneg; intro a _; dsimp [f]; split <;> positivity
    · intro v hv; rw [hf]
      have h := mul_le_mul hc (hP v hv) (by positivity) (by linarith only [hc])
      refine le_trans ?_ ((Real.one_sub_le_exp_neg ((5/8:ℝ)/q)).trans_eq (by rw [neg_div]))
      simpa only [div_eq_mul_inv, one_mul] using sub_le_sub_left h (1:ℝ)
  let t : ℝ := A.card / (2*(q:ℝ))
  have hmark : prob (fun ω ↦ (2*q) * (colorHits A P ω).card < A.card) ≤
      (𝔼 ω, Real.exp (-X ω)) / Real.exp (-t) := by
    apply (le_div_iff₀ (Real.exp_pos _)).2
    rw [prob_eq_expect, expect_mul]
    apply expect_le_expect
    intro ω _; split_ifs with hω
    · have hx : (2*(q:ℝ))*X ω < A.card := by dsimp [X]; exact_mod_cast hω
      have ht : X ω < t := (lt_div_iff₀ (by positivity)).mpr (by linarith only [hx])
      simpa only [one_mul] using Real.exp_le_exp.mpr (neg_le_neg ht.le)
    · simp [Real.exp_nonneg]
  refine hmark.trans ((div_le_div_of_nonneg_right hg (Real.exp_nonneg _)).trans_eq ?_)
  rw [← Real.exp_sub]; congr 1; dsimp [t]; ring

end Vertices

/-- The two projections of an oriented cross-edge pool are disjoint. Distinct
edges may share a left endpoint or a right endpoint. -/
def PoolApart (E : Finset (V × V)) : Prop := ∀ e ∈ E, ∀ f ∈ E, e.1 ≠ f.2

theorem poolApart_of_sides {A B : Finset V} {E : Finset (V × V)} (hd : Disjoint A B)
    (hE : ∀ e ∈ E, e.1 ∈ A ∧ e.2 ∈ B) : PoolApart E := by
  intro e he f hf hef
  exact disjoint_left.mp hd (hE e he).1 (hef ▸ (hE f hf).2)

theorem PoolApart.ne {E : Finset (V × V)} (h : PoolApart E) {e : V × V} (he : e ∈ E) :
    e.1 ≠ e.2 := h e he e he

/-- Sensitivity on the actual vertex type, not the tagged pair of endpoint types. -/
noncomputable def colorDegree (E : Finset (V × V)) (v : V) : ℕ :=
  open scoped Classical in (E.filter fun e ↦ e.1 = v ∨ e.2 = v).card

/-- Because the labels are disjoint, the (untagged) coordinate belongs to at most
one side. No extra factor of two is lost when moving to vertex coordinates. -/
theorem PoolApart.colorDegree_cases {E : Finset (V × V)} (h : PoolApart E) (v : V) :
    colorDegree E v = starDegree E (.inl v) ∨ colorDegree E v = starDegree E (.inr v) := by
  classical
  by_cases hx : ∃ e ∈ E, e.1 = v
  · obtain ⟨e, he, rfl⟩ := hx
    left; rw [colorDegree, starDegree_inl]
    exact congrArg card (filter_congr fun f hf ↦ by simp [(h e he f hf).symm])
  · right; rw [colorDegree, starDegree_inr]
    exact congrArg card (filter_congr fun f hf ↦ by simp [show f.1 ≠ v from fun hv ↦ hx ⟨f, hf, hv⟩])

theorem StarBalanced.colorDegree_mul_le {E : Finset (V × V)} {k : ℕ} (hb : StarBalanced E k)
    (ha : PoolApart E) (v : V) : colorDegree E v * k ≤ E.card := by
  rcases ha.colorDegree_cases v with h | h <;> rw [h] <;> apply hb

/-- Integer form of the bounded-differences variance proxy on the coloring space. -/
theorem StarBalanced.sum_sq_colorDegree_mul_le [Fintype V] {E : Finset (V × V)} {k : ℕ}
    (h : StarBalanced E k) (ha : PoolApart E) :
    (∑ v, colorDegree E v ^ 2) * k ≤ 2 * E.card ^ 2 := by
  have hi (v : V) : colorDegree E v ^ 2 ≤ starDegree E (.inl v) ^ 2 + starDegree E (.inr v) ^ 2 := by
    rcases ha.colorDegree_cases v with hv | hv <;> rw [hv] <;> omega
  have hs := h.sum_sq_degree_mul_le univ
  rw [Fintype.sum_sum_type] at hs
  exact (Nat.mul_le_mul_right k ((sum_le_sum fun v _ ↦ hi v).trans_eq (sum_add_distrib ..))).trans hs

/-- Real form: `Σ c_v² ≤ 2 μ²/k`. -/
theorem StarBalanced.sum_sq_colorDegree_le [Fintype V] {E : Finset (V × V)} {k : ℕ}
    (h : StarBalanced E k) (ha : PoolApart E) (hk : 0 < k) :
    (∑ v, (colorDegree E v : ℝ) ^ 2) ≤ 2 * (E.card : ℝ) ^ 2 / k := by
  apply (le_div_iff₀ (by exact_mod_cast hk)).mpr
  exact_mod_cast h.sum_sq_colorDegree_mul_le ha

/-- Fixed ordered edges satisfying an arbitrary two-endpoint mask. -/
noncomputable def edgeHits (E : Finset (V × V)) (T : V × V → J → J → Prop) (ω : V → J) :
    Finset (V × V) := colorFilter E (fun e η ↦ T e (η e.1) (η e.2)) ω

@[simp] theorem mem_edgeHits {E : Finset (V × V)} {T : V × V → J → J → Prop} {ω : V → J}
    {e : V × V} : e ∈ edgeHits E T ω ↔ e ∈ E ∧ T e (ω e.1) (ω e.2) := mem_colorFilter

theorem edgeHits_boundedDifferences (E : Finset (V × V)) (T : V × V → J → J → Prop) :
    BoundedDifferences (fun ω ↦ ((edgeHits E T ω).card : ℝ)) (fun v ↦ (colorDegree E v : ℝ)) := by
  classical
  intro v ω η ha
  apply card_colorFilter_change E (fun e ζ ↦ T e (ζ e.1) (ζ e.2)) ω η (fun e ↦ e.1 = v ∨ e.2 = v)
  intro e _ he
  rw [ha e.1 (not_or.mp he).1, ha e.2 (not_or.mp he).2]

/-- The same-reserve pool from which connectors may subsequently be chosen. -/
noncomputable def bothEdges (E : Finset (V × V)) (P : V → J → Prop) (ω : V → J) : Finset (V × V) :=
  edgeHits E (fun e a b ↦ P e.1 a ∧ P e.2 b) ω

/-- All residual edges touching a vertex passing `S`; an upper bound on any
primary demand restricted to such edges. An edge with two hits is counted once. -/
noncomputable def touchEdges (E : Finset (V × V)) (S : V → J → Prop) (ω : V → J) : Finset (V × V) :=
  edgeHits E (fun e a b ↦ S e.1 a ∨ S e.2 b) ω

@[simp] theorem mem_bothEdges {E : Finset (V × V)} {P : V → J → Prop} {ω : V → J} {e : V × V} :
    e ∈ bothEdges E P ω ↔ e ∈ E ∧ P e.1 (ω e.1) ∧ P e.2 (ω e.2) := mem_edgeHits

@[simp] theorem mem_touchEdges {E : Finset (V × V)} {P : V → J → Prop} {ω : V → J} {e : V × V} :
    e ∈ touchEdges E P ω ↔ e ∈ E ∧ (P e.1 (ω e.1) ∨ P e.2 (ω e.2)) := mem_edgeHits

section Edges
variable [Fintype V] [DecidableEq V] [Fintype J] [Nonempty J]

theorem expect_card_bothEdges (E : Finset (V × V)) (P : V → J → Prop)
    (hne : ∀ e ∈ E, e.1 ≠ e.2) :
    (𝔼 ω, ((bothEdges E P ω).card : ℝ)) = ∑ e ∈ E, prob (P e.1) * prob (P e.2) := by
  simp only [bothEdges, edgeHits, expect_card_colorFilter]
  exact sum_congr rfl fun e he ↦ prob_colorPair (hne e he) _ _

theorem expect_card_touchEdges_le (E : Finset (V × V)) (P : V → J → Prop) :
    (𝔼 ω, ((touchEdges E P ω).card : ℝ)) ≤ ∑ e ∈ E, (prob (P e.1) + prob (P e.2)) := by
  simp only [touchEdges, edgeHits, expect_card_colorFilter]
  apply sum_le_sum; intro e _
  simpa only [prob_colorOne] using
    prob_or_le (fun ω : V → J ↦ P e.1 (ω e.1)) (fun ω ↦ P e.2 (ω e.2))

private lemma pool_tail_exponent {μ k a b : ℝ} (hμ : μ ≠ 0) (hk : k ≠ 0) :
    -(2 * ((a-b)*μ)^2) / (2 * μ^2 / k) = -((a-b)^2) * k := by
  field_simp

/-- The lower tail for an arbitrary two-endpoint test with a certified mean. -/
theorem prob_edgeHits_lt_of_mean {E : Finset (V × V)} {k : ℕ} (hb : StarBalanced E k)
    (ha : PoolApart E) (hk : 0 < k) (hE : E.Nonempty) (T : V × V → J → J → Prop) {a b : ℝ}
    (hab : b ≤ a) (hm : a * E.card ≤ 𝔼 ω, ((edgeHits E T ω).card : ℝ)) :
    prob (fun ω ↦ ((edgeHits E T ω).card : ℝ) < b * E.card) ≤ Real.exp (-((a-b)^2) * k) := by
  have h := (edgeHits_boundedDifferences E T).lower_tail_of_sum_sq_le (hb.sum_sq_colorDegree_le ha hk)
    (mul_nonneg (sub_nonneg.mpr hab) (Nat.cast_nonneg E.card))
  refine (colorProb_mono (Q := fun ω ↦ (a-b)*E.card ≤ _ - ((edgeHits E T ω).card : ℝ))
    (fun ω hω ↦ by linarith only [hω, hm])).trans (h.trans_eq (congrArg Real.exp ?_))
  exact pool_tail_exponent (Nat.cast_ne_zero.mpr (card_ne_zero.mpr hE)) (Nat.cast_ne_zero.mpr hk.ne')

/-- The matching upper tail. No independence among different edge tests is assumed. -/
theorem prob_edgeHits_gt_of_mean {E : Finset (V × V)} {k : ℕ} (hb : StarBalanced E k)
    (ha : PoolApart E) (hk : 0 < k) (hE : E.Nonempty) (T : V × V → J → J → Prop) {a b : ℝ}
    (hab : a ≤ b) (hm : (𝔼 ω, ((edgeHits E T ω).card : ℝ)) ≤ a * E.card) :
    prob (fun ω ↦ b * E.card < ((edgeHits E T ω).card : ℝ)) ≤ Real.exp (-((b-a)^2) * k) := by
  have h := (edgeHits_boundedDifferences E T).upper_tail_of_sum_sq_le (hb.sum_sq_colorDegree_le ha hk)
    (mul_nonneg (sub_nonneg.mpr hab) (Nat.cast_nonneg E.card))
  refine (colorProb_mono (Q := fun ω ↦ (b-a)*E.card ≤ ((edgeHits E T ω).card : ℝ) - _)
    (fun ω hω ↦ by linarith only [hω, hm])).trans (h.trans_eq (congrArg Real.exp ?_))
  exact pool_tail_exponent (Nat.cast_ne_zero.mpr (card_ne_zero.mpr hE)) (Nat.cast_ne_zero.mpr hk.ne')

/-- At reserve rates at least `1/3` (in particular at least `.45`), the fraction
of assignments having fewer than `μ/10` usable connectors is at most `exp(-k/8100)`. -/
theorem prob_bothEdges_lt_tenth {E : Finset (V × V)} {k : ℕ} (hb : StarBalanced E k)
    (ha : PoolApart E) (hk : 0 < k) (hE : E.Nonempty) (P : V → J → Prop)
    (hP : ∀ e ∈ E, 1 / 3 ≤ prob (P e.1) ∧ 1 / 3 ≤ prob (P e.2)) :
    prob (fun ω ↦ 10 * (bothEdges E P ω).card < E.card) ≤ Real.exp (-(k : ℝ) / 8100) := by
  have hm : (1/9 : ℝ) * E.card ≤ 𝔼 ω, ((bothEdges E P ω).card : ℝ) := by
    rw [expect_card_bothEdges E P (fun _ he ↦ ha.ne he)]
    have hi (e) (he : e ∈ E) : (1/9:ℝ) ≤ prob (P e.1) * prob (P e.2) := calc
      _ = (1/3:ℝ) * (1/3) := by norm_num
      _ ≤ _ := mul_le_mul (hP e he).1 (hP e he).2 (by norm_num)
        ((show 0 ≤ (1/3:ℝ) by norm_num).trans (hP e he).1)
    simpa [mul_comm] using sum_le_sum hi
  have h := prob_edgeHits_lt_of_mean hb ha hk hE _ (by norm_num : (1/10:ℝ) ≤ 1/9) hm
  refine (colorProb_mono (Q := fun ω ↦ ((bothEdges E P ω).card : ℝ) < 1/10 * E.card)
    (fun ω hω ↦ ?_)).trans (h.trans_eq (congrArg Real.exp (by ring)))
  have hx : 10 * ((bothEdges E P ω).card : ℝ) < E.card := by exact_mod_cast hω
  linarith

/-- At selection rates at most `1/1024`, the fraction of assignments with more
than `μ/20` incident edges is at most `exp(-k/625)`. -/
theorem prob_touchEdges_gt_twentieth {E : Finset (V × V)} {k : ℕ} (hb : StarBalanced E k)
    (ha : PoolApart E) (hk : 0 < k) (hE : E.Nonempty) (P : V → J → Prop)
    (hP : ∀ e ∈ E, prob (P e.1) ≤ 1 / 1024 ∧ prob (P e.2) ≤ 1 / 1024) :
    prob (fun ω ↦ E.card < 20 * (touchEdges E P ω).card) ≤ Real.exp (-(k : ℝ) / 625) := by
  have hm : (𝔼 ω, ((touchEdges E P ω).card : ℝ)) ≤ (1/100:ℝ) * E.card := by
    refine (expect_card_touchEdges_le E P).trans ?_
    have hi (e) (he : e ∈ E) : prob (P e.1) + prob (P e.2) ≤ 1 / 100 := by
      linarith only [(hP e he).1, (hP e he).2]
    simpa [mul_comm] using sum_le_sum hi
  have h := prob_edgeHits_gt_of_mean hb ha hk hE _ (by norm_num : (1/100:ℝ) ≤ 1/20) hm
  refine (colorProb_mono (Q := fun ω ↦ (1/20:ℝ) * E.card < (touchEdges E P ω).card)
    (fun ω hω ↦ ?_)).trans (h.trans_eq (congrArg Real.exp (by ring)))
  have hx : (E.card : ℝ) < 20 * ((touchEdges E P ω).card : ℝ) := by exact_mod_cast hω
  linarith

end Edges

/-- The good event on a single fixed pool, in division-free integer form. -/
structure ColorPoolGood (E : Finset (V × V)) (R : Bool → V → J → Prop) (S : V → J → Prop)
    (ω : V → J) : Prop where
  reserve : ∀ j, E.card ≤ 10 * (bothEdges E (R j) ω).card
  primary : 20 * (touchEdges E S ω).card ≤ E.card

/-- Applicable even to a primary subfamily chosen *after* the coloring. -/
theorem ColorPoolGood.primary_subset {E H : Finset (V × V)} {R : Bool → V → J → Prop}
    {S : V → J → Prop} {ω : V → J} (good : ColorPoolGood E R S ω) (hH : H ⊆ touchEdges E S ω) :
    20 * H.card ≤ E.card := (Nat.mul_le_mul_left 20 (card_le_card hH)).trans good.primary

/-- Glue to the deterministic star-balanced selector. A primary demand can be
matched in either reserve with the original degree budget. -/
theorem ColorPoolGood.exists_connectors {E H : Finset (V × V)} {R : Bool → V → J → Prop}
    {S : V → J → Prop} {ω : V → J} (good : ColorPoolGood E R S ω) {k t M : ℕ}
    (hbal : StarBalanced E k) (hk : 0 < k) (hH : H ⊆ touchEdges E S ω) (ht : t ≤ H.card)
    (hM : t ≤ M) (j : Bool) :
    ∃ T ⊆ bothEdges E (R j) ω, T.card = t ∧ ∀ c, starDegree T c ≤ 40 * M / k + 1 := by
  have hp := good.primary_subset hH
  have hr := good.reserve j
  exact hbal.exists_balanced_connectors hk (fun _ he ↦ (mem_bothEdges.mp he).1) hr (by omega) hM

/-- Failure of either reserve or the single primary upper bound, on the unrestricted
coloring space. This is stronger than `4 * exp(-k/100000)`. Empty pools never fail. -/
theorem prob_not_colorPoolGood [Fintype V] [DecidableEq V] [Fintype J] [Nonempty J]
    {E : Finset (V × V)} {k : ℕ} (hb : StarBalanced E k) (ha : PoolApart E) (hk : 0 < k)
    (R : Bool → V → J → Prop) (S : V → J → Prop)
    (hR : ∀ j e, e ∈ E → 1 / 3 ≤ prob (R j e.1) ∧ 1 / 3 ≤ prob (R j e.2))
    (hS : ∀ e ∈ E, prob (S e.1) ≤ 1 / 1024 ∧ prob (S e.2) ≤ 1 / 1024) :
    prob (fun ω ↦ ¬ColorPoolGood E R S ω) ≤ 3 * Real.exp (-(k : ℝ) / 8100) := by
  classical
  rcases E.eq_empty_or_nonempty with rfl | hE
  · have good (ω : V → J) : ColorPoolGood ∅ R S ω :=
      ⟨by simp, by simp [touchEdges, edgeHits, colorFilter]⟩
    simp [prob, good, Real.exp_nonneg]
  let B (j : Bool) (ω : V → J) := 10 * (bothEdges E (R j) ω).card < E.card
  let U (ω : V → J) := E.card < 20 * (touchEdges E S ω).card
  have hm : prob (fun ω ↦ ¬ColorPoolGood E R S ω) ≤ prob (fun ω ↦ (∃ j, B j ω) ∨ U ω) :=
    colorProb_mono fun ω hn ↦ by
      by_contra h
      exact hn ⟨fun j ↦ le_of_not_gt (fun hj ↦ h (Or.inl ⟨j, hj⟩)), le_of_not_gt (fun hu ↦ h (Or.inr hu))⟩
  have hR' : prob (fun ω ↦ ∃ j, B j ω) ≤ 2 * Real.exp (-(k : ℝ) / 8100) := by
    refine (prob_exists_le_sum B).trans ?_
    simpa using sum_le_sum (s := (univ : Finset Bool)) (fun j _ ↦
      prob_bothEdges_lt_tenth hb ha hk hE (R j) (hR j))
  have hS' : prob U ≤ Real.exp (-(k : ℝ) / 8100) :=
    (prob_touchEdges_gt_twentieth hb ha hk hE S hS).trans (Real.exp_le_exp.mpr (by linarith only [Nat.cast_nonneg (α := ℝ) k]))
  exact (hm.trans (prob_or_le _ _)).trans ((add_le_add hR' hS').trans_eq (by ring))

section GraphAdapters

/-- Restrict a sampled set to a smaller fixed domain, with the caller's intersection. -/
theorem colorHits_eq_inter [DecidableEq V] {A Q : Finset V} (hAQ : A ⊆ Q) (P : V → J → Prop)
    (ω : V → J) : colorHits A P ω = A ∩ colorHits Q P ω := by
  ext v
  simp only [mem_inter, mem_colorHits]
  exact ⟨fun h ↦ ⟨h.1, hAQ h.1, h.2⟩, fun h ↦ ⟨h.1, h.2.2⟩⟩

variable [Fintype V] [DecidableEq V] [Fintype J] [Nonempty J]

/-- Relax both the bad test and its exponential rate to a deterministic lower bound `p`. -/
theorem prob_colorHits_quarter_of_card_le {A : Finset V} {p : ℕ} (hp : p ≤ A.card)
    (P : V → J → Prop) (hP : ∀ v ∈ A, 1 / 3 ≤ prob (P v)) :
    prob (fun ω ↦ 4 * (colorHits A P ω).card < p) ≤ Real.exp (-(p : ℝ) / 72) :=
  (colorProb_mono (fun _ hω ↦ Nat.lt_of_lt_of_le hω hp)).trans
    ((prob_colorHits_quarter A P hP).trans (Real.exp_le_exp.mpr (by gcongr)))

/-- General inverse-density test. A gap of `1/12` between the minimum
marginal and the requested rate `1/d` retains the exponent `-p/72`. -/
theorem prob_colorHits_density {A : Finset V} {p d : ℕ} (hp : p ≤ A.card) (hd : 0 < d)
    (P : V → J → Prop) (hP : ∀ v ∈ A, 1/(d:ℝ) + 1/12 ≤ prob (P v)) :
    prob (fun ω ↦ d * (colorHits A P ω).card < p) ≤ Real.exp (-(p:ℝ)/72) := by
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have h := prob_colorHits_lt A P (b := 1/(d:ℝ)) (by linarith : 1/(d:ℝ) ≤ 1/d + 1/12) hP
  refine (colorProb_mono (Q := fun ω ↦ ((colorHits A P ω).card:ℝ) < 1/d*A.card)
    (fun ω hω ↦ ?_)).trans (h.trans (Real.exp_le_exp.mpr ?_))
  · have hx : (d:ℝ)*(colorHits A P ω).card < A.card := by exact_mod_cast hω.trans_le hp
    rwa [one_div_mul_eq_div, lt_div_iff₀ hd', mul_comm]
  · have hc : (p:ℝ) ≤ A.card := by exact_mod_cast hp
    linarith

theorem prob_prior_density (G : SimpleGraph V) {Q : Finset V} {a z : V} {g i : ℕ}
    (ha : a ∈ Q) (hz : z ∈ robustLayer G Q a g i) (hr : 2 ≤ robustRank G Q a g z)
    {d : ℕ} (hd : 0 < d) (P : V → J → Prop) (hP : ∀ v ∈ Q, 1/(d:ℝ) + 1/12 ≤ prob (P v)) :
    prob (fun ω ↦ d * ((robustPrior G Q a g z) ∩ colorHits Q P ω).card < g) ≤
      Real.exp (-(g : ℝ) / 72) := by
  have hsub : robustPrior G Q a g z ⊆ Q := fun _ hw ↦ (robustPrior_spec G ha (by omega) hw).1
  simpa only [← colorHits_eq_inter hsub] using
    prob_colorHits_density (robustPrior_card G hz hr) hd P (fun v hv ↦ hP v (hsub hv))

theorem prob_degreeIn_density (G : SimpleGraph V) (Q : Finset V) (x : V) {p : ℕ}
    (hp : p ≤ degreeIn G Q x) {d : ℕ} (hd : 0 < d)
    (P : V → J → Prop) (hP : ∀ v ∈ Q, 1/(d:ℝ) + 1/12 ≤ prob (P v)) :
    prob (fun ω ↦ d * degreeIn G (colorHits Q P ω) x < p) ≤ Real.exp (-(p : ℝ) / 72) := by
  classical
  let A := Q.filter (G.Adj x)
  have hc : A.card = degreeIn G Q x := by
    unfold A degreeIn
    exact congrArg card (filter_congr fun _ _ ↦ Iff.rfl)
  have heq (ω) : (colorHits A P ω).card = degreeIn G (colorHits Q P ω) x := by
    unfold degreeIn
    congr 1; ext v
    simp only [A, mem_filter, mem_colorHits]
    aesop
  simpa only [heq] using prob_colorHits_density (hp.trans_eq hc.symm) hd P
    (fun v hv ↦ hP v (mem_filter.mp hv).1)

/-- Fixed robust prior test, in the intersection notation of `exists_single_route`.
For `g = r^958`, this costs `exp(-r^958/72)` for a root/vertex pair of rank ≥ 2. -/
theorem prob_prior_quarter (G : SimpleGraph V) {Q : Finset V} {a z : V} {g i : ℕ}
    (ha : a ∈ Q) (hz : z ∈ robustLayer G Q a g i) (hr : 2 ≤ robustRank G Q a g z)
    (P : V → J → Prop) (hP : ∀ v ∈ Q, 1 / 3 ≤ prob (P v)) :
    prob (fun ω ↦ 4 * ((robustPrior G Q a g z) ∩ colorHits Q P ω).card < g) ≤
      Real.exp (-(g : ℝ) / 72) :=
  prob_prior_density G ha hz hr (d := 4) (by decide) P fun v hv ↦ by norm_num; linarith only [hP v hv]

/-- Fixed base-neighbor test (e.g. `p = r^839` for an augmented endpoint, or
`p = r^980` for a core vertex). Here `Q` is the actual core. -/
theorem prob_degreeIn_quarter (G : SimpleGraph V) (Q : Finset V) (x : V) {p : ℕ}
    (hp : p ≤ degreeIn G Q x) (P : V → J → Prop) (hP : ∀ v ∈ Q, 1 / 3 ≤ prob (P v)) :
    prob (fun ω ↦ 4 * degreeIn G (colorHits Q P ω) x < p) ≤ Real.exp (-(p : ℝ) / 72) :=
  prob_degreeIn_density G Q x hp (d := 4) (by decide) P fun v hv ↦ by norm_num; linarith only [hP v hv]

end GraphAdapters

/- Concrete even coins and the two-reserve convention. -/

/-- One value, zero, selects exactly the eligible vertices that draw it. -/
def coinSelect (E : Finset V) {q : ℕ} (v : V) (a : Fin q) : Prop := v ∈ E ∧ a.val = 0

/-- The half-coin split. At `h=8192` this is definitionally the `side` predicate
of `EG.Terminal` on `Fin 16384`, with `false` denoting the lower half. -/
def coinSide (h : ℕ) (j : Bool) (a : Fin (2*h)) : Prop := if j then h ≤ a.val else a.val < h

/-- Every nonlow nonselected vertex goes to its own half's reserve. On an eligible
vertex this excludes zero, exactly as in the terminal-transfer `reserve` predicate. -/
def coinReserve (E L : Finset V) (h : ℕ) (j : Bool) (v : V) (a : Fin (2*h)) : Prop :=
  v ∉ L ∧ ¬coinSelect E v a ∧ coinSide h j a

/-- On low vertices the half-coins give two equally likely sides. -/
def coinLow (L : Finset V) (h : ℕ) (j : Bool) (v : V) (a : Fin (2*h)) : Prop := v ∈ L ∧ coinSide h j a

/-- The five classes in the two-reserve coin scheme. -/
inductive ColorClass where
  | selected | reserve (j : Bool) | low (j : Bool)
  deriving DecidableEq

/-- A single-valued partition of all vertices (locally, before assembling the sample). -/
noncomputable def classifyCoin (E L : Finset V) (h : ℕ) (v : V) (a : Fin (2*h)) : ColorClass :=
  open scoped Classical in
  let b := decide (h ≤ a.val)
  if v ∈ L then .low b else if coinSelect E v a then .selected else .reserve b

theorem classifyCoin_selected_iff {E L : Finset V} (hd : Disjoint E L) {h : ℕ} (v : V) (a : Fin (2*h)) :
    classifyCoin E L h v a = .selected ↔ coinSelect E v a := by
  classical
  by_cases hl : v ∈ L
  · have he : v ∉ E := fun hv ↦ disjoint_left.mp hd hv hl
    simp [classifyCoin, hl, coinSelect, he]
  · by_cases hs : coinSelect E v a <;> simp [classifyCoin, hl, hs]

private lemma decide_coin_side (h : ℕ) (j : Bool) (a : Fin (2*h)) :
    decide (h ≤ a.val) = j ↔ coinSide h j a := by cases j <;> simp [coinSide]

theorem classifyCoin_reserve_iff (E L : Finset V) (h : ℕ) (j : Bool) (v : V) (a : Fin (2*h)) :
    classifyCoin E L h v a = .reserve j ↔ coinReserve E L h j v a := by
  classical
  by_cases hl : v ∈ L <;> by_cases hs : coinSelect E v a <;>
    simp [classifyCoin, hl, hs, coinReserve, decide_coin_side]

theorem classifyCoin_low_iff (E L : Finset V) (h : ℕ) (j : Bool) (v : V) (a : Fin (2*h)) :
    classifyCoin E L h v a = .low j ↔ coinLow L h j v a := by
  classical
  by_cases hl : v ∈ L <;> by_cases hs : coinSelect E v a <;>
    simp [classifyCoin, hl, hs, coinLow, decide_coin_side]

theorem coinReserve_iff_of_eligible {E L : Finset V} {v : V} (hv : v ∈ E) (hl : v ∉ L)
    (h : ℕ) (j : Bool) (a : Fin (2*h)) : coinReserve E L h j v a ↔ a.val ≠ 0 ∧ coinSide h j a := by
  simp [coinReserve, coinSelect, hv, hl]

private theorem prob_coin_zero {q : ℕ} (hq : 0 < q) : prob (fun a : Fin q ↦ a.val = 0) = 1 / q := by
  classical
  have heq : (univ.filter fun a : Fin q ↦ a.val = 0) = {⟨0,hq⟩} := by
    ext a; simp [Fin.ext_iff]
  rw [colorProb_eq_card_filter, heq]; simp

/-- Marginal rate exactly `1/q` for eligible vertices and zero off them. -/
theorem prob_coinSelect [DecidableEq V] {q : ℕ} (hq : 0 < q) (E : Finset V) (v : V) :
    prob (coinSelect E (q := q) v) = if v ∈ E then 1 / (q : ℝ) else 0 := by
  change prob (fun a : Fin q ↦ v ∈ E ∧ a.val = 0) = _
  by_cases hv : v ∈ E
  · simpa [hv] using prob_coin_zero hq
  · simp [hv, prob]

/-- For the singleton mark on `Fin q`, fewer than `#E/(2q)` selected eligible
vertices has probability at most `exp(-#E/(8q))`, even when `E` is empty. -/
theorem prob_coinSelect_eligible [Fintype V] [DecidableEq V] (E : Finset V) {q : ℕ} (hq : 0 < q) :
    prob (fun ω : V → Fin q ↦ (2*q) * (colorHits E (coinSelect E) ω).card < E.card) ≤
      Real.exp (-(E.card : ℝ) / (8*q)) := by
  let : NeZero q := ⟨hq.ne'⟩
  apply prob_colorHits_half_rate_mul E _ hq
  intro v hv; rw [prob_coinSelect hq, if_pos hv]

/-- Exact rate of either half; the proof counts an interval, not all assignments. -/
theorem prob_coinSide {h : ℕ} (hh : 0 < h) (j : Bool) : prob (coinSide h j) = 1 / 2 := by
  classical
  let mid : Fin (2*h) := ⟨h, by omega⟩
  have hh' : (h : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hh.ne'
  cases j
  · have heq : univ.filter (coinSide h false) = Iio mid := by
      ext a; simp only [mem_filter, mem_univ, true_and, mem_Iio]; rfl
    rw [colorProb_eq_card_filter, heq, Fin.card_Iio, Fintype.card_fin]; dsimp [mid]; push_cast; field_simp
  · have heq : univ.filter (coinSide h true) = Ici mid := by
      ext a; simp only [mem_filter, mem_univ, true_and, mem_Ici]; rfl
    rw [colorProb_eq_card_filter, heq, Fin.card_Ici, Fintype.card_fin]
    have hn : 2*h-mid.val = h := by dsimp [mid]; omega
    rw [hn]; push_cast; field_simp

theorem prob_coinLow {L : Finset V} {v : V} (hv : v ∈ L) {h : ℕ} (hh : 0 < h) (j : Bool) :
    prob (coinLow L h j v) = 1 / 2 := by
  change prob (fun a ↦ v ∈ L ∧ coinSide h j a) = _
  simpa only [hv, true_and] using prob_coinSide hh j

/-- At most the single zero atom is removed from the vertex's own half. -/
theorem prob_coinReserve_lower (E : Finset V) {L : Finset V} {v : V} (hv : v ∉ L) {h : ℕ}
    (hh : 0 < h) (j : Bool) : 1/2 - 1/(2*(h : ℝ)) ≤ prob (coinReserve E L h j v) := by
  have hle : prob (coinSide h j) ≤ prob (coinReserve E L h j v) + prob (fun a : Fin (2*h) ↦ a.val = 0) :=
    (colorProb_mono fun a (ha : coinSide h j a) ↦
      show coinReserve E L h j v a ∨ a.val = 0 from by
        by_cases hz : a.val = 0
        · exact Or.inr hz
        · exact Or.inl ⟨hv, fun hs ↦ hz hs.2, ha⟩).trans (prob_or_le _ _)
  rw [prob_coinSide hh, prob_coin_zero (by omega)] at hle
  push_cast at hle
  linarith only [hle]

/-- A uniform `9/20=.45` lower bound at every nonlow vertex for coins of size ≥20. -/
theorem prob_coinReserve_ge (E : Finset V) {L : Finset V} {v : V} (hv : v ∉ L) {h : ℕ}
    (hh : 10 ≤ h) (j : Bool) : 9/20 ≤ prob (coinReserve E L h j v) := by
  have hh' : (10 : ℝ) ≤ h := by exact_mod_cast hh
  have hd : (1:ℝ)/(2*h) ≤ 1/20 := by gcongr; linarith
  linarith only [prob_coinReserve_lower E hv (show 0 < h by omega) j, hd]

/- Finite families and integration with a concrete core setup. -/

/-- Union bound for failure of any one of a family of good events, without
independence. The index type may itself depend on the fixed graph or setup. -/
theorem prob_not_forall_color_le {I Ω : Type*} [Fintype I] [Fintype Ω] (G : I → Ω → Prop)
    (p : I → ℝ) (h : ∀ i, prob (fun ω ↦ ¬G i ω) ≤ p i) :
    prob (fun ω ↦ ¬∀ i, G i ω) ≤ ∑ i, p i :=
  (colorProb_mono (fun ω (hn : ¬∀ i, G i ω) ↦ Classical.not_forall.mp hn)).trans
    ((prob_exists_le_sum (fun i ω ↦ ¬G i ω)).trans (sum_le_sum fun i _ ↦ h i))

/-- Common-bound form of the finite union bound. -/
theorem prob_not_forall_color_le_card {I Ω : Type*} [Fintype I] [Fintype Ω] (G : I → Ω → Prop)
    {p : ℝ} (h : ∀ i, prob (fun ω ↦ ¬G i ω) ≤ p) :
    prob (fun ω ↦ ¬∀ i, G i ω) ≤ (Fintype.card I : ℝ) * p := by
  simpa using prob_not_forall_color_le G (fun _ ↦ p) h

/-- Union bound for two whole color-good events, e.g. combining with a terminal
transfer bound on the *same* color assignment. -/
theorem prob_not_and_color_le {Ω : Type*} [Fintype Ω] {A B : Ω → Prop} {p q : ℝ}
    (ha : prob (fun ω ↦ ¬A ω) ≤ p) (hb : prob (fun ω ↦ ¬B ω) ≤ q) :
    prob (fun ω ↦ ¬(A ω ∧ B ω)) ≤ p + q := by
  classical
  exact (colorProb_mono (fun ω (h : ¬(A ω ∧ B ω)) ↦ not_and_or.mp h)).trans
    ((prob_or_le _ _).trans (add_le_add ha hb))

/-- Extraction only *after* adding all desired failure probabilities. -/
theorem exists_color_of_bad_prob_lt_one {Ω : Type*} [Fintype Ω] [Nonempty Ω] (A : Ω → Prop)
    (h : prob (fun ω ↦ ¬A ω) < 1) : ∃ ω, A ω := by
  classical
  by_contra! hn
  simp [prob_eq_expect, hn] at h

private theorem prob_not_guard_color_le {Ω : Type*} [Fintype Ω] (H : Prop) (A : Ω → Prop)
    {δ : ℝ} (hδ : 0 ≤ δ) (ha : H → prob (fun ω ↦ ¬A ω) ≤ δ) :
    prob (fun ω ↦ ¬(H → A ω)) ≤ δ := by
  classical
  by_cases h : H
  · simpa [h] using ha h
  · simpa [h, prob] using hδ

/-- An arbitrary fixed finite family of neighbor sets and vertex-dependent masks.
The bad event retains its full `V → J` domain for further union bounds. -/
theorem prob_not_quarter_family {I : Type*} [Fintype I] [Fintype V] [DecidableEq V]
    [Fintype J] [Nonempty J] (A : I → Finset V) (P : I → V → J → Prop)
    (hP : ∀ i v, v ∈ A i → 1/3 ≤ prob (P i v)) :
    prob (fun ω ↦ ¬∀ i, (A i).card ≤ 4 * (colorHits (A i) (P i) ω).card) ≤
      ∑ i, Real.exp (-((A i).card : ℝ) / 72) :=
  prob_not_forall_color_le _ _ fun i ↦ by simpa using prob_colorHits_quarter (A i) (P i) (hP i)

namespace Setup

variable [Fintype V] {G : SimpleGraph V} {F : Finset V} {r : ℕ}

/-- Simultaneous neighborhood tests for one reserve. Ranks and potential
neighbors are in the original, uncolored core. `prior` ranges over **all** roots,
not merely the anchor finally chosen by the router. -/
structure ColorNeighborhoods [DecidableEq V] (s : Setup G F r) (P : V → J → Prop)
    (ω : V → J) (den : ℕ := 4) : Prop where
  prior : ∀ Q ∈ s.parts, ∀ a ∈ Q, ∀ z, 2 ≤ robustRank G Q a (r^958) z →
    r^958 ≤ den * ((robustPrior G Q a (r^958) z) ∩ colorHits Q P ω).card
  augmented : ∀ x, x ∉ s.low → r^839 ≤ den * degreeIn G (colorHits (s.label x) P ω) x
  core : ∀ Q ∈ s.parts, ∀ x ∈ Q, r^980 ≤ den * degreeIn G (colorHits Q P ω) x

/-- At most `m²` root/vertex tests and `m` tests for each of the two degree
conditions. No factor for the number of all subsets of vertices: the root fixes its label. -/
noncomputable def neighborhoodError (m r : ℕ) : ℝ :=
  (m : ℝ)^2 * Real.exp (-(r : ℝ)^958/72) +
    ((m : ℝ) * Real.exp (-(r : ℝ)^839/72) + (m : ℝ) * Real.exp (-(r : ℝ)^980/72))

theorem prob_not_colorNeighborhoods_density [DecidableEq V] [Fintype J] [Nonempty J] (s : Setup G F r)
    {den : ℕ} (hd : 0 < den) (P : V → J → Prop) (hP : ∀ v, v ∉ s.low → 1/(den:ℝ) + 1/12 ≤ prob (P v)) :
    prob (fun ω ↦ ¬s.ColorNeighborhoods P ω den) ≤ neighborhoodError (Fintype.card V) r := by
  classical
  have hpQ {Q} (hQ : Q ∈ s.parts) (v) (hv : v ∈ Q) := hP v (disjoint_left.mp (s.disjoint_low hQ) hv)
  let prior (t : V × V) (ω : V → J) :=
    let Q := s.label t.1
    (Q ∈ s.parts ∧ t.1 ∈ Q ∧ 2 ≤ robustRank G Q t.1 (r^958) t.2) →
      r^958 ≤ den * ((robustPrior G Q t.1 (r^958) t.2) ∩ colorHits Q P ω).card
  let aug (x : V) (ω : V → J) := x ∉ s.low → r^839 ≤ den * degreeIn G (colorHits (s.label x) P ω) x
  let core (x : V) (ω : V → J) :=
    (s.label x ∈ s.parts ∧ x ∈ s.label x) → r^980 ≤ den * degreeIn G (colorHits (s.label x) P ω) x
  have hprior (t) : prob (fun ω ↦ ¬prior t ω) ≤ Real.exp (-(r : ℝ)^958/72) := by
    apply prob_not_guard_color_le _ _ (Real.exp_nonneg _)
    rintro ⟨hQ, ha, hRank⟩
    have hreach : ∃ i, t.2 ∈ robustLayer G (s.label t.1) t.1 (r^958) i := by
      by_contra hn
      simp [robustRank, hn] at hRank
    obtain ⟨i, hi⟩ := hreach
    simpa using prob_prior_density G ha hi hRank hd P (hpQ hQ)
  have haug (x) : prob (fun ω ↦ ¬aug x ω) ≤ Real.exp (-(r : ℝ)^839/72) := by
    apply prob_not_guard_color_le _ _ (Real.exp_nonneg _); intro hx
    simpa using prob_degreeIn_density G _ x (s.aug_degree x hx) hd P (hpQ (s.label_mem_iff.mpr hx))
  have hcore (x) : prob (fun ω ↦ ¬core x ω) ≤ Real.exp (-(r : ℝ)^980/72) := by
    apply prob_not_guard_color_le _ _ (Real.exp_nonneg _); rintro ⟨hQ, hx⟩
    simpa using prob_degreeIn_density G _ x (s.core_degree hQ hx) hd P (hpQ hQ)
  have htransfer (ω) (h : (∀ t, prior t ω) ∧ (∀ x, aug x ω) ∧ (∀ x, core x ω)) : s.ColorNeighborhoods P ω den := by
    refine ⟨?_, h.2.1, ?_⟩
    · intro Q hQ a ha z hr
      have he := s.label_of_mem hQ ha
      have h := h.1 (a,z)
      simp only [prior, he] at h
      exact h ⟨hQ, ha, hr⟩
    · intro Q hQ x hx
      have he := s.label_of_mem hQ hx
      have h := h.2.2 x
      simp only [core, he] at h
      exact h ⟨hQ,hx⟩
  refine (colorProb_mono fun ω hn h ↦ hn (htransfer ω h)).trans ?_
  simpa [neighborhoodError, pow_two] using prob_not_and_color_le (prob_not_forall_color_le_card prior hprior)
    (prob_not_and_color_le (prob_not_forall_color_le_card aug haug) (prob_not_forall_color_le_card core hcore))

theorem prob_not_colorNeighborhoods [DecidableEq V] [Fintype J] [Nonempty J] (s : Setup G F r)
    (P : V → J → Prop) (hP : ∀ v, v ∉ s.low → 1/3 ≤ prob (P v)) :
    prob (fun ω ↦ ¬s.ColorNeighborhoods P ω) ≤ neighborhoodError (Fintype.card V) r :=
  s.prob_not_colorNeighborhoods_density (den := 4) (by decide) P fun v hv ↦ by norm_num; linarith only [hP v hv]

/-- A complete good-coloring event for one setup and an arbitrary fixed indexed
family of residual pools. The same assignment can separately satisfy a low transfer event. -/
structure SamplingGood [DecidableEq V] {I : Type*} (s : Setup G F r) (E : I → Finset (V × V))
    (R : Bool → V → J → Prop) (S : V → J → Prop) (q : ℕ) (ω : V → J) : Prop where
  selected : s.eligible.card ≤ (2*q) * (colorHits s.eligible S ω).card
  nbrs : ∀ j, s.ColorNeighborhoods (R j) ω
  pools : ∀ i, ColorPoolGood (E i) R S ω

/-- The full budget with explicit polynomial prefactors. Each pool is charged
only a constant number of tests, regardless of its size. -/
noncomputable def samplingError (m r eligible pairs q k : ℕ) : ℝ :=
  Real.exp (-(eligible : ℝ)/(2*(q : ℝ)^2)) +
    (2 * neighborhoodError m r + (pairs : ℝ) * (3 * Real.exp (-(k : ℝ)/8100)))

/-- Generic full-product bound. The residual pools need not be disjoint from
one another: concentration is proved before combining their bad events. -/
theorem prob_not_samplingGood [DecidableEq V] [Fintype J] [Nonempty J] {I : Type*} [Fintype I]
    (s : Setup G F r) (E : I → Finset (V × V)) (R : Bool → V → J → Prop) (S : V → J → Prop)
    {q k : ℕ} (hq : 0 < q) (hk : 0 < k) (hbal : ∀ i, StarBalanced (E i) k)
    (hsep : ∀ i, PoolApart (E i)) (hend : ∀ i e, e ∈ E i → e.1 ∉ s.low ∧ e.2 ∉ s.low)
    (hR : ∀ j v, v ∉ s.low → 1/3 ≤ prob (R j v)) (hS : ∀ v, prob (S v) ≤ 1/1024)
    (hElig : ∀ v ∈ s.eligible, 1/(q : ℝ) ≤ prob (S v)) :
    prob (fun ω ↦ ¬s.SamplingGood E R S q ω) ≤
      samplingError (Fintype.card V) r s.eligible.card (Fintype.card I) q k := by
  have h₁ := prob_colorHits_half_rate s.eligible S hq hElig
  have h₂ := prob_not_forall_color_le_card _ (fun j ↦ s.prob_not_colorNeighborhoods (R j) (hR j))
  have h₃ := prob_not_forall_color_le_card _ (fun i ↦ prob_not_colorPoolGood (hbal i) (hsep i) hk R S
    (fun j e he ↦ ⟨hR j _ (hend i e he).1, hR j _ (hend i e he).2⟩) (fun e _ ↦ ⟨hS e.1, hS e.2⟩))
  have h₁' : prob (fun ω ↦ ¬s.eligible.card ≤ (2*q) * (colorHits s.eligible S ω).card) ≤
      Real.exp (-(s.eligible.card : ℝ)/(2*(q : ℝ)^2)) := by
    simpa only [not_le] using h₁
  refine (colorProb_mono (Q := fun ω ↦ ¬(s.eligible.card ≤ (2*q) * (colorHits s.eligible S ω).card ∧
    (∀ j, s.ColorNeighborhoods (R j) ω) ∧ ∀ i, ColorPoolGood (E i) R S ω))
    (fun _ hn h ↦ hn ⟨h.1, h.2.1, h.2.2⟩)).trans ?_
  simpa only [samplingError, Fintype.card_bool, Nat.cast_ofNat] using
    prob_not_and_color_le h₁' (prob_not_and_color_le h₂ h₃)

/-- The fully instantiated two-reserve coin scheme. Take `h=512` for the
`1/1024` selection rate and `h=8192` for the coordinated terminal-transfer mask. -/
theorem prob_not_samplingGood_coin [DecidableEq V] {I : Type*} [Fintype I]
    (s : Setup G F r) (E : I → Finset (V × V)) {h k : ℕ} (hh : 512 ≤ h) (hk : 0 < k)
    (hbal : ∀ i, StarBalanced (E i) k) (hsep : ∀ i, PoolApart (E i))
    (hend : ∀ i e, e ∈ E i → e.1 ∉ s.low ∧ e.2 ∉ s.low) :
    prob (fun ω ↦ ¬s.SamplingGood E (coinReserve s.eligible s.low h) (coinSelect s.eligible) (2*h) ω) ≤
      samplingError (Fintype.card V) r s.eligible.card (Fintype.card I) (2*h) k := by
  have hq : 0 < 2*h := by omega
  let : NeZero (2*h) := ⟨hq.ne'⟩
  apply s.prob_not_samplingGood E _ _ hq hk hbal hsep hend
  · intro j v hv
    exact (by norm_num : (1/3:ℝ) ≤ 9/20).trans (prob_coinReserve_ge _ hv (by omega) j)
  · intro v
    rw [prob_coinSelect hq]
    split_ifs
    · gcongr
      exact_mod_cast (show 1024 ≤ 2*h by omega)
    · norm_num
  · intro v hv
    rw [prob_coinSelect hq, if_pos hv]

/-- The cardinality guarantee for the selected set measured against the graph order,
not just against the eligible set. -/
theorem SamplingGood.selected_mass [DecidableEq V] {I : Type*} {s : Setup G F r}
    {E : I → Finset (V × V)} {R : Bool → V → J → Prop} {S : V → J → Prop} {q : ℕ} {ω : V → J}
    (good : s.SamplingGood E R S q ω) : Fintype.card V ≤ (16*q) * (colorHits s.eligible S ω).card :=
  (s.eligible_card.trans (Nat.mul_le_mul_left 8 good.selected)).trans_eq (by ring)

/-- The prior-set input for the single-route API, for any `K` with `4*K ≤ r^958`. -/
theorem ColorNeighborhoods.prior_ge [DecidableEq V] {s : Setup G F r} {P : V → J → Prop} {ω : V → J}
    (good : s.ColorNeighborhoods P ω) {Q : Finset V} (hQ : Q ∈ s.parts) {K : ℕ} (hK : 4*K ≤ r^958) :
    ∀ a ∈ colorHits Q P ω, ∀ z ∈ colorHits Q P ω, 2 ≤ robustRank G Q a (r^958) z →
      K ≤ ((robustPrior G Q a (r^958) z) ∩ colorHits Q P ω).card := by
  intro a ha z _ hr
  have := good.prior Q hQ a (mem_colorHits.mp ha).1 z hr
  omega

/-- For large `r` all five terms of the *combined* bad-probability budget sum
to less than any prescribed `ε > 0`. The scale threshold depends only on the fixed
coin size `q`, the power bounding the number of pools, and `ε`, not on any graph,
pool family, or number of eligible vertices. -/
theorem eventually_samplingError_lt (q d : ℕ) (hq : 0 < q) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r : ℕ in Filter.atTop, ∀ m e pairs k : ℕ, r^1000 ≤ m → m ≤ r^1001 →
      m ≤ 8*e → pairs ≤ r^d → r^400 ≤ k → samplingError m r e pairs q k < ε := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hδ : 0 < ε/16 := by positivity
  filter_upwards [
    (tendsto_pow_mul_exp_neg_pow_div 0 (d := 1000) (c := 16*(q:ℝ)^2) (by decide) (by positivity)).eventually_lt_const hδ,
    (tendsto_pow_mul_exp_neg_pow_div 2002 (d := 958) (c := 72) (by decide) (by norm_num)).eventually_lt_const hδ,
    (tendsto_pow_mul_exp_neg_pow_div 1001 (d := 839) (c := 72) (by decide) (by norm_num)).eventually_lt_const hδ,
    (tendsto_pow_mul_exp_neg_pow_div 1001 (d := 980) (c := 72) (by decide) (by norm_num)).eventually_lt_const hδ,
    (tendsto_pow_mul_exp_neg_pow_div d (d := 400) (c := 8100) (by decide) (by norm_num)).eventually_lt_const hδ]
    with r hs hp ha hc he
  intro m e pairs k hlo hhi heL hn hk
  have he' : (r:ℝ)^1000 ≤ 8*(e:ℝ) := by exact_mod_cast hlo.trans heL
  have hm' : (m:ℝ) ≤ (r:ℝ)^1001 := by exact_mod_cast hhi
  have hn' : (pairs:ℝ) ≤ (r:ℝ)^d := by exact_mod_cast hn
  have hk' : (r:ℝ)^400 ≤ (k:ℝ) := by exact_mod_cast hk
  have hm₂ : (m:ℝ)^2 ≤ (r:ℝ)^2002 := calc
    _ ≤ ((r:ℝ)^1001)^2 := by gcongr
    _ = _ := (pow_mul ..).symm
  have hsel : Real.exp (-(e:ℝ)/(2*(q:ℝ)^2)) < ε/16 := by
    simp only [pow_zero, one_mul] at hs
    refine lt_of_le_of_lt (Real.exp_le_exp.mpr ?_) hs
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_right he' (sq_nonneg (q:ℝ))]
  have hpri := (mul_le_mul_of_nonneg_right hm₂ (Real.exp_nonneg _)).trans_lt hp
  have haug := (mul_le_mul_of_nonneg_right hm' (Real.exp_nonneg _)).trans_lt ha
  have hcore := (mul_le_mul_of_nonneg_right hm' (Real.exp_nonneg _)).trans_lt hc
  have hed : (pairs:ℝ)*Real.exp (-(k:ℝ)/8100) < ε/16 := by
    refine lt_of_le_of_lt ?_ he
    exact mul_le_mul hn' (Real.exp_le_exp.mpr (by linarith only [hk'])) (Real.exp_nonneg _) (by positivity)
  unfold samplingError neighborhoodError
  linarith only [hsel, hpri, haug, hcore, hed, hε]

end Setup

/- The three-reservoir scheme for the direct paired-leg low phase. -/

abbrev TriCoin := Fin 16384

/-- Low-phase reserve: the bottom quarter less the eligible selected vertices. -/
def triStar (eligible low : Finset V) (v : V) (a : TriCoin) : Prop :=
  v ∉ low ∧ ¬coinSelect eligible v a ∧ a.val < 4096

/-- The two high-phase masks have exactly 6144 values each, disjoint from the bottom quarter. -/
def triReserve (low : Finset V) (j : Bool) (v : V) (a : TriCoin) : Prop :=
  v ∉ low ∧ (if j then 10240 ≤ a.val else 4096 ≤ a.val ∧ a.val < 10240)

theorem prob_triReserve {low : Finset V} {v : V} (hv : v ∉ low) (j : Bool) :
    prob (triReserve low j v) = 3/8 := by
  classical
  let lo : TriCoin := ⟨4096, by decide⟩
  let hi : TriCoin := ⟨10240, by decide⟩
  rw [colorProb_eq_card_filter, Fintype.card_fin]
  cases j
  · have he : univ.filter (triReserve low false v) = Ico lo hi := by
      ext a; simp [triReserve, hv, Fin.le_def, Fin.lt_def, lo, hi]
    rw [he, Fin.card_Ico]; norm_num [lo, hi]
  · have he : univ.filter (triReserve low true v) = Ici hi := by
      ext a; simp [triReserve, hv, Fin.le_def, hi]
    rw [he, Fin.card_Ici]; norm_num [hi]

theorem prob_triStar_lower (eligible : Finset V) {low : Finset V} {v : V} (hv : v ∉ low) :
    1/4 - 1/16384 ≤ prob (triStar eligible low v) := by
  classical
  have hq : prob (fun a : TriCoin ↦ a.val < 4096) = 1/4 := by
    let lo : TriCoin := ⟨4096, by decide⟩
    have he : (univ.filter fun a : TriCoin ↦ a.val < 4096) = Iio lo := by
      ext a; simp [lo, Fin.lt_def]
    rw [colorProb_eq_card_filter, he, Fin.card_Iio, Fintype.card_fin]; norm_num [lo]
  have h : prob (fun a : TriCoin ↦ a.val < 4096) ≤
      prob (triStar eligible low v) + prob (fun a : TriCoin ↦ a.val = 0) :=
    (colorProb_mono (P := fun a : TriCoin ↦ a.val < 4096) (Q := fun a ↦ triStar eligible low v a ∨ a.val = 0) (fun a ha ↦ by
      by_cases hz : a.val = 0
      · exact Or.inr hz
      · exact Or.inl ⟨hv, fun hs ↦ hz hs.2, ha⟩)).trans (prob_or_le _ _)
  rw [hq, prob_coin_zero (by decide)] at h
  norm_num at h ⊢; linarith

namespace Setup

variable [Fintype V] [DecidableEq V] {G : SimpleGraph V} {F : Finset V} {r : ℕ}

/-- Both high colors pass the original quarter-tests; the independent uniform
product also passes eighth-tests for the sparse low-phase reserve. -/
def TriGood {I : Type*} (s : Setup G F r) (E : I → Finset (V × V)) (ω : V → TriCoin) : Prop :=
  s.SamplingGood E (triReserve s.low) (coinSelect s.eligible) 16384 ω ∧
    s.ColorNeighborhoods (triStar s.eligible s.low) ω 8

theorem prob_not_triGood {I : Type*} [Fintype I] (s : Setup G F r) (E : I → Finset (V × V))
    {k : ℕ} (hk : 0 < k) (hbal : ∀ i, StarBalanced (E i) k) (hsep : ∀ i, PoolApart (E i))
    (hend : ∀ i e, e ∈ E i → e.1 ∉ s.low ∧ e.2 ∉ s.low) :
    prob (fun ω ↦ ¬s.TriGood E ω) ≤ 2 * samplingError (Fintype.card V) r s.eligible.card (Fintype.card I) 16384 k := by
  have h := s.prob_not_samplingGood E (triReserve s.low) (coinSelect s.eligible) (q := 16384)
    (by decide) hk hbal hsep hend (fun j _ hv ↦ by rw [prob_triReserve hv j]; norm_num)
    (fun v ↦ by rw [prob_coinSelect (by decide)]; split_ifs <;> norm_num)
    (fun v hv ↦ by rw [prob_coinSelect (by decide), if_pos hv])
  have hs := s.prob_not_colorNeighborhoods_density (den := 8) (by decide) (triStar s.eligible s.low)
    (fun v hv ↦ (by norm_num : 1/(8:ℝ) + 1/12 ≤ 1/4 - 1/16384).trans (prob_triStar_lower _ hv))
  refine (prob_not_and_color_le h hs).trans ?_
  have hn : 0 ≤ neighborhoodError (Fintype.card V) r := by unfold neighborhoodError; positivity
  unfold samplingError
  linarith only [hn, Real.exp_nonneg (-(s.eligible.card:ℝ)/(2*(16384:ℝ)^2)),
    mul_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card I)) (mul_nonneg (by norm_num : (0:ℝ) ≤ 3)
      (Real.exp_nonneg (-(k:ℝ)/8100)))]

/-- Raw-finset certificate for one active color. Intersect the color with the
*actual* core to form the single-route reservoir. -/
structure ReservoirCert (s : Setup G F r) (U : Finset V) : Prop where
  disjoint_low : Disjoint U s.low
  prior : ∀ Q ∈ s.parts, ∀ a ∈ Q, ∀ z, 2 ≤ robustRank G Q a (r^958) z →
    r^956 ≤ ((robustPrior G Q a (r^958) z) ∩ (Q ∩ U)).card
  augmented : ∀ x, x ∉ s.low → r^837 ≤ degreeIn G (s.label x ∩ U) x
  core : ∀ Q ∈ s.parts, ∀ x ∈ Q, r^978 ≤ degreeIn G (Q ∩ U) x

theorem ReservoirCert.card_inter {s : Setup G F r} {U : Finset V} (hu : s.ReservoirCert U)
    {Q : Finset V} (hQ : Q ∈ s.parts) : r^978 ≤ (Q ∩ U).card := by
  obtain ⟨x,hx⟩ := card_pos.mp (Nat.lt_of_lt_of_le (by decide : 0 < 2) (s.two_le_card Q hQ))
  have h := hu.core Q hQ x hx
  classical
  exact h.trans (card_le_card (filter_subset ..))

private theorem ColorNeighborhoods.toReservoirCert {s : Setup G F r} {P : V → J → Prop} {ω : V → J}
    {d : ℕ} (good : s.ColorNeighborhoods P ω d) (hd : 0 < d) (hdr : d ≤ r)
    (hL : ∀ v a, P v a → v ∉ s.low) : s.ReservoirCert (colorHits univ P ω) := by
  have hr := hd.trans_le hdr
  have he (Q : Finset V) := colorHits_eq_inter (subset_univ Q) P ω
  refine ⟨disjoint_left.mpr (fun _ hv ↦ hL _ _ (mem_colorHits.mp hv).2), ?_, ?_, ?_⟩
  · intro Q hQ a ha z hz
    have hb := good.prior Q hQ a ha z hz; rw [he] at hb
    exact Nat.le_of_mul_le_mul_left ((const_mul_pow_le_pow (a := 956) hdr (by decide) hr).trans hb) hd
  · intro x hx
    have hb := good.augmented x hx; rw [he] at hb
    exact Nat.le_of_mul_le_mul_left ((const_mul_pow_le_pow (a := 837) hdr (by decide) hr).trans hb) hd
  · intro Q hQ x hx
    have hb := good.core Q hQ x hx; rw [he] at hb
    exact Nat.le_of_mul_le_mul_left ((const_mul_pow_le_pow (a := 978) hdr (by decide) hr).trans hb) hd

/-- Data consumed by the paired-leg and high phases, with no coins or probability
in the interface. `Z` is `R*`; the high reservoirs are `R false` and `R true`. -/
structure SampledCores {I : Type*} (s : Setup G F r) (E : I → Finset (V × V))
    (S Z : Finset V) (R : Bool → Finset V) : Prop where
  selected_subset : S ⊆ s.eligible
  selected_mass : Fintype.card V ≤ 262144 * S.card
  cover : S ∪ Z ∪ R false ∪ R true = univ \ s.low
  sel_star : Disjoint S Z
  sel_high : ∀ j, Disjoint S (R j)
  star_high : ∀ j, Disjoint Z (R j)
  high_disjoint : Disjoint (R false) (R true)
  star : s.ReservoirCert Z
  high : ∀ j, s.ReservoirCert (R j)
  reserve : ∀ i j, (E i).card ≤ 10 * ((E i).filter fun e ↦ e.1 ∈ R j ∧ e.2 ∈ R j).card
  primary : ∀ i, 20 * ((E i).filter fun e ↦ e.1 ∈ S ∨ e.2 ∈ S).card ≤ (E i).card

/-- The good coloring yields the actual four disjoint nonlow classes. -/
theorem TriGood.sampledCores {I : Type*} {s : Setup G F r} {E : I → Finset (V × V)} {ω : V → TriCoin}
    (good : s.TriGood E ω) (hr : 8 ≤ r) :
    s.SampledCores E (colorHits s.eligible (coinSelect s.eligible) ω)
      (colorHits univ (triStar s.eligible s.low) ω) (fun j ↦ colorHits univ (triReserve s.low j) ω) := by
  let S := colorHits s.eligible (coinSelect s.eligible) ω
  let Z := colorHits univ (triStar s.eligible s.low) ω
  let R j := colorHits univ (triReserve s.low j) ω
  have ss (v : V) : v ∈ S ↔ coinSelect s.eligible v (ω v) := by simp [S, coinSelect]
  have hz (v : V) : v ∈ Z ↔ v ∉ s.low ∧ ¬(v ∈ s.eligible ∧ (ω v).val = 0) ∧ (ω v).val < 4096 := by
    simp [Z, triStar, coinSelect]
  have h0 (v : V) : v ∈ R false ↔ v ∉ s.low ∧ 4096 ≤ (ω v).val ∧ (ω v).val < 10240 := by simp [R, triReserve]
  have h1 (v : V) : v ∈ R true ↔ v ∉ s.low ∧ 10240 ≤ (ω v).val := by simp [R, triReserve]
  have hs (v : V) : v ∈ S ↔ v ∈ s.eligible ∧ (ω v).val = 0 := ss v
  refine ⟨fun _ hv ↦ (mem_colorHits.mp hv).1, good.1.selected_mass, ?_, ?_, ?_, ?_, ?_,
    good.2.toReservoirCert (by decide) hr (fun _ _ h ↦ h.1),
    fun j ↦ (good.1.nbrs j).toReservoirCert (by decide) (by omega) (fun _ _ h ↦ h.1), ?_, ?_⟩
  · change S ∪ Z ∪ R false ∪ R true = _
    ext v; simp only [mem_union, mem_sdiff, mem_univ, true_and, hs, hz, h0, h1]
    have hd : v ∈ s.eligible → v ∉ s.low := fun he ↦ disjoint_left.mp s.eligible_disjoint_low he
    grind only
  · exact disjoint_left.mpr fun v hS hZ ↦ (hz v |>.mp hZ).2.1 ((hs v).mp hS)
  · intro j; apply disjoint_left.mpr; intro v hS hR
    have := ((hs v).mp hS).2
    change v ∈ R j at hR
    cases j <;> simp only [h0, h1] at hR <;> omega
  · intro j; apply disjoint_left.mpr; intro v hZ hR
    have := ((hz v).mp hZ).2.2
    change v ∈ R j at hR
    cases j <;> simp only [h0, h1] at hR <;> omega
  · exact disjoint_left.mpr fun v hv hw ↦ (not_le.mpr ((h0 v).mp hv).2.2) ((h1 v).mp hw).2
  · intro i j
    have he : bothEdges (E i) (triReserve s.low j) ω = (E i).filter fun e ↦ e.1 ∈ R j ∧ e.2 ∈ R j := by
      ext e; simp [R]
    simpa only [he] using (good.1.pools i).reserve j
  · intro i
    have he : touchEdges (E i) (coinSelect s.eligible) ω = (E i).filter fun e ↦ e.1 ∈ S ∨ e.2 ∈ S := by
      ext e; simp only [mem_filter, mem_touchEdges, ss]
    simpa only [he] using (good.1.pools i).primary

/-- Construct coin-free sampled cores when the explicit error budget is below one. -/
theorem exists_sampledCores {I : Type*} [Fintype I] (s : Setup G F r) (E : I → Finset (V × V))
    {k : ℕ} (hr : 8 ≤ r) (hk : 0 < k) (hbal : ∀ i, StarBalanced (E i) k) (hsep : ∀ i, PoolApart (E i))
    (hend : ∀ i e, e ∈ E i → e.1 ∉ s.low ∧ e.2 ∉ s.low)
    (hbudget : 2 * samplingError (Fintype.card V) r s.eligible.card (Fintype.card I) 16384 k < 1) :
    ∃ S Z R, s.SampledCores E S Z R := by
  obtain ⟨ω,hω⟩ := exists_color_of_bad_prob_lt_one _ ((s.prob_not_triGood E hk hbal hsep hend).trans_lt hbudget)
  exact ⟨_, _, _, hω.sampledCores hr⟩

/-- One threshold before any choice of graph or pools: at scale `k = r^400`,
polynomially many oriented pools admit a single simultaneous tri-reservoir sample. -/
theorem eventually_exists_sampledCores (d : ℕ) : ∀ᶠ r : ℕ in Filter.atTop,
    ∀ {X I : Type*} [Fintype X] [DecidableEq X] [Fintype I] {G : SimpleGraph X} {F : Finset X}
      (s : Setup G F r) (E : I → Finset (X × X)), r^1000 ≤ Fintype.card X → Fintype.card X ≤ r^1001 →
      Fintype.card I ≤ r^d → (∀ i, StarBalanced (E i) (r^400)) → (∀ i, PoolApart (E i)) →
      (∀ i e, e ∈ E i → e.1 ∉ s.low ∧ e.2 ∉ s.low) → ∃ S Z R, s.SampledCores E S Z R := by
  filter_upwards [Filter.eventually_ge_atTop 8, eventually_samplingError_lt 16384 d (by decide)
    (by norm_num : 0 < (1/2:ℝ))] with r hr h
  intro X I _ _ _ G F s E hlo hhi hnum hb ha he
  have hlt := h _ _ _ _ hlo hhi s.eligible_card hnum (le_refl (r^400))
  exact s.exists_sampledCores E hr (pow_pos (by omega) _) hb ha he (by linarith only [hlt])

end Setup

end Erdos184.Core
