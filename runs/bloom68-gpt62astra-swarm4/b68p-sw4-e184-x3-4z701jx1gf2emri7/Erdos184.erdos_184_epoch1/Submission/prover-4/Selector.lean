import FormalConjecturesUtil

/-!
# Simultaneous selection by a finite coloring

We average uniformly over `s → Fin r`, extending these colorings by zero off `s`.
For a disjoint family, the joint success probabilities factor because the cardinality
of every subfamily's union is the sum of its members' cardinalities. Expanding the
probability generating function then gives a multiplicative lower-tail estimate.
-/

namespace E184

open scoped BigOperators

variable {α : Type*} [DecidableEq α] {r : ℕ} [NeZero r]

/-- Extend a coloring of the finite sample coordinates to the ambient type. -/
def selectorExtend (s : Finset α) (g : s → Fin r) (x : α) : Fin r :=
  if h : x ∈ s then g ⟨x, h⟩ else 0

/-- Number of members of `B` on which `f` is identically `c`. -/
def selectorHits (B : Finset (Finset α)) (c : Fin r) (f : α → Fin r) : ℕ :=
  (B.filter fun b => ∀ x ∈ b, f x = c).card

/-- Real indicator of the event that every member of `T` receives color `c`. -/
def selectorMono (T : Finset α) (c : Fin r) (f : α → Fin r) : ℝ :=
  if ∀ x ∈ T, f x = c then 1 else 0

private theorem expect_prod_coords {ι β : Type*} [Fintype ι] [DecidableEq ι] [Fintype β]
    (w : ι → β → ℝ) :
    (𝔼 g : ι → β, ∏ i, w i (g i)) = ∏ i, 𝔼 j : β, w i j := by
  simp only [Fintype.expect_eq_sum_div_card, Finset.prod_div_distrib, Fintype.card_fun,
    Finset.prod_const, Finset.card_univ, Nat.cast_pow, Fintype.prod_sum]

/-- Exact probability of a prescribed color on a set of coordinates. -/
theorem selector_mono_prob {s T : Finset α} (hTs : T ⊆ s) (c : Fin r) :
    (𝔼 g : s → Fin r, selectorMono T c (selectorExtend s g)) = ((r : ℝ)⁻¹) ^ T.card := by
  classical
  let w : s → Fin r → ℝ := fun i j => if (i.1 ∈ T → j = c) then 1 else 0
  have hw (i : s) : (𝔼 j, w i j) = if i.1 ∈ T then (r : ℝ)⁻¹ else 1 := by
    by_cases h : i.1 ∈ T <;> simp [w, h]
  calc
    _ = 𝔼 g : s → Fin r, ∏ i, w i (g i) := by
      apply Finset.expect_congr rfl
      intro g _
      have h : (∀ x ∈ T, selectorExtend s g x = c) ↔ ∀ i : s, i.1 ∈ T → g i = c := by
        constructor
        · intro h i hi
          simpa [selectorExtend, i.property] using h i hi
        · intro h x hx
          simpa [selectorExtend, hTs hx] using h ⟨x, hTs hx⟩ hx
      simp only [w, Fintype.prod_boole, selectorMono, h]
    _ = ∏ i : s, 𝔼 j, w i j := expect_prod_coords w
    _ = ∏ i : s, (if i.1 ∈ T then (r : ℝ)⁻¹ else 1) := Finset.prod_congr rfl fun i _ => hw i
    _ = ∏ x ∈ s, (if x ∈ T then (r : ℝ)⁻¹ else 1) :=
      Finset.prod_coe_sort s (fun x => if x ∈ T then (r : ℝ)⁻¹ else 1)
    _ = _ := by rw [Finset.prod_ite_mem, Finset.inter_eq_right.mpr hTs, Finset.prod_const]

omit [NeZero r] in
private theorem prod_selectorMono (A : Finset (Finset α)) (c : Fin r) (f : α → Fin r) :
    ∏ b ∈ A, selectorMono b c f = selectorMono (A.biUnion id) c f := by
  classical
  have h : (∀ b ∈ A, ∀ x ∈ b, f x = c) ↔ ∀ x ∈ A.biUnion id, f x = c := by
    constructor
    · intro h x hx
      obtain ⟨b, hb, hxb⟩ := Finset.mem_biUnion.mp hx
      exact h b hb x hxb
    · intro h b hb x hxb
      exact h x (Finset.mem_biUnion.mpr ⟨b, hb, hxb⟩)
  simp only [selectorMono, Finset.prod_boole, h]

omit [DecidableEq α] [NeZero r] in
private theorem pow_selectorHits (z : ℝ) (B : Finset (Finset α)) (c : Fin r) (f : α → Fin r) :
    z ^ selectorHits B c f = ∏ b ∈ B, (1 + (z - 1) * selectorMono b c f) := by
  classical
  rw [selectorHits, ← Finset.prod_const, Finset.prod_filter]
  apply Finset.prod_congr rfl
  intro b _
  by_cases h : ∀ x ∈ b, f x = c
  · simp only [selectorMono, if_pos h, mul_one]; ring
  · simp only [selectorMono, if_neg h, mul_zero, add_zero]

/-- Probability generating function for successes in a disjoint family; no size bound
on the members is needed for this identity. -/
theorem selector_moment {s : Finset α} {B : Finset (Finset α)} (c : Fin r) (z : ℝ)
    (hsub : ∀ b ∈ B, b ⊆ s) (hdis : (B : Set (Finset α)).PairwiseDisjoint id) :
    (𝔼 g : s → Fin r, z ^ selectorHits B c (selectorExtend s g)) =
      ∏ b ∈ B, (1 + (z - 1) * (r : ℝ)⁻¹ ^ b.card) := by
  classical
  simp_rw [pow_selectorHits, Finset.prod_one_add, Finset.prod_mul_distrib, Finset.prod_const]
  rw [Finset.expect_sum_comm]
  apply Finset.sum_congr rfl
  intro A hA
  have hAB := Finset.mem_powerset.mp hA
  have hAs : A.biUnion id ⊆ s := Finset.biUnion_subset.mpr fun b hb => hsub b (hAB hb)
  simp_rw [prod_selectorMono]
  rw [← Finset.mul_expect, selector_mono_prob hAs, Finset.card_biUnion (hdis.subset hAB),
    Finset.prod_pow_eq_pow_sum]
  rfl

private theorem bernoulli_exp_bound {a p : ℝ} (hap : a ≤ p) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ 1 + (Real.exp (-1) - 1) * p ∧
      1 + (Real.exp (-1) - 1) * p ≤ Real.exp (-(3 / 5) * a) := by
  have he : Real.exp (-1) ≤ 2 / 5 := by
    rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    linarith [Real.exp_one_gt_d9]
  constructor
  · nlinarith [mul_nonneg (Real.exp_nonneg (-1)) hp0]
  · calc
      _ ≤ 1 + (-(3 / 5)) * p := add_le_add_right (mul_le_mul_of_nonneg_right (by linarith) hp0) _
      _ ≤ (-(3 / 5)) * a + 1 := by linarith
      _ ≤ _ := Real.add_one_le_exp _

/-- Multiplicative Chernoff lower tail. The left side is the uniform probability that
fewer than `B.card / (2*r²)` members receive color `c` throughout. -/
theorem selector_lower_tail {s : Finset α} {B : Finset (Finset α)} (c : Fin r)
    (hsub : ∀ b ∈ B, b ⊆ s) (hsize : ∀ b ∈ B, b.card ≤ 2)
    (hdis : (B : Set (Finset α)).PairwiseDisjoint id) :
    (𝔼 g : s → Fin r, if 2 * r ^ 2 * selectorHits B c (selectorExtend s g) < B.card
      then (1 : ℝ) else 0) ≤ Real.exp (-(B.card : ℝ) / (10 * (r : ℝ) ^ 2)) := by
  classical
  let k (g : s → Fin r) := selectorHits B c (selectorExtend s g)
  let u : ℝ := (r : ℝ)⁻¹
  let t : ℝ := (B.card : ℝ) / (2 * (r : ℝ) ^ 2)
  have hr : 1 ≤ (r : ℝ) := by exact_mod_cast (NeZero.pos r)
  have hu0 : 0 ≤ u := by dsimp [u]; positivity
  have hu1 : u ≤ 1 := inv_le_one_of_one_le₀ hr
  have hm : (𝔼 g : s → Fin r, Real.exp (-1) ^ k g) ≤ Real.exp (-(3 / 5) * u ^ 2) ^ B.card := by
    dsimp only [k]
    rw [selector_moment c _ hsub hdis]
    have hf (b : Finset α) (hb : b ∈ B) := bernoulli_exp_bound
      (pow_le_pow_of_le_one hu0 hu1 (hsize b hb)) (pow_nonneg hu0 _) (pow_le_one₀ hu0 hu1)
    calc
      _ ≤ ∏ _b ∈ B, Real.exp (-(3 / 5) * u ^ 2) :=
        Finset.prod_le_prod (fun b hb => (hf b hb).1) (fun b hb => (hf b hb).2)
      _ = _ := Finset.prod_const _
  have hpoint (g : s → Fin r) : (if 2 * r ^ 2 * k g < B.card then (1 : ℝ) else 0) ≤
      Real.exp t * Real.exp (-1) ^ k g := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    split_ifs with hg
    · apply Real.one_le_exp
      have hg' : (k g : ℝ) * (2 * (r : ℝ) ^ 2) < (B.card : ℝ) := by
        rw [mul_comm]; exact_mod_cast hg
      have hd : 0 < 2 * (r : ℝ) ^ 2 := by positivity
      have hkt : (k g : ℝ) < t := (lt_div_iff₀ hd).mpr hg'
      linarith
    · exact Real.exp_nonneg _
  calc
    _ ≤ 𝔼 g : s → Fin r, Real.exp t * Real.exp (-1) ^ k g :=
      Finset.expect_le_expect fun g _ => hpoint g
    _ = Real.exp t * 𝔼 g : s → Fin r, Real.exp (-1) ^ k g := by rw [Finset.mul_expect]
    _ ≤ Real.exp t * Real.exp (-(3 / 5) * u ^ 2) ^ B.card :=
      mul_le_mul_of_nonneg_left hm (Real.exp_nonneg _)
    _ = _ := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      dsimp [t, u]
      field_simp
      ring

/-- One coloring simultaneously meets every demand and prevents every forbidden set
from being identically zero. No independence *between* different demands, or between
the forbidden events and the demands, is assumed. -/
theorem exists_selector_coloring (s : Finset α) (r : ℕ) [NeZero r]
    (demands : Finset (Finset (Finset α) × Fin r)) (F : Finset (Finset α))
    (hmem : ∀ q ∈ demands, ∀ b ∈ q.1, b ⊆ s ∧ b.card ≤ 2)
    (hdis : ∀ q ∈ demands, (q.1 : Set (Finset α)).PairwiseDisjoint id)
    (hF : ∀ T ∈ F, T ⊆ s)
    (hbudget : (∑ q ∈ demands, Real.exp (-(q.1.card : ℝ) / (10 * (r : ℝ) ^ 2))) +
      (∑ T ∈ F, (r : ℝ)⁻¹ ^ T.card) < 1) :
    ∃ f : α → Fin r,
      (∀ q ∈ demands, q.1.card ≤ 2 * r ^ 2 * (q.1.filter fun b => ∀ x ∈ b, f x = q.2).card) ∧
      ∀ T ∈ F, ∃ x ∈ T, f x ≠ 0 := by
  classical
  let bad (q : Finset (Finset α) × Fin r) (g : s → Fin r) : ℝ :=
    if 2 * r ^ 2 * selectorHits q.1 q.2 (selectorExtend s g) < q.1.card then 1 else 0
  let zeroOn (T : Finset α) (g : s → Fin r) := selectorMono T 0 (selectorExtend s g)
  have havg : (𝔼 g : s → Fin r, ((∑ q ∈ demands, bad q g) + ∑ T ∈ F, zeroOn T g)) < 1 := by
    simp only [Finset.expect_add_distrib, Finset.expect_sum_comm]
    refine lt_of_le_of_lt (add_le_add (Finset.sum_le_sum ?_) (Finset.sum_le_sum ?_)) hbudget
    · intro q hq
      exact selector_lower_tail q.2 (fun b hb => (hmem q hq b hb).1)
        (fun b hb => (hmem q hq b hb).2) (hdis q hq)
    · intro T hT
      exact (selector_mono_prob (hF T hT) (0 : Fin r)).le
  obtain ⟨g, _, hg⟩ := Finset.exists_lt_of_expect_lt Finset.univ_nonempty havg
  have hb0 (q) : 0 ≤ bad q g := by dsimp only [bad]; split <;> norm_num
  have hz0 (T) : 0 ≤ zeroOn T g := by dsimp only [zeroOn, selectorMono]; split <;> norm_num
  refine ⟨selectorExtend s g, ?_, ?_⟩
  · intro q hq
    apply le_of_not_gt
    intro h
    have hbad : bad q g = 1 := if_pos h
    have hsum := Finset.single_le_sum (fun i _ => hb0 i) hq
    rw [hbad] at hsum
    linarith [Finset.sum_nonneg (s := F) fun i _ => hz0 i]
  · intro T hT
    by_contra! h
    have hzero : zeroOn T g = 1 := if_pos h
    have hsum := Finset.single_le_sum (fun i _ => hz0 i) hT
    rw [hzero] at hsum
    linarith [Finset.sum_nonneg (s := demands) fun i _ => hb0 i]

end E184
