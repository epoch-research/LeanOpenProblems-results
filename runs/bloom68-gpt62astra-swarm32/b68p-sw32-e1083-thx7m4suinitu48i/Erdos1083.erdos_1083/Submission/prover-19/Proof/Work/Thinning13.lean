import FormalConjecturesUtil

/-! # Preserving hyperedge mass in a simultaneous bounded-occupancy sample

All distributions used below are just finite products of two scalar weights.
The estimates remain relative to edge weight, even when some selection
probabilities are arbitrarily small.
-/

namespace Erdos1083.Thinning
open Finset
variable {I : Type*} [Fintype I] [DecidableEq I]

private def cellWeight (u : ℝ) (b : Bool) : ℝ := if b then u else 1-u

/-- Independent selection with (possibly nonconstant) point weights. -/
noncomputable def mass (p : I → ℝ) (σ : I → Bool) := ∏ i, cellWeight (p i) (σ i)

def selected (σ : I → Bool) : Finset I := univ.filter fun i => σ i

omit [DecidableEq I] in
@[simp] theorem mem_selected {σ : I → Bool} {i : I} : i ∈ selected σ ↔ σ i = true := by
  simp [selected]

omit [DecidableEq I] in
theorem mass_nonneg {p : I → ℝ} (hp : ∀ i, p i ∈ Set.Icc (0:ℝ) 1) (σ : I → Bool) :
    0 ≤ mass p σ := by
  apply prod_nonneg
  intro i _
  simp only [cellWeight]; split
  · exact (hp i).1
  · exact sub_nonneg.mpr (hp i).2

theorem sum_mass (p : I → ℝ) : ∑ σ, mass p σ = 1 := by
  calc
    _ = ∏ i, ∑ b : Bool, cellWeight (p i) b := (Fintype.prod_sum _).symm
    _ = 1 := prod_eq_one fun i _ => by simp [cellWeight]

private def keep (a : Finset I) (i : I) (b : Bool) : ℝ :=
  if i ∈ a then if b then 1 else 0 else 1

private def bump (r : Finset I) (i : I) (b : Bool) : ℝ :=
  if i ∈ r ∧ b = true then 2 else 1

private theorem prod_keep {a : Finset I} (σ : I → Bool) :
    (∏ i, keep a i (σ i)) = if a ⊆ selected σ then 1 else 0 := by
  simp only [keep, prod_ite_mem, univ_inter, prod_boole]; congr 1
  simp [Finset.subset_iff]

private theorem prod_bump {r : Finset I} (σ : I → Bool) :
    (∏ i, bump r i (σ i)) = (2:ℝ) ^ (r ∩ selected σ).card := by
  have h : (∏ i, bump r i (σ i)) = ∏ i ∈ univ ∩ (r ∩ selected σ), (2:ℝ) := by
    rw [← prod_ite_mem]; simp only [bump, mem_inter, mem_selected]
  simp [h]

/-- Exact relative generating-function estimate resulting from selecting the entire
edge `a` and doubling the weight of each selected point of the tested range `r`. -/
theorem forced_moment {p : I → ℝ} (hp : ∀ i, p i ∈ Set.Icc (0:ℝ) 1) (a r : Finset I) :
    (∑ σ, mass p σ * (if a ⊆ selected σ then 1 else 0) *
      (2:ℝ)^(r ∩ selected σ).card) ≤
        (∏ i ∈ a, p i) * 2^a.card * Real.exp (∑ i ∈ r, p i) := by
  let g (i : I) (b : Bool) := cellWeight (p i) b * keep a i b * bump r i b
  have hs : (∑ σ, mass p σ * (if a ⊆ selected σ then 1 else 0) *
      (2:ℝ)^(r ∩ selected σ).card) = ∏ i, ∑ b, g i b := by
    rw [Fintype.prod_sum]; apply sum_congr rfl; intro σ _
    rw [← prod_keep, ← prod_bump]
    simp [g, mass, prod_mul_distrib]
  rw [hs]
  let b (i : I) := (if i ∈ a then p i else 1) * (if i ∈ a then 2 else 1) *
    (if i ∈ r then Real.exp (p i) else 1)
  have hstep (i : I) : (∑ bit, g i bit) ≤ b i := by
    rw [Fintype.sum_bool]
    rcases hp i with ⟨hi, hi'⟩
    have he := Real.add_one_le_exp (p i)
    by_cases ha : i ∈ a <;> by_cases hr : i ∈ r <;>
      simp [g, keep, bump, cellWeight, b, ha, hr] <;> nlinarith
  calc
    _ ≤ ∏ i, b i := prod_le_prod (fun i _ => ?_) (fun i _ => hstep i)
    _ = _ := by
      simp only [b, prod_mul_distrib, prod_ite_mem, univ_inter, prod_const, ← Real.exp_sum]
  apply sum_nonneg
  intro bit _
  rcases hp i with ⟨hi, hi'⟩
  simp only [g, keep, bump, cellWeight]; split_ifs <;> positivity

theorem forced_mass (p : I → ℝ) (a : Finset I) :
    (∑ σ, mass p σ * (if a ⊆ selected σ then 1 else 0)) = ∏ i ∈ a, p i := by
  let g (i : I) (b : Bool) := cellWeight (p i) b * keep a i b
  calc
    _ = ∏ i, ∑ b, g i b := by
      rw [Fintype.prod_sum]; apply sum_congr rfl; intro σ _
      rw [← prod_keep]; exact (prod_mul_distrib).symm
    _ = ∏ i, if i ∈ a then p i else 1 := prod_congr rfl fun i _ => by
      by_cases h : i ∈ a <;> simp [h, g, cellWeight, keep]
    _ = _ := by simp only [prod_ite_mem, univ_inter]

/-- Bad-sample mass, relative to the probability of any specified hyperedge.
The factor `2^a.card` is bounded independently of the number of tests. -/
theorem forced_bad_le {J : Type*} (tests : Finset J) (r : J → Finset I) (L : J → ℕ)
    {p : I → ℝ} (hp : ∀ i, p i ∈ Set.Icc (0:ℝ) 1) (a : Finset I) :
    (∑ σ, if (∀ j ∈ tests, (r j ∩ selected σ).card ≤ L j) then 0
          else mass p σ * (if a ⊆ selected σ then 1 else 0)) ≤
      (∏ i ∈ a, p i) * (2^a.card * ∑ j ∈ tests, Real.exp (∑ i ∈ r j, p i)/(2:ℝ)^L j) := by
  classical
  let q (σ : I → Bool) := mass p σ * (if a ⊆ selected σ then (1:ℝ) else 0)
  have hq (σ : I → Bool) : 0 ≤ q σ := mul_nonneg (mass_nonneg hp σ) (by split <;> norm_num)
  let cost (σ : I → Bool) (j : J) : ℝ := q σ * (2:ℝ)^(r j ∩ selected σ).card / 2^L j
  have hc (σ j) : 0 ≤ cost σ j := div_nonneg (mul_nonneg (hq σ) (by positivity)) (by positivity)
  have ht (σ) : (if (∀ j ∈ tests, (r j ∩ selected σ).card ≤ L j) then 0 else q σ) ≤
      ∑ j ∈ tests, cost σ j := by
    split
    · exact sum_nonneg fun j _ => hc σ j
    · rename_i h
      push Not at h
      obtain ⟨j,hj,hm⟩ := h
      apply le_trans _ (single_le_sum (fun z _ => hc σ z) hj)
      dsimp only [cost]
      rw [le_div_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hm.le) (hq _)
  calc
    _ ≤ ∑ σ, ∑ j ∈ tests, cost σ j := sum_le_sum fun σ _ => ht σ
    _ = ∑ j ∈ tests, ∑ σ, cost σ j := sum_comm
    _ ≤ ∑ j ∈ tests, ((∏ i ∈ a, p i) * 2^a.card * Real.exp (∑ i ∈ r j, p i) / (2:ℝ)^L j) := by
      apply sum_le_sum; intro j _
      dsimp only [cost,q]; rw [← sum_div]
      exact div_le_div_of_nonneg_right (forced_moment hp a (r j)) (by positivity)
    _ = _ := by simp only [mul_div_assoc, mul_sum, mul_assoc]

/-- Weights of selected instances of the hyperedge family `edges`. -/
noncomputable def score {E : Type*} (edges : Finset E) (pts : E → Finset I)
    (v : E → ℝ) (s : Finset I) : ℝ := ∑ e ∈ edges, v e * (if pts e ⊆ s then 1 else 0)

/-- The expected original hyperedge score under independent thinning. -/
noncomputable def expected {E : Type*} (edges : Finset E) (pts : E → Finset I)
    (v : E → ℝ) (p : I → ℝ) : ℝ := ∑ e ∈ edges, v e * ∏ i ∈ pts e, p i

/-- If all test-passing samples obey an upper bound, it bounds the appropriately
weighted original hyperedge count, with loss depending only on the tail budget.
No lower bound for individual sampling probabilities is necessary. -/
theorem score_transfer {J E : Type*} (tests : Finset J) (r : J → Finset I) (L : J → ℕ)
    (edges : Finset E) (pts : E → Finset I) (v : E → ℝ) (hv : ∀ e ∈ edges, 0 ≤ v e)
    {p : I → ℝ} (hp : ∀ i, p i ∈ Set.Icc (0:ℝ) 1) {k : ℕ}
    (hk : ∀ e ∈ edges, (pts e).card ≤ k) {δ U : ℝ} (hU : 0 ≤ U)
    (hδ : 2^k * (∑ j ∈ tests, Real.exp (∑ i ∈ r j, p i)/(2:ℝ)^L j) ≤ δ)
    (hgood : ∀ s : Finset I, (∀ j ∈ tests, (r j ∩ s).card ≤ L j) → score edges pts v s ≤ U) :
    (1-δ) * expected edges pts v p ≤ U := by
  classical
  let good (σ : I → Bool) : Prop := ∀ j ∈ tests, (r j ∩ selected σ).card ≤ L j
  let f (e : E) (σ : I → Bool) := mass p σ * (if pts e ⊆ selected σ then (1:ℝ) else 0)
  have hδ' (e) (he : e ∈ edges) :
      (∑ σ, if good σ then 0 else f e σ) ≤ (∏ i ∈ pts e, p i) * δ := by
    apply (forced_bad_le tests r L hp (pts e)).trans
    apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun i _ => (hp i).1)
    apply le_trans _ hδ
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (hk e he))
      (sum_nonneg fun j _ => by positivity)
  have hf (e) (he : e ∈ edges) : (1-δ) * (∏ i ∈ pts e, p i) ≤
      ∑ σ, if good σ then f e σ else 0 := by
    have hsum : (∑ σ, if good σ then f e σ else 0) + (∑ σ, if good σ then 0 else f e σ) =
        ∏ i ∈ pts e, p i := by
      rw [← sum_add_distrib, ← forced_mass p]
      apply sum_congr rfl; intro σ _; by_cases h : good σ <;> simp [h, f]
    nlinarith [hδ' e he]
  calc
    _ = ∑ e ∈ edges, v e * ((1 - δ) * ∏ i ∈ pts e, p i) := by
      simp only [expected, mul_sum]; apply sum_congr rfl; intro e _; ring
    _ ≤ ∑ e ∈ edges, ∑ σ, v e * (if good σ then f e σ else 0) := by
      apply sum_le_sum; intro e he
      rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (hf e he) (hv e he)
    _ = ∑ σ, ∑ e ∈ edges, v e * (if good σ then f e σ else 0) := sum_comm
    _ ≤ ∑ σ, mass p σ * U := by
      apply sum_le_sum; intro σ _
      by_cases h : good σ
      · simp only [h, if_true, f]
        have := mul_le_mul_of_nonneg_left (hgood _ h) (mass_nonneg hp σ)
        simpa only [score, mul_sum, mul_left_comm (mass p σ)] using this
      · simp only [h, if_false, mul_zero, sum_const_zero]
        exact mul_nonneg (mass_nonneg hp _) hU
    _ = U := by rw [← sum_mul, sum_mass, one_mul]

/-- A convenient integral threshold: twice the expected tested population, plus
the edge arity and the logarithm of the number of trace tests. -/
noncomputable def budget (p : I → ℝ) (r : Finset I) (k numberOfTests : ℕ) : ℕ :=
  ⌈2 * ∑ i ∈ r, p i⌉₊ + k + Nat.clog 2 (2 * numberOfTests)

omit [Fintype I] [DecidableEq I] in
private theorem tail_budget {J : Type*} (tests : Finset J) (r : J → Finset I)
    (p : I → ℝ) (k : ℕ) :
    2^k * (∑ j ∈ tests, Real.exp (∑ i ∈ r j, p i)/(2:ℝ)^budget p (r j) k tests.card) ≤ 1/2 := by
  let n := Nat.clog 2 (2 * tests.card)
  have hn' : (2:ℝ) * tests.card ≤ 2^n := by
    exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) (2 * tests.card)
  have h (j : J) : Real.exp (∑ i ∈ r j, p i) / (2:ℝ)^budget p (r j) k tests.card ≤
      1/(2^k * 2^n) := by
    let a := ⌈2 * ∑ i ∈ r j, p i⌉₊
    have ha : 2 * ∑ i ∈ r j, p i ≤ a := Nat.le_ceil _
    have hlog : (1:ℝ)/2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hexp : Real.exp (∑ i ∈ r j, p i) ≤ (2:ℝ)^a := by
      rw [← Real.exp_log (x := 2^a) (by positivity), Real.exp_le_exp, Real.log_pow]
      nlinarith [mul_le_mul_of_nonneg_left hlog (show (0:ℝ) ≤ a by positivity)]
    change _ / (2:ℝ)^(a+k+n) ≤ _
    rw [pow_add, pow_add, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    nlinarith only [mul_le_mul_of_nonneg_right hexp (show 0 ≤ (2:ℝ)^k * 2^n by positivity)]
  calc
    _ ≤ 2^k * ∑ _j ∈ tests, (1/(2^k * 2^n) : ℝ) :=
      mul_le_mul_of_nonneg_left (sum_le_sum (fun j _ => h j)) (by positivity)
    _ = (tests.card : ℝ) / 2^n := by simp only [sum_const, nsmul_eq_mul]; field_simp
    _ ≤ _ := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith

/-- **Weighted simultaneous thinning.** For arbitrary finite trace tests and any
nonnegatively weighted family of hyperedges of arity at most `k`, there is a sample
obeying all population bounds and retaining at least half the product-weight score.
For two-color graphs use the disjoint union of the vertex types and `k = 2`. -/
theorem exists_sample {J E : Type*} (tests : Finset J) (r : J → Finset I)
    (edges : Finset E) (pts : E → Finset I) (v : E → ℝ) (hv : ∀ e ∈ edges, 0 ≤ v e)
    (p : I → ℝ) (hp : ∀ i, p i ∈ Set.Icc (0:ℝ) 1) (k : ℕ) (hk : ∀ e ∈ edges, (pts e).card ≤ k) :
    ∃ s : Finset I, (∀ j ∈ tests, (r j ∩ s).card ≤ budget p (r j) k tests.card) ∧
      expected edges pts v p / 2 ≤ score edges pts v s := by
  classical
  let good := (univ : Finset (Finset I)).filter fun s =>
    ∀ j ∈ tests, (r j ∩ s).card ≤ budget p (r j) k tests.card
  have hgood : good.Nonempty := ⟨∅, by simp [good]⟩
  obtain ⟨s, hsg, hmax⟩ := exists_max_image good (score edges pts v) hgood
  refine ⟨s, (mem_filter.mp hsg).2, ?_⟩
  have hsn : 0 ≤ score edges pts v s := by
    apply sum_nonneg; intro e he
    exact mul_nonneg (hv e he) (by split <;> norm_num)
  have h := score_transfer tests r (fun j => budget p (r j) k tests.card)
    edges pts v hv hp hk hsn (tail_budget tests r p k)
    (fun s' h => hmax s' (mem_filter.mpr ⟨mem_univ _, h⟩))
  linarith

omit [Fintype I] [DecidableEq I] in
/-- Bipartite specialization with literal edge counts; the two sampled clouds are the
left and right components of `s`. -/
theorem exists_bipartite_sample {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (ranges : Finset (Finset (X ⊕ Y))) (E : Finset (X × Y)) (p : X → ℝ) (q : Y → ℝ)
    (hp : ∀ i, p i ∈ Set.Icc (0:ℝ) 1) (hq : ∀ i, q i ∈ Set.Icc (0:ℝ) 1) :
    ∃ s : Finset (X ⊕ Y), (∀ r ∈ ranges, (r∩s).card ≤ budget (Sum.elim p q) r 2 ranges.card) ∧
      (∑ e ∈ E, p e.1 * q e.2) / 2 ≤ ↑(E.filter (fun e => Sum.inl e.1 ∈ s ∧ Sum.inr e.2 ∈ s)).card := by
  classical
  let pts (e : X × Y) : Finset (X ⊕ Y) := {Sum.inl e.1, Sum.inr e.2}
  obtain ⟨s,hc,h⟩ := exists_sample ranges id E pts (fun _ => 1) (by simp)
    (Sum.elim p q) (fun i => by cases i <;> first | apply hp | apply hq) 2 (by simp [pts])
  refine ⟨s,hc,?_⟩
  simpa [expected,score,pts,Finset.insert_subset_iff] using h

end Erdos1083.Thinning
