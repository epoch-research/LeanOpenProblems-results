import Submission.Basic
import Submission.CutDense

/-!
# Elementary Finite Product-Space Probability, Concentration, Cut-Density Inheritance, and `gnqlem`

Provides completely elementary finite-sum probabilistic tools over finite product spaces `ι → α`:
- `ProdProb`, `ProdProbPair`, `bernProb`, `unifFinProb`, expectations, event probabilities,
  union bounds, Markov's inequality, and MGF Chernoff bounds
- Hoeffding's lemma and inequality (`ProdProb.hoeffding_upper`, `hoeffding_lower`,
  `hoeffding_two_sided`)
- Multiplicative Chernoff bounds for independent `[0, 1]`-valued variables
  (`ProdProb.chernoff_lower`, `chernoff_upper`, `chernoff_upper_large`)
- McDiarmid's bounded-differences inequality (`ProdProb.mcdiarmid_upper`, `mcdiarmid_lower`,
  `mcdiarmid_two_sided`)
- Cut-Density Inheritance Theorem (`prob_cut_density_inheritance`) via Frieze-Kannan greedy
  decomposition, zonotope support functions on a finite grid net, convex projection, and
  randomized rounding
- Sparse random subgraph lemma `gnqlem` (`IsEpsGammaSparse`, `edgeSampleGraph`, `prob_gnq_sparse`)
-/

open SimpleGraph Finset

namespace Erdos184

section ProdProb

/-- A product probability distribution on `ι → α` given per-coordinate distributions
`pmf i : α → ℝ`. -/
structure ProdProb (ι α : Type*) [Fintype ι] [Fintype α] where
  pmf : ι → α → ℝ
  nonneg : ∀ i a, 0 ≤ pmf i a
  sum_one : ∀ i, ∑ a : α, pmf i a = 1

/-- Probability weight of a sample point `ω : ι → α`. -/
def ProdProb.weight {ι α : Type*} [Fintype ι] [Fintype α]
    (P : ProdProb ι α) (ω : ι → α) : ℝ :=
  ∏ i : ι, P.pmf i (ω i)

open Classical in
/-- Expectation of a real-valued random variable `X : (ι → α) → ℝ`. -/
noncomputable def ProdProb.expect {ι α : Type*} [Fintype ι] [Fintype α]
    (P : ProdProb ι α) (X : (ι → α) → ℝ) : ℝ :=
  ∑ ω : ι → α, P.weight ω * X ω

open Classical in
/-- Probability of an event `E : (ι → α) → Prop`. -/
noncomputable def ProdProb.prob {ι α : Type*} [Fintype ι] [Fintype α]
    (P : ProdProb ι α) (E : (ι → α) → Prop) : ℝ :=
  ∑ ω ∈ Finset.univ.filter E, P.weight ω

/-- Independent Bernoulli product distribution on `ι → Bool` with `P(ω i = true) = q i`. -/
def bernProb (ι : Type*) [Fintype ι] (q : ι → ℝ)
    (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∀ i, q i ≤ 1) : ProdProb ι Bool where
  pmf i b := if b then q i else 1 - q i
  nonneg i b := by
    cases b with
    | false => dsimp; linarith [hq1 i]
    | true => exact hq0 i
  sum_one i := by simp

/-- Independent uniform distribution on `ι → Fin k` for `0 < k`. -/
noncomputable def unifFinProb (ι : Type*) [Fintype ι] (k : ℕ) (hk : 0 < k) :
    ProdProb ι (Fin k) where
  pmf _ _ := 1 / (k : ℝ)
  nonneg _ _ := by positivity
  sum_one _ := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hk)
    field_simp

/-- Disjoint-index sum of two `ProdProb` distributions with the same codomain `α`. -/
def ProdProb.sum {ι₁ ι₂ α : Type*} [Fintype ι₁] [Fintype ι₂] [Fintype α]
    (P₁ : ProdProb ι₁ α) (P₂ : ProdProb ι₂ α) : ProdProb (ι₁ ⊕ ι₂) α where
  pmf s a := Sum.elim P₁.pmf P₂.pmf s a
  nonneg s a := by cases s with
    | inl i => exact P₁.nonneg i a
    | inr j => exact P₂.nonneg j a
  sum_one s := by cases s with
    | inl i => exact P₁.sum_one i
    | inr j => exact P₂.sum_one j

lemma ProdProb.weight_nonneg {ι α : Type*} [Fintype ι] [Fintype α]
    (P : ProdProb ι α) (ω : ι → α) : 0 ≤ P.weight ω :=
  Finset.prod_nonneg fun i _ => P.nonneg i (ω i)

lemma ProdProb.expect_prod {ι α : Type*} [Fintype ι] [Fintype α]
    (P : ProdProb ι α) (f : ι → α → ℝ) :
    P.expect (fun ω => ∏ i : ι, f i (ω i)) = ∏ i : ι, ∑ a : α, P.pmf i a * f i a := by
  classical
  unfold ProdProb.expect ProdProb.weight
  have h1 : ∀ ω : ι → α, (∏ i : ι, P.pmf i (ω i)) * (∏ i : ι, f i (ω i)) =
      ∏ i : ι, (P.pmf i (ω i) * f i (ω i)) := fun ω => (Finset.prod_mul_distrib).symm
  simp_rw [h1]
  exact (Fintype.prod_sum (fun i a => P.pmf i a * f i a)).symm

lemma ProdProb.sum_weight_eq_one {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    (P : ProdProb ι α) : ∑ ω : ι → α, P.weight ω = 1 := by
  have h := P.expect_prod (fun _ _ => (1 : ℝ))
  simp only [ProdProb.expect, Finset.prod_const_one, mul_one, P.sum_one] at h
  convert h

lemma ProdProb.expect_const {ι α : Type*} [Fintype ι] [Fintype α]
    (P : ProdProb ι α) (c : ℝ) : P.expect (fun _ => c) = c := by
  classical
  unfold ProdProb.expect
  rw [← Finset.sum_mul, P.sum_weight_eq_one, one_mul]

lemma ProdProb.expect_add {ι α : Type*} [Fintype ι] [Fintype α]
    (P : ProdProb ι α) (X Y : (ι → α) → ℝ) :
    P.expect (fun ω => X ω + Y ω) = P.expect X + P.expect Y := by
  unfold ProdProb.expect
  simp_rw [mul_add, Finset.sum_add_distrib]

lemma ProdProb.expect_sub {ι α : Type*} [Fintype ι] [Fintype α]
    (P : ProdProb ι α) (X Y : (ι → α) → ℝ) :
    P.expect (fun ω => X ω - Y ω) = P.expect X - P.expect Y := by
  unfold ProdProb.expect
  simp_rw [mul_sub, Finset.sum_sub_distrib]

lemma ProdProb.expect_neg {ι α : Type*} [Fintype ι] [Fintype α]
    (P : ProdProb ι α) (X : (ι → α) → ℝ) :
    P.expect (fun ω => -X ω) = -P.expect X := by
  unfold ProdProb.expect
  simp_rw [mul_neg, Finset.sum_neg_distrib]

lemma ProdProb.expect_mul_const {ι α : Type*} [Fintype ι] [Fintype α]
    (P : ProdProb ι α) (X : (ι → α) → ℝ) (c : ℝ) :
    P.expect (fun ω => X ω * c) = P.expect X * c := by
  unfold ProdProb.expect
  simp_rw [← mul_assoc, ← Finset.sum_mul]

lemma ProdProb.expect_const_mul {ι α : Type*} [Fintype ι] [Fintype α]
    (P : ProdProb ι α) (c : ℝ) (X : (ι → α) → ℝ) :
    P.expect (fun ω => c * X ω) = c * P.expect X := by
  unfold ProdProb.expect
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ω _ => by ring

lemma ProdProb.expect_sum {ι α β : Type*} [Fintype ι] [Fintype α]
    (P : ProdProb ι α) (s : Finset β) (X : β → (ι → α) → ℝ) :
    P.expect (fun ω => ∑ b ∈ s, X b ω) = ∑ b ∈ s, P.expect (X b) := by
  unfold ProdProb.expect
  simp_rw [Finset.mul_sum]
  exact Finset.sum_comm

lemma ProdProb.expect_mono {ι α : Type*} [Fintype ι] [Fintype α]
    (P : ProdProb ι α) {X Y : (ι → α) → ℝ} (h : ∀ ω, X ω ≤ Y ω) :
    P.expect X ≤ P.expect Y := by
  unfold ProdProb.expect
  exact Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (h ω) (P.weight_nonneg ω)

lemma ProdProb.expect_nonneg {ι α : Type*} [Fintype ι] [Fintype α]
    (P : ProdProb ι α) {X : (ι → α) → ℝ} (h : ∀ ω, 0 ≤ X ω) :
    0 ≤ P.expect X := by
  calc (0 : ℝ) = P.expect (fun _ => 0) := (P.expect_const 0).symm
    _ ≤ P.expect X := P.expect_mono h

lemma ProdProb.abs_expect_le {ι α : Type*} [Fintype ι] [Fintype α]
    (P : ProdProb ι α) (X : (ι → α) → ℝ) :
    |P.expect X| ≤ P.expect (fun ω => |X ω|) := by
  classical
  unfold ProdProb.expect
  calc |∑ ω : ι → α, P.weight ω * X ω|
      ≤ ∑ ω : ι → α, |P.weight ω * X ω| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ ω : ι → α, P.weight ω * |X ω| := by
        refine Finset.sum_congr rfl fun ω _ => ?_
        rw [abs_mul, abs_of_nonneg (P.weight_nonneg ω)]

lemma ProdProb.expect_coord {ι α : Type*} [Fintype ι] [Fintype α]
    (P : ProdProb ι α) (i : ι) (f : α → ℝ) :
    P.expect (fun ω => f (ω i)) = ∑ a : α, P.pmf i a * f a := by
  classical
  have h := P.expect_prod (fun j a => if j = i then f a else 1)
  have hlhs : (fun ω : ι → α => ∏ j : ι, (if j = i then f (ω j) else 1)) =
      (fun ω => f (ω i)) := by
    ext ω
    rw [Finset.prod_ite_eq']
    simp
  rw [hlhs] at h
  rw [h]
  have hrhs : (∏ j : ι, ∑ a : α, P.pmf j a * (if j = i then f a else 1)) =
      ∏ j : ι, if j = i then (∑ a : α, P.pmf i a * f a) else 1 := by
    refine Finset.prod_congr rfl fun j _ => ?_
    split_ifs with hji
    · subst hji; rfl
    · simp [P.sum_one j]
  rw [hrhs, Finset.prod_ite_eq']
  simp

lemma ProdProb.expect_coord_pair {ι α : Type*} [Fintype ι] [Fintype α]
    (P : ProdProb ι α) {i j : ι} (hij : i ≠ j) (f g : α → ℝ) :
    P.expect (fun ω => f (ω i) * g (ω j)) =
      (∑ a : α, P.pmf i a * f a) * (∑ b : α, P.pmf j b * g b) := by
  classical
  let hfun : ι → α → ℝ := fun k a => if k = i then f a else if k = j then g a else 1
  have h := P.expect_prod hfun
  have hlhs : (fun ω : ι → α => ∏ k : ι, hfun k (ω k)) =
      (fun ω => f (ω i) * g (ω j)) := by
    ext ω
    have hprod : ∏ k : ι, hfun k (ω k) =
        ∏ k ∈ ({i, j} : Finset ι), hfun k (ω k) := by
      symm
      refine Finset.prod_subset (Finset.subset_univ _) fun k _ hk => ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      simp [hfun, hk.1, hk.2]
    rw [hprod, Finset.prod_pair hij]
    simp [hfun, hij.symm]
  rw [hlhs] at h
  rw [h]
  have hrhs : (∏ k : ι, ∑ a : α, P.pmf k a * hfun k a) =
      ∏ k ∈ ({i, j} : Finset ι), ∑ a : α, P.pmf k a * hfun k a := by
    symm
    refine Finset.prod_subset (Finset.subset_univ _) fun k _ hk => ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    simp [hfun, hk.1, hk.2, P.sum_one k]
  rw [hrhs, Finset.prod_pair hij]
  simp [hfun, hij.symm]

lemma ProdProb.prob_eq_expect_indicator {ι α : Type*} [Fintype ι] [Fintype α]
    (P : ProdProb ι α) (E : (ι → α) → Prop) :
    open Classical in
    P.prob E = P.expect (fun ω => if E ω then (1 : ℝ) else 0) := by
  classical
  unfold ProdProb.prob ProdProb.expect
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases h : E ω <;> simp [h]

lemma ProdProb.prob_nonneg {ι α : Type*} [Fintype ι] [Fintype α]
    (P : ProdProb ι α) (E : (ι → α) → Prop) : 0 ≤ P.prob E := by
  classical
  unfold ProdProb.prob
  exact Finset.sum_nonneg fun ω _ => P.weight_nonneg ω

lemma ProdProb.prob_le_one {ι α : Type*} [Fintype ι] [Fintype α]
    (P : ProdProb ι α) (E : (ι → α) → Prop) : P.prob E ≤ 1 := by
  classical
  unfold ProdProb.prob
  calc ∑ ω ∈ Finset.univ.filter E, P.weight ω
      ≤ ∑ ω : ι → α, P.weight ω :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun ω _ _ =>
          P.weight_nonneg ω
    _ = 1 := P.sum_weight_eq_one

lemma ProdProb.prob_mono {ι α : Type*} [Fintype ι] [Fintype α]
    (P : ProdProb ι α) {E₁ E₂ : (ι → α) → Prop} (h : ∀ ω, E₁ ω → E₂ ω) :
    P.prob E₁ ≤ P.prob E₂ := by
  classical
  unfold ProdProb.prob
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun ω _ _ => P.weight_nonneg ω
  intro ω hω
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
  exact h ω hω

lemma ProdProb.prob_false {ι α : Type*} [Fintype ι] [Fintype α]
    (P : ProdProb ι α) : P.prob (fun _ => False) = 0 := by
  classical
  unfold ProdProb.prob
  simp

lemma ProdProb.prob_true {ι α : Type*} [Fintype ι] [Fintype α]
    (P : ProdProb ι α) : P.prob (fun _ => True) = 1 := by
  classical
  unfold ProdProb.prob
  simpa using P.sum_weight_eq_one

lemma ProdProb.prob_compl {ι α : Type*} [Fintype ι] [Fintype α]
    (P : ProdProb ι α) (E : (ι → α) → Prop) :
    P.prob (fun ω => ¬ E ω) = 1 - P.prob E := by
  classical
  have h1 : P.prob E + P.prob (fun ω => ¬ E ω) = 1 := by
    unfold ProdProb.prob
    rw [Finset.sum_filter_add_sum_filter_not]
    exact P.sum_weight_eq_one
  linarith

lemma ProdProb.prob_or_le {ι α : Type*} [Fintype ι] [Fintype α]
    (P : ProdProb ι α) (E₁ E₂ : (ι → α) → Prop) :
    P.prob (fun ω => E₁ ω ∨ E₂ ω) ≤ P.prob E₁ + P.prob E₂ := by
  classical
  rw [P.prob_eq_expect_indicator, P.prob_eq_expect_indicator, P.prob_eq_expect_indicator,
    ← P.expect_add]
  refine P.expect_mono fun ω => ?_
  by_cases h1 : E₁ ω <;> by_cases h2 : E₂ ω <;> simp [h1, h2]

lemma ProdProb.prob_exists_finset_le {ι α β : Type*} [Fintype ι] [Fintype α]
    (P : ProdProb ι α) (s : Finset β) (E : β → (ι → α) → Prop) :
    P.prob (fun ω => ∃ b ∈ s, E b ω) ≤ ∑ b ∈ s, P.prob (E b) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [P.prob_false]
  | @insert a t hat ih =>
    have hsplit : P.prob (fun ω => ∃ b ∈ insert a t, E b ω) ≤
        P.prob (E a) + P.prob (fun ω => ∃ b ∈ t, E b ω) := by
      calc P.prob (fun ω => ∃ b ∈ insert a t, E b ω)
          ≤ P.prob (fun ω => E a ω ∨ ∃ b ∈ t, E b ω) := by
            refine P.prob_mono fun ω hω => ?_
            rcases hω with ⟨b, hb, hEb⟩
            rcases Finset.mem_insert.mp hb with rfl | hbt
            · exact Or.inl hEb
            · exact Or.inr ⟨b, hbt, hEb⟩
        _ ≤ P.prob (E a) + P.prob (fun ω => ∃ b ∈ t, E b ω) := P.prob_or_le _ _
    rw [Finset.sum_insert hat]
    linarith

lemma ProdProb.exists_not_of_prob_lt_one {ι α : Type*} [Fintype ι] [Fintype α]
    (P : ProdProb ι α) {E : (ι → α) → Prop} (h : P.prob E < 1) :
    ∃ ω, ¬ E ω := by
  by_contra hall
  push Not at hall
  have h1 : P.prob E = 1 := by
    have hle : P.prob (fun _ => True) ≤ P.prob E := P.prob_mono fun ω _ => hall ω
    rw [P.prob_true] at hle
    exact le_antisymm (P.prob_le_one E) hle
  linarith

lemma ProdProb.exists_of_prob_pos {ι α : Type*} [Fintype ι] [Fintype α]
    (P : ProdProb ι α) {E : (ι → α) → Prop} (h : 0 < P.prob E) :
    ∃ ω, E ω := by
  have hlt : P.prob (fun ω => ¬ E ω) < 1 := by
    rw [P.prob_compl]
    linarith
  obtain ⟨ω, hω⟩ := P.exists_not_of_prob_lt_one hlt
  exact ⟨ω, not_not.mp hω⟩

lemma ProdProb.markov {ι α : Type*} [Fintype ι] [Fintype α]
    (P : ProdProb ι α) {X : (ι → α) → ℝ} (hX : ∀ ω, 0 ≤ X ω)
    {t : ℝ} (ht : 0 < t) :
    P.prob (fun ω => t ≤ X ω) ≤ P.expect X / t := by
  classical
  rw [le_div_iff₀ ht, P.prob_eq_expect_indicator, ← P.expect_mul_const]
  refine P.expect_mono fun ω => ?_
  split_ifs with h
  · simpa using h
  · simpa using hX ω

lemma ProdProb.chernoff_mgf_upper {ι α : Type*} [Fintype ι] [Fintype α]
    (P : ProdProb ι α) (X : (ι → α) → ℝ) (t : ℝ) {lam : ℝ} (hlam : 0 ≤ lam) :
    P.prob (fun ω => t ≤ X ω) ≤
      Real.exp (-lam * t) * P.expect (fun ω => Real.exp (lam * X ω)) := by
  have h1 : P.prob (fun ω => t ≤ X ω) ≤
      P.prob (fun ω => Real.exp (lam * t) ≤ Real.exp (lam * X ω)) :=
    P.prob_mono fun ω hω => Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hω hlam)
  have h2 := P.markov (X := fun ω => Real.exp (lam * X ω))
    (fun ω => le_of_lt (Real.exp_pos _)) (Real.exp_pos (lam * t))
  calc P.prob (fun ω => t ≤ X ω)
      ≤ P.expect (fun ω => Real.exp (lam * X ω)) / Real.exp (lam * t) := le_trans h1 h2
    _ = Real.exp (-lam * t) * P.expect (fun ω => Real.exp (lam * X ω)) := by
        rw [div_eq_mul_inv, ← Real.exp_neg, neg_mul, mul_comm]

lemma ProdProb.chernoff_mgf_lower {ι α : Type*} [Fintype ι] [Fintype α]
    (P : ProdProb ι α) (X : (ι → α) → ℝ) (t : ℝ) {lam : ℝ} (hlam : 0 ≤ lam) :
    P.prob (fun ω => X ω ≤ t) ≤
      Real.exp (lam * t) * P.expect (fun ω => Real.exp (-lam * X ω)) := by
  have h := P.chernoff_mgf_upper (fun ω => -X ω) (-t) hlam
  have heq : P.prob (fun ω => X ω ≤ t) = P.prob (fun ω => -t ≤ -X ω) := by
    refine le_antisymm (P.prob_mono fun _ h => neg_le_neg h)
      (P.prob_mono fun _ h => le_of_neg_le_neg h)
  rw [heq]
  convert h using 2
  · ring_nf
  · refine Finset.sum_congr rfl fun ω _ => ?_
    congr 1
    ring_nf

lemma bernProb_expect_bool {ι : Type*} [Fintype ι] (q : ι → ℝ)
    (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∀ i, q i ≤ 1) (i : ι) :
    (bernProb ι q hq0 hq1).expect (fun ω => if ω i = true then (1 : ℝ) else 0) = q i := by
  rw [(bernProb ι q hq0 hq1).expect_coord i (fun b => if b = true then (1 : ℝ) else 0)]
  simp [bernProb]

lemma bernProb_expect_false {ι : Type*} [Fintype ι] (q : ι → ℝ)
    (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∀ i, q i ≤ 1) (i : ι) :
    (bernProb ι q hq0 hq1).expect (fun ω => if ω i = false then (1 : ℝ) else 0) = 1 - q i := by
  rw [(bernProb ι q hq0 hq1).expect_coord i (fun b => if b = false then (1 : ℝ) else 0)]
  simp [bernProb]

/-- Product of two independent `ProdProb` spaces on `(ι₁ → α₁) × (ι₂ → α₂)`. -/
structure ProdProbPair (ι₁ α₁ ι₂ α₂ : Type*)
    [Fintype ι₁] [Fintype α₁] [Fintype ι₂] [Fintype α₂] where
  fst : ProdProb ι₁ α₁
  snd : ProdProb ι₂ α₂

/-- Independent product of two `ProdProb` distributions. -/
def ProdProb.prod {ι₁ α₁ ι₂ α₂ : Type*}
    [Fintype ι₁] [Fintype α₁] [Fintype ι₂] [Fintype α₂]
    (P₁ : ProdProb ι₁ α₁) (P₂ : ProdProb ι₂ α₂) : ProdProbPair ι₁ α₁ ι₂ α₂ :=
  ⟨P₁, P₂⟩

/-- Weight on the product space `(ι₁ → α₁) × (ι₂ → α₂)`. -/
def ProdProbPair.weight {ι₁ α₁ ι₂ α₂ : Type*}
    [Fintype ι₁] [Fintype α₁] [Fintype ι₂] [Fintype α₂]
    (P : ProdProbPair ι₁ α₁ ι₂ α₂) (ω : (ι₁ → α₁) × (ι₂ → α₂)) : ℝ :=
  P.fst.weight ω.1 * P.snd.weight ω.2

open Classical in
/-- Expectation on the product space `(ι₁ → α₁) × (ι₂ → α₂)`. -/
noncomputable def ProdProbPair.expect {ι₁ α₁ ι₂ α₂ : Type*}
    [Fintype ι₁] [Fintype α₁] [Fintype ι₂] [Fintype α₂]
    (P : ProdProbPair ι₁ α₁ ι₂ α₂) (X : (ι₁ → α₁) × (ι₂ → α₂) → ℝ) : ℝ :=
  ∑ ω : (ι₁ → α₁) × (ι₂ → α₂), P.weight ω * X ω

open Classical in
/-- Probability of an event on the product space `(ι₁ → α₁) × (ι₂ → α₂)`. -/
noncomputable def ProdProbPair.prob {ι₁ α₁ ι₂ α₂ : Type*}
    [Fintype ι₁] [Fintype α₁] [Fintype ι₂] [Fintype α₂]
    (P : ProdProbPair ι₁ α₁ ι₂ α₂) (E : (ι₁ → α₁) × (ι₂ → α₂) → Prop) : ℝ :=
  ∑ ω ∈ Finset.univ.filter E, P.weight ω

lemma ProdProbPair.weight_nonneg {ι₁ α₁ ι₂ α₂ : Type*}
    [Fintype ι₁] [Fintype α₁] [Fintype ι₂] [Fintype α₂]
    (P : ProdProbPair ι₁ α₁ ι₂ α₂) (ω : (ι₁ → α₁) × (ι₂ → α₂)) :
    0 ≤ P.weight ω :=
  mul_nonneg (P.fst.weight_nonneg ω.1) (P.snd.weight_nonneg ω.2)

lemma ProdProbPair.sum_weight_eq_one {ι₁ α₁ ι₂ α₂ : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype α₁] [Fintype ι₂] [DecidableEq ι₂] [Fintype α₂]
    (P : ProdProbPair ι₁ α₁ ι₂ α₂) :
    ∑ ω : (ι₁ → α₁) × (ι₂ → α₂), P.weight ω = 1 := by
  unfold ProdProbPair.weight
  rw [Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum, P.snd.sum_weight_eq_one, mul_one, P.fst.sum_weight_eq_one]

lemma ProdProbPair.expect_mul {ι₁ α₁ ι₂ α₂ : Type*}
    [Fintype ι₁] [Fintype α₁] [Fintype ι₂] [Fintype α₂]
    (P : ProdProbPair ι₁ α₁ ι₂ α₂) (X : (ι₁ → α₁) → ℝ) (Y : (ι₂ → α₂) → ℝ) :
    P.expect (fun ω => X ω.1 * Y ω.2) = P.fst.expect X * P.snd.expect Y := by
  classical
  unfold ProdProbPair.expect ProdProbPair.weight ProdProb.expect
  rw [Fintype.sum_prod_type]
  calc ∑ ω₁ : ι₁ → α₁, ∑ ω₂ : ι₂ → α₂, P.fst.weight ω₁ * P.snd.weight ω₂ * (X ω₁ * Y ω₂)
      = ∑ ω₁ : ι₁ → α₁, (P.fst.weight ω₁ * X ω₁) * ∑ ω₂ : ι₂ → α₂, P.snd.weight ω₂ * Y ω₂ := by
        refine Finset.sum_congr rfl fun ω₁ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ω₂ _ => by ring
    _ = (∑ ω₁ : ι₁ → α₁, P.fst.weight ω₁ * X ω₁) * (∑ ω₂ : ι₂ → α₂, P.snd.weight ω₂ * Y ω₂) :=
        (Finset.sum_mul _ _ _).symm

lemma ProdProbPair.expect_sum {ι₁ α₁ ι₂ α₂ β : Type*}
    [Fintype ι₁] [Fintype α₁] [Fintype ι₂] [Fintype α₂]
    (P : ProdProbPair ι₁ α₁ ι₂ α₂) (s : Finset β) (X : β → (ι₁ → α₁) × (ι₂ → α₂) → ℝ) :
    P.expect (fun ω => ∑ b ∈ s, X b ω) = ∑ b ∈ s, P.expect (X b) := by
  unfold ProdProbPair.expect
  simp_rw [Finset.mul_sum]
  exact Finset.sum_comm

lemma ProdProbPair.expect_const_mul {ι₁ α₁ ι₂ α₂ : Type*}
    [Fintype ι₁] [Fintype α₁] [Fintype ι₂] [Fintype α₂]
    (P : ProdProbPair ι₁ α₁ ι₂ α₂) (c : ℝ) (X : (ι₁ → α₁) × (ι₂ → α₂) → ℝ) :
    P.expect (fun ω => c * X ω) = c * P.expect X := by
  unfold ProdProbPair.expect
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ω _ => by ring

lemma ProdProbPair.expect_const {ι₁ α₁ ι₂ α₂ : Type*}
    [Fintype ι₁] [Fintype α₁] [Fintype ι₂] [Fintype α₂]
    (P : ProdProbPair ι₁ α₁ ι₂ α₂) (c : ℝ) :
    P.expect (fun _ => c) = c := by
  classical
  unfold ProdProbPair.expect
  rw [← Finset.sum_mul, P.sum_weight_eq_one, one_mul]

lemma ProdProbPair.expect_mono {ι₁ α₁ ι₂ α₂ : Type*}
    [Fintype ι₁] [Fintype α₁] [Fintype ι₂] [Fintype α₂]
    (P : ProdProbPair ι₁ α₁ ι₂ α₂) {X Y : (ι₁ → α₁) × (ι₂ → α₂) → ℝ}
    (h : ∀ ω, X ω ≤ Y ω) :
    P.expect X ≤ P.expect Y := by
  unfold ProdProbPair.expect
  exact Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (h ω) (P.weight_nonneg ω)

lemma ProdProbPair.abs_expect_le {ι₁ α₁ ι₂ α₂ : Type*}
    [Fintype ι₁] [Fintype α₁] [Fintype ι₂] [Fintype α₂]
    (P : ProdProbPair ι₁ α₁ ι₂ α₂) (X : (ι₁ → α₁) × (ι₂ → α₂) → ℝ) :
    |P.expect X| ≤ P.expect (fun ω => |X ω|) := by
  classical
  unfold ProdProbPair.expect
  calc |∑ ω, P.weight ω * X ω|
      ≤ ∑ ω, |P.weight ω * X ω| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ ω, P.weight ω * |X ω| := by
        refine Finset.sum_congr rfl fun ω _ => ?_
        rw [abs_mul, abs_of_nonneg (P.weight_nonneg ω)]

lemma ProdProbPair.prob_eq_expect_indicator {ι₁ α₁ ι₂ α₂ : Type*}
    [Fintype ι₁] [Fintype α₁] [Fintype ι₂] [Fintype α₂]
    (P : ProdProbPair ι₁ α₁ ι₂ α₂) (E : (ι₁ → α₁) × (ι₂ → α₂) → Prop) :
    open Classical in
    P.prob E = P.expect (fun ω => if E ω then (1 : ℝ) else 0) := by
  classical
  unfold ProdProbPair.prob ProdProbPair.expect
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases h : E ω <;> simp [h]

lemma ProdProbPair.prob_fst {ι₁ α₁ ι₂ α₂ : Type*}
    [Fintype ι₁] [Fintype α₁] [Fintype ι₂] [Fintype α₂]
    (P : ProdProbPair ι₁ α₁ ι₂ α₂) (E : (ι₁ → α₁) → Prop) :
    P.prob (fun ω => E ω.1) = P.fst.prob E := by
  classical
  rw [P.prob_eq_expect_indicator, P.fst.prob_eq_expect_indicator]
  have h := P.expect_mul (fun ω₁ => if E ω₁ then (1 : ℝ) else 0) (fun _ => (1 : ℝ))
  simp only [mul_one, P.snd.expect_const] at h
  exact h

lemma ProdProbPair.prob_snd {ι₁ α₁ ι₂ α₂ : Type*}
    [Fintype ι₁] [Fintype α₁] [Fintype ι₂] [Fintype α₂]
    (P : ProdProbPair ι₁ α₁ ι₂ α₂) (E : (ι₂ → α₂) → Prop) :
    P.prob (fun ω => E ω.2) = P.snd.prob E := by
  classical
  rw [P.prob_eq_expect_indicator, P.snd.prob_eq_expect_indicator]
  have h := P.expect_mul (fun _ => (1 : ℝ)) (fun ω₂ => if E ω₂ then (1 : ℝ) else 0)
  simp only [one_mul, P.fst.expect_const] at h
  exact h

lemma ProdProbPair.prob_mono {ι₁ α₁ ι₂ α₂ : Type*}
    [Fintype ι₁] [Fintype α₁] [Fintype ι₂] [Fintype α₂]
    (P : ProdProbPair ι₁ α₁ ι₂ α₂) {E₁ E₂ : (ι₁ → α₁) × (ι₂ → α₂) → Prop}
    (h : ∀ ω, E₁ ω → E₂ ω) :
    P.prob E₁ ≤ P.prob E₂ := by
  classical
  unfold ProdProbPair.prob
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun ω _ _ => P.weight_nonneg ω
  intro ω hω
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
  exact h ω hω

lemma ProdProbPair.prob_or_le {ι₁ α₁ ι₂ α₂ : Type*}
    [Fintype ι₁] [Fintype α₁] [Fintype ι₂] [Fintype α₂]
    (P : ProdProbPair ι₁ α₁ ι₂ α₂) (E₁ E₂ : (ι₁ → α₁) × (ι₂ → α₂) → Prop) :
    P.prob (fun ω => E₁ ω ∨ E₂ ω) ≤ P.prob E₁ + P.prob E₂ := by
  classical
  rw [P.prob_eq_expect_indicator, P.prob_eq_expect_indicator, P.prob_eq_expect_indicator]
  have hadd : ∀ X Y : (ι₁ → α₁) × (ι₂ → α₂) → ℝ,
      P.expect (fun ω => X ω + Y ω) = P.expect X + P.expect Y := by
    intro X Y; unfold ProdProbPair.expect; simp_rw [mul_add, Finset.sum_add_distrib]
  rw [← hadd]
  refine P.expect_mono fun ω => ?_
  by_cases h1 : E₁ ω <;> by_cases h2 : E₂ ω <;> simp [h1, h2]

lemma ProdProbPair.prob_false {ι₁ α₁ ι₂ α₂ : Type*}
    [Fintype ι₁] [Fintype α₁] [Fintype ι₂] [Fintype α₂]
    (P : ProdProbPair ι₁ α₁ ι₂ α₂) : P.prob (fun _ => False) = 0 := by
  classical
  unfold ProdProbPair.prob
  simp

lemma ProdProbPair.prob_exists_finset_le {ι₁ α₁ ι₂ α₂ β : Type*}
    [Fintype ι₁] [Fintype α₁] [Fintype ι₂] [Fintype α₂]
    (P : ProdProbPair ι₁ α₁ ι₂ α₂) (s : Finset β)
    (E : β → (ι₁ → α₁) × (ι₂ → α₂) → Prop) :
    P.prob (fun ω => ∃ b ∈ s, E b ω) ≤ ∑ b ∈ s, P.prob (E b) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [P.prob_false]
  | @insert a t hat ih =>
    have hsplit : P.prob (fun ω => ∃ b ∈ insert a t, E b ω) ≤
        P.prob (E a) + P.prob (fun ω => ∃ b ∈ t, E b ω) := by
      calc P.prob (fun ω => ∃ b ∈ insert a t, E b ω)
          ≤ P.prob (fun ω => E a ω ∨ ∃ b ∈ t, E b ω) := by
            refine P.prob_mono fun ω hω => ?_
            rcases hω with ⟨b, hb, hEb⟩
            rcases Finset.mem_insert.mp hb with rfl | hbt
            · exact Or.inl hEb
            · exact Or.inr ⟨b, hbt, hEb⟩
        _ ≤ P.prob (E a) + P.prob (fun ω => ∃ b ∈ t, E b ω) := P.prob_or_le _ _
    rw [Finset.sum_insert hat]
    linarith

lemma ProdProbPair.exists_not_of_prob_lt_one {ι₁ α₁ ι₂ α₂ : Type*}
    [Fintype ι₁] [Fintype α₁] [Fintype ι₂] [Fintype α₂]
    (P : ProdProbPair ι₁ α₁ ι₂ α₂) {E : (ι₁ → α₁) × (ι₂ → α₂) → Prop}
    (h : P.prob E < 1) :
    ∃ ω, ¬ E ω := by
  classical
  by_contra hall
  push Not at hall
  have h1 : P.prob E = 1 := by
    unfold ProdProbPair.prob
    have hf : Finset.univ.filter E = Finset.univ := by
      ext ω; simp [hall ω]
    rw [hf, P.sum_weight_eq_one]
  linarith

end ProdProb

section Concentration

private lemma exp_convex_interval_le {a b y lam : ℝ} (hab : a < b) (hay : a ≤ y) (hyb : y ≤ b) :
    Real.exp (lam * y) ≤
      ((b - y) / (b - a)) * Real.exp (lam * a) + ((y - a) / (b - a)) * Real.exp (lam * b) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have ht1 : 0 ≤ (b - y) / (b - a) := div_nonneg (sub_nonneg.mpr hyb) (le_of_lt hba)
  have ht2 : 0 ≤ (y - a) / (b - a) := div_nonneg (sub_nonneg.mpr hay) (le_of_lt hba)
  have hsum : (b - y) / (b - a) + (y - a) / (b - a) = 1 := by field_simp; ring
  have hcomb : ((b - y) / (b - a)) * (lam * a) + ((y - a) / (b - a)) * (lam * b) = lam * y := by
    field_simp; ring
  have hconv := convexOn_exp.2 (Set.mem_univ (lam * a)) (Set.mem_univ (lam * b)) ht1 ht2 hsum
  simp only [smul_eq_mul] at hconv
  rwa [hcomb] at hconv

private lemma hoeffding_phi_le {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (h : ℝ) :
    Real.exp (-θ * h) * (1 - θ + θ * Real.exp h) ≤ Real.exp (h ^ 2 / 8) := by
  have hD_pos : ∀ x : ℝ, 0 < 1 - θ + θ * Real.exp x := by
    intro x
    by_cases h0 : θ = 0
    · subst h0; norm_num
    · have hθpos : 0 < θ := lt_of_le_of_ne hθ0 (Ne.symm h0)
      have hexp : 0 < θ * Real.exp x := mul_pos hθpos (Real.exp_pos x)
      linarith
  let g : ℝ → ℝ := fun x => x ^ 2 / 8 + θ * x - Real.log (1 - θ + θ * Real.exp x)
  let g' : ℝ → ℝ := fun x => x / 4 + θ - (θ * Real.exp x) / (1 - θ + θ * Real.exp x)
  have hg_deriv : ∀ x : ℝ, HasDerivAt g (g' x) x := by
    intro x
    have h1 : HasDerivAt (fun t : ℝ => t ^ 2 / 8 + θ * t) (x / 4 + θ) x := by
      have ha : HasDerivAt (fun t : ℝ => t ^ 2 / 8) (2 * x / 8) x := by
        simpa [pow_one] using ((hasDerivAt_pow 2 x).div_const (8 : ℝ))
      have hb : HasDerivAt (fun t : ℝ => θ * t) (θ * 1) x := (hasDerivAt_id x).const_mul θ
      have hab : HasDerivAt (fun t : ℝ => t ^ 2 / 8 + θ * t) (2 * x / 8 + θ * 1) x := ha.add hb
      convert hab using 1
      ring
    have hD : HasDerivAt (fun t : ℝ => 1 - θ + θ * Real.exp t) (θ * Real.exp x) x := by
      have ha : HasDerivAt (fun t : ℝ => θ * Real.exp t) (θ * Real.exp x) x :=
        (Real.hasDerivAt_exp x).const_mul θ
      simpa using ha.const_add (1 - θ)
    have hlog : HasDerivAt (fun t : ℝ => Real.log (1 - θ + θ * Real.exp t))
        ((θ * Real.exp x) / (1 - θ + θ * Real.exp x)) x :=
      hD.log (ne_of_gt (hD_pos x))
    exact h1.sub hlog
  have hg'_deriv : ∀ x : ℝ,
      HasDerivAt g' (1 / 4 - ((θ * Real.exp x) / (1 - θ + θ * Real.exp x)) *
        (1 - (θ * Real.exp x) / (1 - θ + θ * Real.exp x))) x := by
    intro x
    have h1 : HasDerivAt (fun t : ℝ => t / 4 + θ) (1 / 4) x := by
      simpa using ((hasDerivAt_id x).div_const (4 : ℝ)).add_const θ
    have hN : HasDerivAt (fun t : ℝ => θ * Real.exp t) (θ * Real.exp x) x :=
      (Real.hasDerivAt_exp x).const_mul θ
    have hD : HasDerivAt (fun t : ℝ => 1 - θ + θ * Real.exp t) (θ * Real.exp x) x := by
      simpa using hN.const_add (1 - θ)
    have hq := hN.div hD (ne_of_gt (hD_pos x))
    have hsub : HasDerivAt g'
        (1 / 4 - (θ * Real.exp x * (1 - θ + θ * Real.exp x) -
          θ * Real.exp x * (θ * Real.exp x)) / (1 - θ + θ * Real.exp x) ^ 2) x :=
      h1.sub hq
    convert hsub using 1
    have hDne : (1 - θ + θ * Real.exp x) ≠ 0 := ne_of_gt (hD_pos x)
    field_simp
  have hg'_mono : Monotone g' := by
    refine monotone_of_deriv_nonneg (fun x => (hg'_deriv x).differentiableAt) fun x => ?_
    rw [(hg'_deriv x).deriv]
    set u := (θ * Real.exp x) / (1 - θ + θ * Real.exp x)
    nlinarith [sq_nonneg (u - 1 / 2)]
  have hg'0 : g' 0 = 0 := by simp [g']
  have hg0 : g 0 = 0 := by simp [g]
  have hg_nonneg : 0 ≤ g h := by
    rcases le_total 0 h with hge | hle
    · have hmono : MonotoneOn g (Set.Ici 0) := by
        refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
          (fun x _ => (hg_deriv x).continuousAt.continuousWithinAt)
          (fun x _ => (hg_deriv x).differentiableAt.differentiableWithinAt) ?_
        intro x hx
        rw [(hg_deriv x).deriv]
        have hx0 : 0 ≤ x := le_of_lt (by simpa [interior_Ici] using hx)
        linarith [hg'_mono hx0]
      rw [← hg0]
      exact hmono (Set.mem_Ici.mpr le_rfl) hge hge
    · have hanti : AntitoneOn g (Set.Iic 0) := by
        refine antitoneOn_of_deriv_nonpos (convex_Iic 0)
          (fun x _ => (hg_deriv x).continuousAt.continuousWithinAt)
          (fun x _ => (hg_deriv x).differentiableAt.differentiableWithinAt) ?_
        intro x hx
        rw [(hg_deriv x).deriv]
        have hx0 : x ≤ 0 := le_of_lt (by simpa [interior_Iic] using hx)
        linarith [hg'_mono hx0]
      rw [← hg0]
      exact hanti hle (Set.mem_Iic.mpr le_rfl) hle
  have hlog_le : Real.log (1 - θ + θ * Real.exp h) ≤ h ^ 2 / 8 + θ * h := by
    dsimp [g] at hg_nonneg; linarith
  have hexp_le : 1 - θ + θ * Real.exp h ≤ Real.exp (h ^ 2 / 8 + θ * h) := by
    rw [← Real.exp_log (hD_pos h)]
    exact Real.exp_le_exp.mpr hlog_le
  calc Real.exp (-θ * h) * (1 - θ + θ * Real.exp h)
      ≤ Real.exp (-θ * h) * Real.exp (h ^ 2 / 8 + θ * h) :=
        mul_le_mul_of_nonneg_left hexp_le (le_of_lt (Real.exp_pos _))
    _ = Real.exp (h ^ 2 / 8) := by
        rw [← Real.exp_add]
        congr 1
        ring

/-- **Hoeffding's Lemma**: for a finite real-valued random variable `Y` taking values in `[a, b]`
with mean `0`, its MGF satisfies `𝔼[exp(lam * Y)] ≤ exp(lam^2 * (b - a)^2 / 8)`. -/
lemma hoeffding_lemma {α : Type*} [Fintype α] (p : α → ℝ)
    (hp0 : ∀ x, 0 ≤ p x) (hp1 : ∑ x : α, p x = 1)
    (Y : α → ℝ) (a b : ℝ) (hY : ∀ x, a ≤ Y x ∧ Y x ≤ b)
    (hmean : ∑ x : α, p x * Y x = 0) (lam : ℝ) :
    ∑ x : α, p x * Real.exp (lam * Y x) ≤ Real.exp (lam ^ 2 * (b - a) ^ 2 / 8) := by
  have ha0 : a ≤ 0 := by
    calc a = ∑ x : α, p x * a := by rw [← Finset.sum_mul, hp1, one_mul]
      _ ≤ ∑ x : α, p x * Y x :=
          Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hY x).1 (hp0 x)
      _ = 0 := hmean
  have h0b : 0 ≤ b := by
    calc (0 : ℝ) = ∑ x : α, p x * Y x := hmean.symm
      _ ≤ ∑ x : α, p x * b :=
          Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hY x).2 (hp0 x)
      _ = b := by rw [← Finset.sum_mul, hp1, one_mul]
  rcases eq_or_lt_of_le (le_trans ha0 h0b) with hab_eq | hab
  · have ha_zero : a = 0 := by linarith
    have hb_zero : b = 0 := by linarith
    have hY0 : ∀ x, Y x = 0 := fun x => le_antisymm (hb_zero ▸ (hY x).2) (ha_zero ▸ (hY x).1)
    simp [hY0, ha_zero, hb_zero, hp1]
  · have hba : 0 < b - a := sub_pos.mpr hab
    let θ : ℝ := -a / (b - a)
    have hθ0 : 0 ≤ θ := div_nonneg (by linarith) (le_of_lt hba)
    have hθ1 : θ ≤ 1 := by
      rw [div_le_one hba]; linarith
    have hstep1 : ∑ x : α, p x * Real.exp (lam * Y x) ≤
        ((b / (b - a)) * Real.exp (lam * a) + ((-a) / (b - a)) * Real.exp (lam * b)) := by
      calc ∑ x : α, p x * Real.exp (lam * Y x)
          ≤ ∑ x : α, p x * (((b - Y x) / (b - a)) * Real.exp (lam * a) +
              ((Y x - a) / (b - a)) * Real.exp (lam * b)) :=
            Finset.sum_le_sum fun x _ =>
              mul_le_mul_of_nonneg_left
                (exp_convex_interval_le hab (hY x).1 (hY x).2) (hp0 x)
        _ = (∑ x : α, p x * ((b - Y x) / (b - a))) * Real.exp (lam * a) +
            (∑ x : α, p x * ((Y x - a) / (b - a))) * Real.exp (lam * b) := by
            simp_rw [mul_add, Finset.sum_add_distrib, ← mul_assoc, ← Finset.sum_mul]
        _ = (b / (b - a)) * Real.exp (lam * a) + ((-a) / (b - a)) * Real.exp (lam * b) := by
            have hs1 : ∑ x : α, p x * ((b - Y x) / (b - a)) = b / (b - a) := by
              have : ∀ x : α, p x * ((b - Y x) / (b - a)) =
                  (p x * b - p x * Y x) / (b - a) := fun x => by ring
              simp_rw [this, ← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.sum_mul, hp1,
                hmean]
              ring
            have hs2 : ∑ x : α, p x * ((Y x - a) / (b - a)) = (-a) / (b - a) := by
              have : ∀ x : α, p x * ((Y x - a) / (b - a)) =
                  (p x * Y x - p x * a) / (b - a) := fun x => by ring
              simp_rw [this, ← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.sum_mul, hp1,
                hmean]
              ring
            rw [hs1, hs2]
    have hstep2 : (b / (b - a)) * Real.exp (lam * a) + ((-a) / (b - a)) * Real.exp (lam * b) =
        Real.exp (-θ * (lam * (b - a))) * (1 - θ + θ * Real.exp (lam * (b - a))) := by
      have hba_ne : b - a ≠ 0 := ne_of_gt hba
      have h1mθ : 1 - θ = b / (b - a) := by dsimp [θ]; field_simp; ring
      have hθh : -θ * (lam * (b - a)) = lam * a := by dsimp [θ]; field_simp
      have hexp_b : Real.exp (lam * a) * Real.exp (lam * (b - a)) = Real.exp (lam * b) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [h1mθ, hθh]
      have htheta : θ = (-a) / (b - a) := rfl
      calc (b / (b - a)) * Real.exp (lam * a) + ((-a) / (b - a)) * Real.exp (lam * b)
          = (b / (b - a)) * Real.exp (lam * a) +
              θ * (Real.exp (lam * a) * Real.exp (lam * (b - a))) := by rw [htheta, hexp_b]
        _ = Real.exp (lam * a) * (b / (b - a) + θ * Real.exp (lam * (b - a))) := by ring
    calc ∑ x : α, p x * Real.exp (lam * Y x)
        ≤ Real.exp (-θ * (lam * (b - a))) * (1 - θ + θ * Real.exp (lam * (b - a))) :=
          hstep2 ▸ hstep1
      _ ≤ Real.exp ((lam * (b - a)) ^ 2 / 8) := hoeffding_phi_le hθ0 hθ1 (lam * (b - a))
      _ = Real.exp (lam ^ 2 * (b - a) ^ 2 / 8) := by congr 1; ring

/-- **Hoeffding's Inequality (upper tail)** for sums of independent bounded coordinate variables. -/
theorem ProdProb.hoeffding_upper {ι α : Type*} [Fintype ι] [Fintype α]
    (P : ProdProb ι α) (X : ι → α → ℝ) (a b : ι → ℝ)
    (hX : ∀ i x, a i ≤ X i x ∧ X i x ≤ b i)
    {t : ℝ} (ht : 0 ≤ t)
    (hV : 0 < ∑ i : ι, (b i - a i) ^ 2) :
    let μ := ∑ i : ι, ∑ x : α, P.pmf i x * X i x
    P.prob (fun ω => μ + t ≤ ∑ i : ι, X i (ω i)) ≤
      Real.exp (-2 * t ^ 2 / ∑ i : ι, (b i - a i) ^ 2) := by
  intro μ
  set V := ∑ i : ι, (b i - a i) ^ 2
  set lam := 4 * t / V
  have hlam : 0 ≤ lam := div_nonneg (by linarith) (le_of_lt hV)
  let μi : ι → ℝ := fun i => ∑ x : α, P.pmf i x * X i x
  let Y : ι → α → ℝ := fun i x => X i x - μi i
  have hprob_eq : P.prob (fun ω => μ + t ≤ ∑ i : ι, X i (ω i)) =
      P.prob (fun ω => t ≤ ∑ i : ι, Y i (ω i)) := by
    refine le_antisymm (P.prob_mono fun ω hω => ?_) (P.prob_mono fun ω hω => ?_)
    · simp only [Y, Finset.sum_sub_distrib]; linarith
    · simp only [Y, Finset.sum_sub_distrib] at hω; linarith
  rw [hprob_eq]
  have hmgf := P.chernoff_mgf_upper (fun ω => ∑ i : ι, Y i (ω i)) t hlam
  have hexp_prod : P.expect (fun ω => Real.exp (lam * ∑ i : ι, Y i (ω i))) =
      ∏ i : ι, ∑ x : α, P.pmf i x * Real.exp (lam * Y i x) := by
    have hfun : (fun ω : ι → α => Real.exp (lam * ∑ i : ι, Y i (ω i))) =
        (fun ω => ∏ i : ι, Real.exp (lam * Y i (ω i))) := by
      ext ω
      rw [Finset.mul_sum, Real.exp_sum]
    rw [hfun]
    exact P.expect_prod (fun i x => Real.exp (lam * Y i x))
  have hprod_le : (∏ i : ι, ∑ x : α, P.pmf i x * Real.exp (lam * Y i x)) ≤
      ∏ i : ι, Real.exp (lam ^ 2 * (b i - a i) ^ 2 / 8) := by
    refine Finset.prod_le_prod (fun i _ => Finset.sum_nonneg fun x _ =>
      mul_nonneg (P.nonneg i x) (le_of_lt (Real.exp_pos _))) fun i _ => ?_
    have hmean : ∑ x : α, P.pmf i x * Y i x = 0 := by
      simp only [Y, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, P.sum_one i, one_mul, μi,
        sub_self]
    have hbound : ∀ x, a i - μi i ≤ Y i x ∧ Y i x ≤ b i - μi i := fun x =>
      ⟨sub_le_sub_right (hX i x).1 _, sub_le_sub_right (hX i x).2 _⟩
    have hhl := hoeffding_lemma (P.pmf i) (P.nonneg i) (P.sum_one i) (Y i)
      (a i - μi i) (b i - μi i) hbound hmean lam
    simpa [sub_sub_sub_cancel_right] using hhl
  calc P.prob (fun ω => t ≤ ∑ i : ι, Y i (ω i))
      ≤ Real.exp (-lam * t) * ∏ i : ι, Real.exp (lam ^ 2 * (b i - a i) ^ 2 / 8) :=
        le_trans hmgf (mul_le_mul_of_nonneg_left (hexp_prod ▸ hprod_le)
          (le_of_lt (Real.exp_pos _)))
    _ = Real.exp (-lam * t + ∑ i : ι, lam ^ 2 * (b i - a i) ^ 2 / 8) := by
        rw [← Real.exp_sum, ← Real.exp_add]
    _ = Real.exp (-2 * t ^ 2 / V) := by
        congr 1
        have hsum : ∑ i : ι, lam ^ 2 * (b i - a i) ^ 2 / 8 = lam ^ 2 * V / 8 := by
          simp_rw [← Finset.sum_div, ← Finset.mul_sum]; rfl
        rw [hsum]
        have hVne : V ≠ 0 := ne_of_gt hV
        dsimp [lam]
        field_simp
        ring

/-- **Hoeffding's Inequality (lower tail)** for sums of independent bounded coordinate variables. -/
theorem ProdProb.hoeffding_lower {ι α : Type*} [Fintype ι] [Fintype α]
    (P : ProdProb ι α) (X : ι → α → ℝ) (a b : ι → ℝ)
    (hX : ∀ i x, a i ≤ X i x ∧ X i x ≤ b i)
    {t : ℝ} (ht : 0 ≤ t)
    (hV : 0 < ∑ i : ι, (b i - a i) ^ 2) :
    let μ := ∑ i : ι, ∑ x : α, P.pmf i x * X i x
    P.prob (fun ω => ∑ i : ι, X i (ω i) ≤ μ - t) ≤
      Real.exp (-2 * t ^ 2 / ∑ i : ι, (b i - a i) ^ 2) := by
  intro μ
  have hV' : ∑ i : ι, (-a i - -b i) ^ 2 = ∑ i : ι, (b i - a i) ^ 2 :=
    Finset.sum_congr rfl fun i _ => by ring
  have hup := P.hoeffding_upper (fun i x => -X i x) (fun i => -b i) (fun i => -a i)
    (fun i x => ⟨neg_le_neg (hX i x).2, neg_le_neg (hX i x).1⟩) ht (hV'.symm ▸ hV)
  rw [hV'] at hup
  have hμ' : ∑ i : ι, ∑ x : α, P.pmf i x * -X i x = -μ := by
    simp_rw [mul_neg, Finset.sum_neg_distrib]; rfl
  refine le_trans (P.prob_mono fun ω hω => ?_) hup
  rw [hμ', Finset.sum_neg_distrib]
  linarith

/-- **Hoeffding's Inequality (two-sided)** for sums of independent bounded coordinate variables. -/
theorem ProdProb.hoeffding_two_sided {ι α : Type*} [Fintype ι] [Fintype α]
    (P : ProdProb ι α) (X : ι → α → ℝ) (a b : ι → ℝ)
    (hX : ∀ i x, a i ≤ X i x ∧ X i x ≤ b i)
    {t : ℝ} (ht : 0 ≤ t)
    (hV : 0 < ∑ i : ι, (b i - a i) ^ 2) :
    let μ := ∑ i : ι, ∑ x : α, P.pmf i x * X i x
    P.prob (fun ω => t ≤ |(∑ i : ι, X i (ω i)) - μ|) ≤
      2 * Real.exp (-2 * t ^ 2 / ∑ i : ι, (b i - a i) ^ 2) := by
  intro μ
  have hle : P.prob (fun ω => t ≤ |(∑ i : ι, X i (ω i)) - μ|) ≤
      P.prob (fun ω => μ + t ≤ ∑ i : ι, X i (ω i) ∨ ∑ i : ι, X i (ω i) ≤ μ - t) := by
    refine P.prob_mono fun ω hω => ?_
    rcases le_abs.mp hω with h1 | h2
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  calc P.prob (fun ω => t ≤ |(∑ i : ι, X i (ω i)) - μ|)
      ≤ P.prob (fun ω => μ + t ≤ ∑ i : ι, X i (ω i)) +
        P.prob (fun ω => ∑ i : ι, X i (ω i) ≤ μ - t) :=
        le_trans hle (P.prob_or_le _ _)
    _ ≤ Real.exp (-2 * t ^ 2 / ∑ i : ι, (b i - a i) ^ 2) +
        Real.exp (-2 * t ^ 2 / ∑ i : ι, (b i - a i) ^ 2) :=
        add_le_add (P.hoeffding_upper X a b hX ht hV) (P.hoeffding_lower X a b hX ht hV)
    _ = 2 * Real.exp (-2 * t ^ 2 / ∑ i : ι, (b i - a i) ^ 2) := by ring

private lemma unit_mgf_le {α : Type*} [Fintype α] (p : α → ℝ)
    (hp0 : ∀ x, 0 ≤ p x) (hp1 : ∑ x : α, p x = 1)
    (Y : α → ℝ) (hY : ∀ x, 0 ≤ Y x ∧ Y x ≤ 1) (lam : ℝ) :
    ∑ x : α, p x * Real.exp (lam * Y x) ≤
      Real.exp ((∑ x : α, p x * Y x) * (Real.exp lam - 1)) := by
  have h1 : ∀ x : α, Real.exp (lam * Y x) ≤ 1 + Y x * (Real.exp lam - 1) := by
    intro x
    have h := exp_convex_interval_le (a := 0) (b := 1) (y := Y x) (lam := lam)
      zero_lt_one (hY x).1 (hY x).2
    simp only [sub_zero, div_one, mul_zero, mul_one, Real.exp_zero] at h
    linarith
  calc ∑ x : α, p x * Real.exp (lam * Y x)
      ≤ ∑ x : α, p x * (1 + Y x * (Real.exp lam - 1)) :=
        Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h1 x) (hp0 x)
    _ = 1 + (∑ x : α, p x * Y x) * (Real.exp lam - 1) := by
        simp_rw [mul_add, mul_one, ← mul_assoc, Finset.sum_add_distrib, hp1, ← Finset.sum_mul]
    _ ≤ Real.exp ((∑ x : α, p x * Y x) * (Real.exp lam - 1)) := by
        linarith [Real.add_one_le_exp ((∑ x : α, p x * Y x) * (Real.exp lam - 1))]

private lemma exp_neg_le_quad {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-x) ≤ 1 - x + x ^ 2 / 2 := by
  let f : ℝ → ℝ := fun t => 1 - t + t ^ 2 / 2 - Real.exp (-t)
  have hf_deriv : ∀ t : ℝ, HasDerivAt f (-1 + t + Real.exp (-t)) t := by
    intro t
    have ha : HasDerivAt (fun s : ℝ => 1 - s) (0 - 1) t :=
      (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)
    have hb : HasDerivAt (fun s : ℝ => s ^ 2 / 2) (2 * t / 2) t := by
      simpa [pow_one] using ((hasDerivAt_pow 2 t).div_const (2 : ℝ))
    have h1 : HasDerivAt (fun s : ℝ => 1 - s + s ^ 2 / 2) (-1 + t) t := by
      have hab : HasDerivAt (fun s : ℝ => 1 - s + s ^ 2 / 2) ((0 - 1) + 2 * t / 2) t :=
        ha.add hb
      convert hab using 1
      ring
    have h2 : HasDerivAt (fun s : ℝ => Real.exp (-s)) (Real.exp (-t) * (-1)) t :=
      (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id t).neg
    have hsub : HasDerivAt f ((-1 + t) - Real.exp (-t) * (-1)) t := h1.sub h2
    convert hsub using 1
    ring
  have hmono : MonotoneOn f (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t _ => (hf_deriv t).continuousAt.continuousWithinAt)
      (fun t _ => (hf_deriv t).differentiableAt.differentiableWithinAt) ?_
    intro t _
    rw [(hf_deriv t).deriv]
    linarith [Real.add_one_le_exp (-t)]
  have hf0 : f 0 = 0 := by simp [f]
  have hfx : 0 ≤ f x := hf0 ▸ hmono (Set.mem_Ici.mpr le_rfl) hx hx
  dsimp [f] at hfx
  linarith

private lemma exp_le_quad_three_quarters {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 2 / 3) :
    Real.exp x ≤ 1 + x + (3 / 4) * x ^ 2 := by
  have habs : |x| ≤ 1 := by rw [abs_of_nonneg hx0]; linarith
  have hb := Real.exp_bound habs (n := 3) (by omega)
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_zero] at hb
  simp only [Nat.factorial, pow_zero, pow_one, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat,
    div_one, zero_add] at hb
  rw [abs_of_nonneg hx0] at hb
  have hupper : Real.exp x - (1 + x + x ^ 2 / 2) ≤ x ^ 3 * (4 / 18) := by
    have h1 := (abs_le.mp hb).2
    norm_num at h1 ⊢
    linarith
  have hcube : x ^ 3 * (4 / 18) ≤ (1 / 4) * x ^ 2 := by
    have hx2 : 0 ≤ x ^ 2 := sq_nonneg x
    nlinarith
  linarith

/-- **Multiplicative Chernoff Bound (lower tail)** for sums of independent `[0, 1]`-valued
coordinate variables. -/
theorem ProdProb.chernoff_lower {ι α : Type*} [Fintype ι] [Fintype α]
    (P : ProdProb ι α) (X : ι → α → ℝ)
    (hX : ∀ i x, 0 ≤ X i x ∧ X i x ≤ 1)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (_hδ1 : δ ≤ 1) :
    let μ := ∑ i : ι, ∑ x : α, P.pmf i x * X i x
    P.prob (fun ω => ∑ i : ι, X i (ω i) ≤ (1 - δ) * μ) ≤ Real.exp (-δ ^ 2 * μ / 2) := by
  intro μ
  have hμ0 : 0 ≤ μ := Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun x _ => mul_nonneg (P.nonneg i x) (hX i x).1
  have hmgf := P.chernoff_mgf_lower (fun ω => ∑ i : ι, X i (ω i)) ((1 - δ) * μ) hδ0
  have hexp_prod : P.expect (fun ω => Real.exp (-δ * ∑ i : ι, X i (ω i))) =
      ∏ i : ι, ∑ x : α, P.pmf i x * Real.exp (-δ * X i x) := by
    have hfun : (fun ω : ι → α => Real.exp (-δ * ∑ i : ι, X i (ω i))) =
        (fun ω => ∏ i : ι, Real.exp (-δ * X i (ω i))) := by
      ext ω
      rw [Finset.mul_sum, Real.exp_sum]
    rw [hfun]
    exact P.expect_prod (fun i x => Real.exp (-δ * X i x))
  have hprod_le : (∏ i : ι, ∑ x : α, P.pmf i x * Real.exp (-δ * X i x)) ≤
      Real.exp (μ * (Real.exp (-δ) - 1)) := by
    calc (∏ i : ι, ∑ x : α, P.pmf i x * Real.exp (-δ * X i x))
        ≤ ∏ i : ι, Real.exp ((∑ x : α, P.pmf i x * X i x) * (Real.exp (-δ) - 1)) :=
          Finset.prod_le_prod (fun i _ => Finset.sum_nonneg fun x _ =>
            mul_nonneg (P.nonneg i x) (le_of_lt (Real.exp_pos _)))
            fun i _ => unit_mgf_le (P.pmf i) (P.nonneg i) (P.sum_one i) (X i) (hX i) (-δ)
      _ = Real.exp (μ * (Real.exp (-δ) - 1)) := by
          rw [← Real.exp_sum, ← Finset.sum_mul]
  calc P.prob (fun ω => ∑ i : ι, X i (ω i) ≤ (1 - δ) * μ)
      ≤ Real.exp (δ * ((1 - δ) * μ)) * Real.exp (μ * (Real.exp (-δ) - 1)) :=
        le_trans hmgf (mul_le_mul_of_nonneg_left (hexp_prod ▸ hprod_le)
          (le_of_lt (Real.exp_pos _)))
    _ = Real.exp (δ * ((1 - δ) * μ) + μ * (Real.exp (-δ) - 1)) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (-δ ^ 2 * μ / 2) := by
        apply Real.exp_le_exp.mpr
        have hq := exp_neg_le_quad hδ0
        have hmul : μ * (Real.exp (-δ) - 1) ≤ μ * (-δ + δ ^ 2 / 2) :=
          mul_le_mul_of_nonneg_left (by linarith) hμ0
        linarith

/-- **Multiplicative Chernoff Bound (upper tail, `0 ≤ δ ≤ 1`)** for sums of independent
`[0, 1]`-valued coordinate variables. -/
theorem ProdProb.chernoff_upper {ι α : Type*} [Fintype ι] [Fintype α]
    (P : ProdProb ι α) (X : ι → α → ℝ)
    (hX : ∀ i x, 0 ≤ X i x ∧ X i x ≤ 1)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    let μ := ∑ i : ι, ∑ x : α, P.pmf i x * X i x
    P.prob (fun ω => (1 + δ) * μ ≤ ∑ i : ι, X i (ω i)) ≤ Real.exp (-δ ^ 2 * μ / 3) := by
  intro μ
  have hμ0 : 0 ≤ μ := Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun x _ => mul_nonneg (P.nonneg i x) (hX i x).1
  set lam : ℝ := (2 / 3) * δ
  have hlam0 : 0 ≤ lam := by dsimp [lam]; linarith
  have hlam1 : lam ≤ 2 / 3 := by dsimp [lam]; linarith
  have hmgf := P.chernoff_mgf_upper (fun ω => ∑ i : ι, X i (ω i)) ((1 + δ) * μ) hlam0
  have hexp_prod : P.expect (fun ω => Real.exp (lam * ∑ i : ι, X i (ω i))) =
      ∏ i : ι, ∑ x : α, P.pmf i x * Real.exp (lam * X i x) := by
    have hfun : (fun ω : ι → α => Real.exp (lam * ∑ i : ι, X i (ω i))) =
        (fun ω => ∏ i : ι, Real.exp (lam * X i (ω i))) := by
      ext ω
      rw [Finset.mul_sum, Real.exp_sum]
    rw [hfun]
    exact P.expect_prod (fun i x => Real.exp (lam * X i x))
  have hprod_le : (∏ i : ι, ∑ x : α, P.pmf i x * Real.exp (lam * X i x)) ≤
      Real.exp (μ * (Real.exp lam - 1)) := by
    calc (∏ i : ι, ∑ x : α, P.pmf i x * Real.exp (lam * X i x))
        ≤ ∏ i : ι, Real.exp ((∑ x : α, P.pmf i x * X i x) * (Real.exp lam - 1)) :=
          Finset.prod_le_prod (fun i _ => Finset.sum_nonneg fun x _ =>
            mul_nonneg (P.nonneg i x) (le_of_lt (Real.exp_pos _)))
            fun i _ => unit_mgf_le (P.pmf i) (P.nonneg i) (P.sum_one i) (X i) (hX i) lam
      _ = Real.exp (μ * (Real.exp lam - 1)) := by
          rw [← Real.exp_sum, ← Finset.sum_mul]
  calc P.prob (fun ω => (1 + δ) * μ ≤ ∑ i : ι, X i (ω i))
      ≤ Real.exp (-lam * ((1 + δ) * μ)) * Real.exp (μ * (Real.exp lam - 1)) :=
        le_trans hmgf (mul_le_mul_of_nonneg_left (hexp_prod ▸ hprod_le)
          (le_of_lt (Real.exp_pos _)))
    _ = Real.exp (-lam * ((1 + δ) * μ) + μ * (Real.exp lam - 1)) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (-δ ^ 2 * μ / 3) := by
        apply Real.exp_le_exp.mpr
        have hq := exp_le_quad_three_quarters hlam0 hlam1
        have hmul : μ * (Real.exp lam - 1) ≤ μ * (lam + (3 / 4) * lam ^ 2) :=
          mul_le_mul_of_nonneg_left (by linarith) hμ0
        have heq : -lam * ((1 + δ) * μ) + μ * (lam + (3 / 4) * lam ^ 2) = -δ ^ 2 * μ / 3 := by
          dsimp [lam]; ring
        linarith

/-- **Multiplicative Chernoff Bound (large deviations)** for sums of independent `[0, 1]`-valued
coordinate variables: for `0 < μ ≤ t`, `P(S ≥ t) ≤ (e * μ / t)^t`. -/
theorem ProdProb.chernoff_upper_large {ι α : Type*} [Fintype ι] [Fintype α]
    (P : ProdProb ι α) (X : ι → α → ℝ)
    (hX : ∀ i x, 0 ≤ X i x ∧ X i x ≤ 1)
    {t : ℝ} (hμ : 0 < ∑ i : ι, ∑ x : α, P.pmf i x * X i x)
    (hμt : ∑ i : ι, ∑ x : α, P.pmf i x * X i x ≤ t) :
    let μ := ∑ i : ι, ∑ x : α, P.pmf i x * X i x
    P.prob (fun ω => t ≤ ∑ i : ι, X i (ω i)) ≤ (Real.exp 1 * μ / t) ^ t := by
  intro μ
  have ht : 0 < t := lt_of_lt_of_le hμ hμt
  set lam : ℝ := Real.log (t / μ)
  have htμ_ge : 1 ≤ t / μ := (one_le_div hμ).mpr hμt
  have htμ_pos : 0 < t / μ := div_pos ht hμ
  have hlam0 : 0 ≤ lam := Real.log_nonneg htμ_ge
  have hmgf := P.chernoff_mgf_upper (fun ω => ∑ i : ι, X i (ω i)) t hlam0
  have hexp_prod : P.expect (fun ω => Real.exp (lam * ∑ i : ι, X i (ω i))) =
      ∏ i : ι, ∑ x : α, P.pmf i x * Real.exp (lam * X i x) := by
    have hfun : (fun ω : ι → α => Real.exp (lam * ∑ i : ι, X i (ω i))) =
        (fun ω => ∏ i : ι, Real.exp (lam * X i (ω i))) := by
      ext ω
      rw [Finset.mul_sum, Real.exp_sum]
    rw [hfun]
    exact P.expect_prod (fun i x => Real.exp (lam * X i x))
  have hprod_le : (∏ i : ι, ∑ x : α, P.pmf i x * Real.exp (lam * X i x)) ≤
      Real.exp (μ * (Real.exp lam - 1)) := by
    calc (∏ i : ι, ∑ x : α, P.pmf i x * Real.exp (lam * X i x))
        ≤ ∏ i : ι, Real.exp ((∑ x : α, P.pmf i x * X i x) * (Real.exp lam - 1)) :=
          Finset.prod_le_prod (fun i _ => Finset.sum_nonneg fun x _ =>
            mul_nonneg (P.nonneg i x) (le_of_lt (Real.exp_pos _)))
            fun i _ => unit_mgf_le (P.pmf i) (P.nonneg i) (P.sum_one i) (X i) (hX i) lam
      _ = Real.exp (μ * (Real.exp lam - 1)) := by
          rw [← Real.exp_sum, ← Finset.sum_mul]
  have hexp_lam : Real.exp lam = t / μ := Real.exp_log htμ_pos
  have hbase_pos : 0 < Real.exp 1 * μ / t := div_pos (mul_pos (Real.exp_pos 1) hμ) ht
  calc P.prob (fun ω => t ≤ ∑ i : ι, X i (ω i))
      ≤ Real.exp (-lam * t) * Real.exp (μ * (Real.exp lam - 1)) :=
        le_trans hmgf (mul_le_mul_of_nonneg_left (hexp_prod ▸ hprod_le)
          (le_of_lt (Real.exp_pos _)))
    _ = Real.exp (-lam * t + μ * (t / μ - 1)) := by rw [← Real.exp_add, hexp_lam]
    _ ≤ Real.exp (-lam * t + t) := by
        apply Real.exp_le_exp.mpr
        have hμne : μ ≠ 0 := ne_of_gt hμ
        have : μ * (t / μ - 1) = t - μ := by field_simp
        linarith
    _ = (Real.exp 1 * μ / t) ^ t := by
        rw [Real.rpow_def_of_pos hbase_pos]
        congr 1
        have hlog_eq : Real.log (Real.exp 1 * μ / t) = 1 - Real.log (t / μ) := by
          rw [Real.log_div (ne_of_gt (mul_pos (Real.exp_pos 1) hμ)) (ne_of_gt ht),
            Real.log_mul (ne_of_gt (Real.exp_pos 1)) (ne_of_gt hμ), Real.log_exp,
            Real.log_div (ne_of_gt ht) (ne_of_gt hμ)]
          ring
        rw [hlog_eq]
        dsimp [lam]
        ring

private lemma mcdiarmid_mgf_fin {α : Type*} [Fintype α] :
    ∀ (n : ℕ) (P : ProdProb (Fin n) α) (f : (Fin n → α) → ℝ) (c : Fin n → ℝ),
      (∀ i, 0 ≤ c i) →
      (∀ i ω a, |f (Function.update ω i a) - f ω| ≤ c i) →
      ∀ lam : ℝ,
        P.expect (fun ω => Real.exp (lam * (f ω - P.expect f))) ≤
          Real.exp (lam ^ 2 * (∑ i : Fin n, c i ^ 2) / 8)
  | 0, P, f, c, _, _, lam => by
    have huniq : ∀ ω : Fin 0 → α, ω = Fin.elim0 := fun ω => funext fun i => i.elim0
    have hwt : P.weight Fin.elim0 = 1 := by simp [ProdProb.weight]
    have hexp_eq : ∀ g : (Fin 0 → α) → ℝ, P.expect g = g Fin.elim0 := by
      intro g
      classical
      unfold ProdProb.expect
      rw [Fintype.sum_unique]
      have hdef : (default : Fin 0 → α) = Fin.elim0 := huniq default
      rw [hdef, hwt, one_mul]
    rw [hexp_eq, hexp_eq]
    simp
  | n + 1, P, f, c, hc, hdiff, lam => by
    let P' : ProdProb (Fin n) α :=
      { pmf := fun i a => P.pmf i.succ a
        nonneg := fun i a => P.nonneg i.succ a
        sum_one := fun i => P.sum_one i.succ }
    let eEquiv : α × (Fin n → α) ≃ (Fin (n + 1) → α) :=
      { toFun := fun p => Fin.cons p.1 p.2
        invFun := fun ω => (ω 0, fun i => ω i.succ)
        left_inv := fun ⟨a, ω'⟩ => by ext <;> simp
        right_inv := fun ω => by
          ext i
          refine Fin.cases ?_ ?_ i <;> simp }
    have hwt_cons : ∀ a ω', P.weight (Fin.cons a ω') = P.pmf 0 a * P'.weight ω' := by
      intro a ω'
      unfold ProdProb.weight
      rw [Fin.prod_univ_succ]
      simp [P']
    have hexp_split : ∀ g : (Fin (n + 1) → α) → ℝ,
        P.expect g = ∑ a : α, P.pmf 0 a * P'.expect (fun ω' => g (Fin.cons a ω')) := by
      intro g
      classical
      unfold ProdProb.expect
      have hsum : ∑ ω : Fin (n + 1) → α, P.weight ω * g ω =
          ∑ p : α × (Fin n → α), P.weight (eEquiv p) * g (eEquiv p) :=
        (Fintype.sum_equiv eEquiv (fun p => P.weight (eEquiv p) * g (eEquiv p))
          (fun ω => P.weight ω * g ω) fun _ => rfl).symm
      trans ∑ p : α × (Fin n → α), P.weight (eEquiv p) * g (eEquiv p)
      · convert hsum
      · rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun a _ => ?_
        trans ∑ ω' : Fin n → α, P.pmf 0 a * (P'.weight ω' * g (Fin.cons a ω'))
        · refine Finset.sum_congr rfl fun ω' _ => ?_
          change P.weight (Fin.cons a ω') * g (Fin.cons a ω') =
            P.pmf 0 a * (P'.weight ω' * g (Fin.cons a ω'))
          rw [hwt_cons, mul_assoc]
        · rw [← Finset.mul_sum]
          congr 1
          convert rfl
    let h : α → ℝ := fun a => P'.expect (fun ω' => f (Fin.cons a ω'))
    have hEf : P.expect f = ∑ a : α, P.pmf 0 a * h a := hexp_split f
    have hIH : ∀ a : α,
        P'.expect (fun ω' => Real.exp (lam * (f (Fin.cons a ω') - h a))) ≤
          Real.exp (lam ^ 2 * (∑ i : Fin n, c i.succ ^ 2) / 8) := by
      intro a
      refine mcdiarmid_mgf_fin n P' (fun ω' => f (Fin.cons a ω')) (fun i => c i.succ)
        (fun i => hc i.succ) ?_ lam
      intro i ω' b
      have hupd : (Fin.cons a (Function.update ω' i b) : Fin (n + 1) → α) =
          Function.update (Fin.cons a ω' : Fin (n + 1) → α) i.succ b := by
        ext j
        refine Fin.cases ?_ ?_ j
        · simp [Function.update, (Fin.succ_ne_zero i).symm]
        · intro k
          by_cases hki : k = i
          · subst hki; simp
          · simp [Function.update, hki]
      rw [hupd]
      exact hdiff i.succ (Fin.cons a ω') b
    have hα_ne : (Finset.univ : Finset α).Nonempty := by
      by_contra hne
      rw [Finset.not_nonempty_iff_eq_empty] at hne
      have h1 := P.sum_one 0
      rw [hne, Finset.sum_empty] at h1
      norm_num at h1
    let Y : α → ℝ := fun a => h a - P.expect f
    let lo : ℝ := Finset.univ.inf' hα_ne Y
    have hY_range : ∀ a : α, lo ≤ Y a ∧ Y a ≤ lo + c 0 := by
      intro a
      constructor
      · exact Finset.inf'_le Y (Finset.mem_univ a)
      · obtain ⟨a₀, _, ha₀⟩ := Finset.exists_mem_eq_inf' hα_ne Y
        have hdiff_h : h a - h a₀ ≤ c 0 := by
          dsimp [h]
          rw [← P'.expect_sub]
          calc P'.expect (fun ω' => f (Fin.cons a ω') - f (Fin.cons a₀ ω'))
              ≤ P'.expect (fun _ => c 0) := by
                refine P'.expect_mono fun ω' => ?_
                have hupd : (Fin.cons a ω' : Fin (n + 1) → α) =
                    Function.update (Fin.cons a₀ ω' : Fin (n + 1) → α) 0 a := by
                  ext j
                  refine Fin.cases ?_ ?_ j <;> simp
                rw [hupd]
                exact le_trans (le_abs_self _) (hdiff 0 (Fin.cons a₀ ω') a)
            _ = c 0 := P'.expect_const (c 0)
        dsimp [lo, Y] at ha₀ ⊢
        linarith
    have hY_mean : ∑ a : α, P.pmf 0 a * Y a = 0 := by
      simp only [Y, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, P.sum_one 0, one_mul, hEf,
        sub_self]
    have hstep0 : ∑ a : α, P.pmf 0 a * Real.exp (lam * Y a) ≤
        Real.exp (lam ^ 2 * (c 0) ^ 2 / 8) := by
      have hhl := hoeffding_lemma (P.pmf 0) (P.nonneg 0) (P.sum_one 0) Y lo (lo + c 0)
        hY_range hY_mean lam
      simpa using hhl
    calc P.expect (fun ω => Real.exp (lam * (f ω - P.expect f)))
        = ∑ a : α, P.pmf 0 a *
            P'.expect (fun ω' => Real.exp (lam * (f (Fin.cons a ω') - P.expect f))) :=
          hexp_split _
      _ = ∑ a : α, P.pmf 0 a * (Real.exp (lam * Y a) *
            P'.expect (fun ω' => Real.exp (lam * (f (Fin.cons a ω') - h a)))) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          congr 1
          rw [← P'.expect_const_mul]
          congr 1
          ext ω'
          rw [← Real.exp_add]
          congr 1
          dsimp [Y]
          ring
      _ ≤ ∑ a : α, P.pmf 0 a * (Real.exp (lam * Y a) *
            Real.exp (lam ^ 2 * (∑ i : Fin n, c i.succ ^ 2) / 8)) := by
          refine Finset.sum_le_sum fun a _ =>
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (hIH a) (le_of_lt (Real.exp_pos _)))
              (P.nonneg 0 a)
      _ = (∑ a : α, P.pmf 0 a * Real.exp (lam * Y a)) *
            Real.exp (lam ^ 2 * (∑ i : Fin n, c i.succ ^ 2) / 8) := by
          simp_rw [← mul_assoc, ← Finset.sum_mul]
      _ ≤ Real.exp (lam ^ 2 * (c 0) ^ 2 / 8) *
            Real.exp (lam ^ 2 * (∑ i : Fin n, c i.succ ^ 2) / 8) :=
          mul_le_mul_of_nonneg_right hstep0 (le_of_lt (Real.exp_pos _))
      _ = Real.exp (lam ^ 2 * (∑ i : Fin (n + 1), c i ^ 2) / 8) := by
          rw [← Real.exp_add, Fin.sum_univ_succ]
          congr 1
          ring

/-- **McDiarmid's MGF Bound** for functions with bounded coordinate differences. -/
lemma ProdProb.mcdiarmid_mgf {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    (P : ProdProb ι α) (f : (ι → α) → ℝ) (c : ι → ℝ)
    (hc : ∀ i, 0 ≤ c i)
    (hdiff : ∀ i ω a, |f (Function.update ω i a) - f ω| ≤ c i) (lam : ℝ) :
    P.expect (fun ω => Real.exp (lam * (f ω - P.expect f))) ≤
      Real.exp (lam ^ 2 * (∑ i : ι, c i ^ 2) / 8) := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let P_fin : ProdProb (Fin (Fintype.card ι)) α :=
    { pmf := fun k a => P.pmf (e k) a
      nonneg := fun k a => P.nonneg (e k) a
      sum_one := fun k => P.sum_one (e k) }
  let ePi : (Fin (Fintype.card ι) → α) ≃ (ι → α) :=
    Equiv.piCongrLeft' (fun _ => α) e
  have hwt : ∀ ω, P_fin.weight ω = P.weight (ePi ω) := by
    intro ω
    unfold ProdProb.weight
    rw [← Equiv.prod_comp e]
    refine Finset.prod_congr rfl fun k _ => ?_
    simp [P_fin, ePi]
  have hexp_tr : ∀ g : (ι → α) → ℝ, P_fin.expect (fun ω => g (ePi ω)) = P.expect g := by
    intro g
    classical
    unfold ProdProb.expect
    convert Fintype.sum_equiv ePi (fun ω => P_fin.weight ω * g (ePi ω))
      (fun ω => P.weight ω * g ω) fun ω => by rw [hwt]
  have hsum_c : ∑ k : Fin (Fintype.card ι), c (e k) ^ 2 = ∑ i : ι, c i ^ 2 :=
    Equiv.sum_comp e (fun i => c i ^ 2)
  have hdiff_fin : ∀ k ω a,
      |f (ePi (Function.update ω k a)) - f (ePi ω)| ≤ c (e k) := by
    intro k ω a
    have hupd : ePi (Function.update ω k a) = Function.update (ePi ω) (e k) a := by
      ext i
      by_cases hi : i = e k
      · subst hi; simp [ePi]
      · have hne : e.symm i ≠ k := fun h => hi (by rw [← h, e.apply_symm_apply])
        simp [ePi, Function.update, hi, hne]
    rw [hupd]
    exact hdiff (e k) (ePi ω) a
  have hfin := mcdiarmid_mgf_fin (Fintype.card ι) P_fin (fun ω => f (ePi ω)) (fun k => c (e k))
    (fun k => hc (e k)) hdiff_fin lam
  rw [hsum_c, hexp_tr f] at hfin
  rwa [hexp_tr (fun ω => Real.exp (lam * (f ω - P.expect f)))] at hfin

/-- **McDiarmid's Bounded Differences Inequality (upper tail)**. -/
theorem ProdProb.mcdiarmid_upper {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    (P : ProdProb ι α) (f : (ι → α) → ℝ) (c : ι → ℝ)
    (hc : ∀ i, 0 ≤ c i)
    (hdiff : ∀ i ω a, |f (Function.update ω i a) - f ω| ≤ c i)
    {t : ℝ} (ht : 0 ≤ t)
    (hV : 0 < ∑ i : ι, c i ^ 2) :
    P.prob (fun ω => P.expect f + t ≤ f ω) ≤
      Real.exp (-2 * t ^ 2 / ∑ i : ι, c i ^ 2) := by
  set V := ∑ i : ι, c i ^ 2
  set lam := 4 * t / V
  have hlam : 0 ≤ lam := div_nonneg (by linarith) (le_of_lt hV)
  have hprob_eq : P.prob (fun ω => P.expect f + t ≤ f ω) =
      P.prob (fun ω => t ≤ f ω - P.expect f) :=
    le_antisymm (P.prob_mono fun _ h => by linarith) (P.prob_mono fun _ h => by linarith)
  rw [hprob_eq]
  calc P.prob (fun ω => t ≤ f ω - P.expect f)
      ≤ Real.exp (-lam * t) * P.expect (fun ω => Real.exp (lam * (f ω - P.expect f))) :=
        P.chernoff_mgf_upper (fun ω => f ω - P.expect f) t hlam
    _ ≤ Real.exp (-lam * t) * Real.exp (lam ^ 2 * V / 8) :=
        mul_le_mul_of_nonneg_left (P.mcdiarmid_mgf f c hc hdiff lam) (le_of_lt (Real.exp_pos _))
    _ = Real.exp (-2 * t ^ 2 / V) := by
        rw [← Real.exp_add]
        congr 1
        have hVne : V ≠ 0 := ne_of_gt hV
        dsimp [lam]
        field_simp
        ring

/-- **McDiarmid's Bounded Differences Inequality (lower tail)**. -/
theorem ProdProb.mcdiarmid_lower {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    (P : ProdProb ι α) (f : (ι → α) → ℝ) (c : ι → ℝ)
    (hc : ∀ i, 0 ≤ c i)
    (hdiff : ∀ i ω a, |f (Function.update ω i a) - f ω| ≤ c i)
    {t : ℝ} (ht : 0 ≤ t)
    (hV : 0 < ∑ i : ι, c i ^ 2) :
    P.prob (fun ω => f ω ≤ P.expect f - t) ≤
      Real.exp (-2 * t ^ 2 / ∑ i : ι, c i ^ 2) := by
  have hdiff' : ∀ i ω a, |(-f (Function.update ω i a)) - (-f ω)| ≤ c i := by
    intro i ω a
    have : (-f (Function.update ω i a)) - (-f ω) = -(f (Function.update ω i a) - f ω) := by ring
    rw [this, abs_neg]
    exact hdiff i ω a
  have hup := P.mcdiarmid_upper (fun ω => -f ω) c hc hdiff' ht hV
  rw [P.expect_neg] at hup
  refine le_trans (P.prob_mono fun ω hω => ?_) hup
  linarith

/-- **McDiarmid's Bounded Differences Inequality (two-sided)**. -/
theorem ProdProb.mcdiarmid_two_sided {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    (P : ProdProb ι α) (f : (ι → α) → ℝ) (c : ι → ℝ)
    (hc : ∀ i, 0 ≤ c i)
    (hdiff : ∀ i ω a, |f (Function.update ω i a) - f ω| ≤ c i)
    {t : ℝ} (ht : 0 ≤ t)
    (hV : 0 < ∑ i : ι, c i ^ 2) :
    P.prob (fun ω => t ≤ |f ω - P.expect f|) ≤
      2 * Real.exp (-2 * t ^ 2 / ∑ i : ι, c i ^ 2) := by
  have hle : P.prob (fun ω => t ≤ |f ω - P.expect f|) ≤
      P.prob (fun ω => P.expect f + t ≤ f ω ∨ f ω ≤ P.expect f - t) := by
    refine P.prob_mono fun ω hω => ?_
    rcases le_abs.mp hω with h1 | h2
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  calc P.prob (fun ω => t ≤ |f ω - P.expect f|)
      ≤ P.prob (fun ω => P.expect f + t ≤ f ω) + P.prob (fun ω => f ω ≤ P.expect f - t) :=
        le_trans hle (P.prob_or_le _ _)
    _ ≤ Real.exp (-2 * t ^ 2 / ∑ i : ι, c i ^ 2) +
        Real.exp (-2 * t ^ 2 / ∑ i : ι, c i ^ 2) :=
        add_le_add (P.mcdiarmid_upper f c hc hdiff ht hV) (P.mcdiarmid_lower f c hc hdiff ht hV)
    _ = 2 * Real.exp (-2 * t ^ 2 / ∑ i : ι, c i ^ 2) := by ring

end Concentration

section CutDensityInheritance

private def vecDot {D : ℕ} (u v : Fin D → ℝ) : ℝ :=
  ∑ r : Fin D, u r * v r

private def vecNormSq {D : ℕ} (u : Fin D → ℝ) : ℝ :=
  ∑ r : Fin D, (u r) ^ 2

private noncomputable def vecNorm {D : ℕ} (u : Fin D → ℝ) : ℝ :=
  Real.sqrt (vecNormSq u)

private lemma vecNormSq_nonneg {D : ℕ} (u : Fin D → ℝ) : 0 ≤ vecNormSq u :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma vecNorm_nonneg {D : ℕ} (u : Fin D → ℝ) : 0 ≤ vecNorm u :=
  Real.sqrt_nonneg _

private lemma vecNorm_sq {D : ℕ} (u : Fin D → ℝ) : vecNorm u ^ 2 = vecNormSq u :=
  Real.sq_sqrt (vecNormSq_nonneg u)

private lemma vecDot_self {D : ℕ} (u : Fin D → ℝ) : vecDot u u = vecNormSq u :=
  Finset.sum_congr rfl fun _ _ => (sq _).symm

private lemma vecDot_comm {D : ℕ} (u v : Fin D → ℝ) : vecDot u v = vecDot v u :=
  Finset.sum_congr rfl fun _ _ => mul_comm _ _

private lemma vecDot_sub_left {D : ℕ} (u v w : Fin D → ℝ) :
    vecDot (u - v) w = vecDot u w - vecDot v w := by
  simp only [vecDot, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

private lemma vecDot_sub_right {D : ℕ} (u v w : Fin D → ℝ) :
    vecDot u (v - w) = vecDot u v - vecDot u w := by
  simp only [vecDot, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

private lemma vecDot_smul_left {D : ℕ} (c : ℝ) (u v : Fin D → ℝ) :
    vecDot (c • u) v = c * vecDot u v := by
  simp only [vecDot, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

private lemma vecNormSq_sub {D : ℕ} (u v : Fin D → ℝ) :
    vecNormSq (u - v) = vecNormSq u - 2 * vecDot u v + vecNormSq v := by
  simp only [vecNormSq, vecDot, Pi.sub_apply]
  have h : ∀ r : Fin D, (u r - v r) ^ 2 = (u r) ^ 2 - 2 * (u r * v r) + (v r) ^ 2 :=
    fun r => by ring
  simp_rw [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]

private lemma vecNormSq_add {D : ℕ} (u v : Fin D → ℝ) :
    vecNormSq (u + v) = vecNormSq u + 2 * vecDot u v + vecNormSq v := by
  simp only [vecNormSq, vecDot, Pi.add_apply]
  have h : ∀ r : Fin D, (u r + v r) ^ 2 = (u r) ^ 2 + 2 * (u r * v r) + (v r) ^ 2 :=
    fun r => by ring
  simp_rw [h, Finset.sum_add_distrib, Finset.mul_sum]

private lemma abs_vecDot_le {D : ℕ} (u v : Fin D → ℝ) :
    |vecDot u v| ≤ vecNorm u * vecNorm v := by
  have hcs : (vecDot u v) ^ 2 ≤ vecNormSq u * vecNormSq v :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v
  have hsq : |vecDot u v| ^ 2 ≤ (vecNorm u * vecNorm v) ^ 2 := by
    rw [sq_abs, mul_pow, vecNorm_sq, vecNorm_sq]
    exact hcs
  nlinarith [abs_nonneg (vecDot u v), mul_nonneg (vecNorm_nonneg u) (vecNorm_nonneg v)]

private lemma vecNorm_add_le {D : ℕ} (u v : Fin D → ℝ) :
    vecNorm (u + v) ≤ vecNorm u + vecNorm v := by
  have hdot : vecDot u v ≤ vecNorm u * vecNorm v :=
    le_trans (le_abs_self _) (abs_vecDot_le u v)
  have hsq : vecNorm (u + v) ^ 2 ≤ (vecNorm u + vecNorm v) ^ 2 := by
    rw [vecNorm_sq, vecNormSq_add, add_sq, vecNorm_sq, vecNorm_sq]
    linarith
  nlinarith [vecNorm_nonneg (u + v), vecNorm_nonneg u, vecNorm_nonneg v]

private lemma vecNorm_sub_le {D : ℕ} (u v : Fin D → ℝ) :
    vecNorm (u - v) ≤ vecNorm u + vecNorm v := by
  have hneg : vecNorm (-v) = vecNorm v := by
    simp only [vecNorm, vecNormSq, Pi.neg_apply, neg_sq]
  have hsub : u - v = u + (-v) := sub_eq_add_neg u v
  rw [hsub, ← hneg]
  exact vecNorm_add_le u (-v)

private lemma abs_coord_le_vecNorm {D : ℕ} (u : Fin D → ℝ) (r : Fin D) :
    |u r| ≤ vecNorm u := by
  have h1 : (u r) ^ 2 ≤ vecNormSq u :=
    Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ r)
  have hsq : |u r| ^ 2 ≤ vecNorm u ^ 2 := by rw [sq_abs, vecNorm_sq]; exact h1
  nlinarith [abs_nonneg (u r), vecNorm_nonneg u]

private lemma sum_abs_le_sqrt_mul_vecNorm {k : ℕ} (a : Fin k → ℝ) :
    ∑ j : Fin k, |a j| ≤ Real.sqrt (k : ℝ) * vecNorm a := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin k => (1 : ℝ))
    (fun j : Fin k => |a j|)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, sq_abs] at hcs
  have hsq : (∑ j : Fin k, |a j|) ^ 2 ≤ (Real.sqrt (k : ℝ) * vecNorm a) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg k), vecNorm_sq]
    exact hcs
  have hlhs : 0 ≤ ∑ j : Fin k, |a j| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hrhs : 0 ≤ Real.sqrt (k : ℝ) * vecNorm a :=
    mul_nonneg (Real.sqrt_nonneg _) (vecNorm_nonneg _)
  nlinarith

private lemma vecNormSq_sub_unit_proj_le {D : ℕ} {u w : Fin D → ℝ}
    (hu : vecNormSq u = 1) (hw : 1 < vecNorm w) :
    vecNormSq (u - (fun r => w r / vecNorm w)) ≤ vecNormSq (u - w) := by
  set nw := vecNorm w
  have hnw_pos : 0 < nw := by linarith
  have hnw_ne : nw ≠ 0 := ne_of_gt hnw_pos
  set w' : Fin D → ℝ := fun r => w r / nw
  have hw'_normSq : vecNormSq w' = 1 := by
    simp only [vecNormSq, w', div_pow, ← Finset.sum_div]
    change vecNormSq w / nw ^ 2 = 1
    rw [vecNorm_sq, div_self (ne_of_gt (by rw [← vecNorm_sq]; positivity))]
  have hw'_norm : vecNorm w' = 1 := by
    simp [vecNorm, hw'_normSq]
  have hu_norm : vecNorm u = 1 := by
    simp [vecNorm, hu]
  have hdot_le : vecDot u w' ≤ 1 := by
    calc vecDot u w' ≤ |vecDot u w'| := le_abs_self _
      _ ≤ vecNorm u * vecNorm w' := abs_vecDot_le u w'
      _ = 1 := by rw [hu_norm, hw'_norm, mul_one]
  have hdot_w : vecDot u w = nw * vecDot u w' := by
    simp only [vecDot, w', Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    field_simp
  rw [vecNormSq_sub, vecNormSq_sub, hu, hw'_normSq, ← vecNorm_sq w, hdot_w]
  nlinarith

/-- Frobenius squared norm of a matrix on a finite type. -/
private def frobSq {ι : Type*} [Fintype ι] (R : ι → ι → ℝ) : ℝ :=
  ∑ u : ι, ∑ v : ι, (R u v) ^ 2

private lemma frobSq_nonneg {ι : Type*} [Fintype ι] (R : ι → ι → ℝ) : 0 ≤ frobSq R :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma frieze_kannan_aux {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hN : 0 < Fintype.card ι) {ε : ℝ} (hε : 0 < ε) :
    ∀ (m : ℕ) (R : ι → ι → ℝ),
      frobSq R ≤ (Fintype.card ι : ℝ) ^ 2 →
      frobSq R ≤ (m : ℝ) * ε ^ 2 * (Fintype.card ι : ℝ) ^ 2 →
      ∃ (k : ℕ) (_ : k ≤ m) (c : Fin k → ℝ) (S T : Fin k → Finset ι),
        (∀ j, |c j| ≤ 1 / ε) ∧
        ∀ X Y : Finset ι,
          |∑ u ∈ X, ∑ v ∈ Y,
            (R u v - ∑ j : Fin k, c j * (if u ∈ S j then 1 else 0) * (if v ∈ T j then 1 else 0))| ≤
          ε * (Fintype.card ι : ℝ) ^ 2 := by
  set N : ℝ := (Fintype.card ι : ℝ)
  have hNpos : 0 < N := Nat.cast_pos.mpr hN
  intro m
  induction m with
  | zero =>
    intro R _ hRm
    have hR0 : frobSq R = 0 := le_antisymm (by simpa using hRm) (frobSq_nonneg R)
    refine ⟨0, le_rfl, Fin.elim0, Fin.elim0, Fin.elim0, fun j => j.elim0, fun X Y => ?_⟩
    have hzero : ∀ u v : ι, R u v = 0 := by
      intro u v
      have h1 : ∑ v' : ι, (R u v') ^ 2 = 0 := by
        have := Finset.sum_eq_zero_iff_of_nonneg (fun u' _ =>
          Finset.sum_nonneg fun v' _ => sq_nonneg (R u' v')) |>.mp hR0 u (Finset.mem_univ u)
        exact this
      have h2 : (R u v) ^ 2 = 0 :=
        Finset.sum_eq_zero_iff_of_nonneg (fun v' _ => sq_nonneg (R u v')) |>.mp h1 v
          (Finset.mem_univ v)
      exact sq_eq_zero_iff.mp h2
    simp only [Finset.univ_eq_empty, Finset.sum_empty, sub_zero, hzero, Finset.sum_const_zero,
      abs_zero]
    positivity
  | succ m ih =>
    intro R hRN hRm
    by_cases hgood : ∀ X Y : Finset ι, |∑ u ∈ X, ∑ v ∈ Y, R u v| ≤ ε * N ^ 2
    · refine ⟨0, Nat.zero_le _, Fin.elim0, Fin.elim0, Fin.elim0, fun j => j.elim0, fun X Y => ?_⟩
      simpa using hgood X Y
    · push Not at hgood
      rcases hgood with ⟨X, Y, hXY⟩
      have hX_ne : X.Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        subst hempty
        simp only [Finset.sum_empty, abs_zero] at hXY
        have : 0 < ε * N ^ 2 := by positivity
        linarith
      have hY_ne : Y.Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        subst hempty
        simp only [Finset.sum_empty, Finset.sum_const_zero, abs_zero] at hXY
        have : 0 < ε * N ^ 2 := by positivity
        linarith
      have hXY_pos : 0 < (X.card : ℝ) * (Y.card : ℝ) :=
        mul_pos (Nat.cast_pos.mpr hX_ne.card_pos) (Nat.cast_pos.mpr hY_ne.card_pos)
      have hXY_le : (X.card : ℝ) * (Y.card : ℝ) ≤ N ^ 2 := by
        have hx : (X.card : ℝ) ≤ N := Nat.cast_le.mpr (Finset.card_le_univ X)
        have hy : (Y.card : ℝ) ≤ N := Nat.cast_le.mpr (Finset.card_le_univ Y)
        nlinarith [Nat.cast_nonneg (α := ℝ) X.card, Nat.cast_nonneg (α := ℝ) Y.card]
      set sumXY : ℝ := ∑ u ∈ X, ∑ v ∈ Y, R u v
      set c₀ : ℝ := sumXY / ((X.card : ℝ) * (Y.card : ℝ))
      let R' : ι → ι → ℝ := fun u v =>
        R u v - c₀ * (if u ∈ X then 1 else 0) * (if v ∈ Y then 1 else 0)
      have hsumXY_eq : sumXY = c₀ * ((X.card : ℝ) * (Y.card : ℝ)) := by
        dsimp [c₀]; field_simp
      have hfrob_drop : frobSq R' = frobSq R - c₀ ^ 2 * ((X.card : ℝ) * (Y.card : ℝ)) := by
        have hdiff : frobSq R - frobSq R' =
            ∑ u : ι, ∑ v : ι,
              if u ∈ X ∧ v ∈ Y then 2 * c₀ * R u v - c₀ ^ 2 else 0 := by
          simp only [frobSq, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
          dsimp [R']
          by_cases hu : u ∈ X <;> by_cases hv : v ∈ Y
          · simp [hu, hv]; ring
          · simp [hu, hv]
          · simp [hu, hv]
          · simp [hu, hv]
        have hsum_ind : (∑ u : ι, ∑ v : ι,
              if u ∈ X ∧ v ∈ Y then 2 * c₀ * R u v - c₀ ^ 2 else 0) =
            2 * c₀ * sumXY - c₀ ^ 2 * ((X.card : ℝ) * (Y.card : ℝ)) := by
          have hstep : ∀ u : ι,
              (∑ v : ι, if u ∈ X ∧ v ∈ Y then 2 * c₀ * R u v - c₀ ^ 2 else 0) =
              if u ∈ X then ∑ v ∈ Y, (2 * c₀ * R u v - c₀ ^ 2) else 0 := by
            intro u
            by_cases hu : u ∈ X
            · simp only [hu, true_and, if_true]
              rw [← Finset.sum_filter]
              congr 1; ext v; simp
            · simp [hu]
          simp_rw [hstep, ← Finset.sum_filter]
          have hfilt : Finset.univ.filter (fun u : ι => u ∈ X) = X := by ext u; simp
          rw [hfilt]
          simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
          dsimp [sumXY]
          ring
        have hsub : frobSq R - frobSq R' = c₀ ^ 2 * ((X.card : ℝ) * (Y.card : ℝ)) := by
          rw [hdiff, hsum_ind, hsumXY_eq]; ring
        linarith
      have hc₀_drop : ε ^ 2 * N ^ 2 < c₀ ^ 2 * ((X.card : ℝ) * (Y.card : ℝ)) := by
        have habs : ε * N ^ 2 < |c₀| * ((X.card : ℝ) * (Y.card : ℝ)) := by
          rw [hsumXY_eq, abs_mul, abs_of_pos hXY_pos] at hXY
          exact hXY
        have hsq : (ε * N ^ 2) ^ 2 < (|c₀| * ((X.card : ℝ) * (Y.card : ℝ))) ^ 2 :=
          sq_lt_sq' (by nlinarith [abs_nonneg c₀, hXY_pos]) habs
        rw [mul_pow, mul_pow, sq_abs] at hsq
        have hmul : c₀ ^ 2 * ((X.card : ℝ) * (Y.card : ℝ)) ^ 2 ≤
            c₀ ^ 2 * ((X.card : ℝ) * (Y.card : ℝ)) * N ^ 2 := by
          have hnn : 0 ≤ c₀ ^ 2 * ((X.card : ℝ) * (Y.card : ℝ)) :=
            mul_nonneg (sq_nonneg c₀) (le_of_lt hXY_pos)
          nlinarith
        have hN2pos : 0 < N ^ 2 := by positivity
        nlinarith
      have hc₀_le : |c₀| ≤ 1 / ε := by
        have hprod_le : c₀ ^ 2 * ((X.card : ℝ) * (Y.card : ℝ)) ≤ N ^ 2 := by
          linarith [frobSq_nonneg R']
        have habs : ε * N ^ 2 < |c₀| * ((X.card : ℝ) * (Y.card : ℝ)) := by
          rw [hsumXY_eq, abs_mul, abs_of_pos hXY_pos] at hXY
          exact hXY
        have hmul : |c₀| * (ε * N ^ 2) ≤ N ^ 2 := by
          have h1 : |c₀| * (ε * N ^ 2) ≤ |c₀| * (|c₀| * ((X.card : ℝ) * (Y.card : ℝ))) :=
            mul_le_mul_of_nonneg_left (le_of_lt habs) (abs_nonneg c₀)
          have h2 : |c₀| * (|c₀| * ((X.card : ℝ) * (Y.card : ℝ))) =
              c₀ ^ 2 * ((X.card : ℝ) * (Y.card : ℝ)) := by
            rw [← mul_assoc, ← sq, sq_abs]
          linarith
        rw [le_div_iff₀ hε]
        have hN2pos : 0 < N ^ 2 := by positivity
        nlinarith
      have hR'N : frobSq R' ≤ N ^ 2 := by
        have hnn : 0 ≤ c₀ ^ 2 * ((X.card : ℝ) * (Y.card : ℝ)) :=
          mul_nonneg (sq_nonneg c₀) (le_of_lt hXY_pos)
        linarith
      have hR'm : frobSq R' ≤ (m : ℝ) * ε ^ 2 * N ^ 2 := by
        have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
        rw [hcast] at hRm
        linarith
      obtain ⟨k', hk'm, c', S', T', hc'le, hE'⟩ := ih R' hR'N hR'm
      refine ⟨k' + 1, Nat.succ_le_succ hk'm,
        (Fin.cons c₀ c' : Fin (k' + 1) → ℝ),
        (Fin.cons X S' : Fin (k' + 1) → Finset ι),
        (Fin.cons Y T' : Fin (k' + 1) → Finset ι), ?_, ?_⟩
      · intro j
        refine Fin.cases hc₀_le hc'le j
      · intro X' Y'
        have heq : ∀ u v : ι,
            R u v - ∑ j : Fin (k' + 1),
              (Fin.cons c₀ c' : Fin (k' + 1) → ℝ) j *
                (if u ∈ (Fin.cons X S' : Fin (k' + 1) → Finset ι) j then 1 else 0) *
                (if v ∈ (Fin.cons Y T' : Fin (k' + 1) → Finset ι) j then 1 else 0) =
            R' u v - ∑ j : Fin k',
              c' j * (if u ∈ S' j then 1 else 0) * (if v ∈ T' j then 1 else 0) := by
          intro u v
          rw [Fin.sum_univ_succ]
          simp only [Fin.cons_zero, Fin.cons_succ, R']
          ring
        simp_rw [heq]
        exact hE' X' Y'

private lemma frieze_kannan_padded {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hN : 0 < Fintype.card ι) {ε : ℝ} (hε : 0 < ε)
    (W : ι → ι → ℝ) (hW : ∀ u v, 0 ≤ W u v ∧ W u v ≤ 1) :
    let k_max : ℕ := Nat.ceil (1 / ε ^ 2)
    ∃ (c : Fin k_max → ℝ) (S T : Fin k_max → Finset ι),
      (∀ j, |c j| ≤ 1 / ε) ∧
      ∀ X Y : Finset ι,
        |∑ u ∈ X, ∑ v ∈ Y,
          (W u v - ∑ j : Fin k_max,
            c j * (if u ∈ S j then 1 else 0) * (if v ∈ T j then 1 else 0))| ≤
        ε * (Fintype.card ι : ℝ) ^ 2 := by
  intro k_max
  set N : ℝ := (Fintype.card ι : ℝ)
  have hWN : frobSq W ≤ N ^ 2 := by
    calc frobSq W = ∑ u : ι, ∑ v : ι, (W u v) ^ 2 := rfl
      _ ≤ ∑ _u : ι, ∑ _v : ι, (1 : ℝ) :=
          Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => by
            nlinarith [(hW u v).1, (hW u v).2]
      _ = N ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, sq, N]
  have hWk : frobSq W ≤ (k_max : ℝ) * ε ^ 2 * N ^ 2 := by
    have hceil : 1 / ε ^ 2 ≤ (k_max : ℝ) := Nat.le_ceil _
    have h1 : 1 ≤ (k_max : ℝ) * ε ^ 2 := by
      have hε2 : 0 < ε ^ 2 := by positivity
      rwa [div_le_iff₀ hε2] at hceil
    have hN2 : 0 ≤ N ^ 2 := sq_nonneg N
    nlinarith
  obtain ⟨k, hkle, c₀, S₀, T₀, hc₀, hE₀⟩ := frieze_kannan_aux hN hε k_max W hWN hWk
  let c : Fin k_max → ℝ := fun j => if h : j.1 < k then c₀ ⟨j.1, h⟩ else 0
  let S : Fin k_max → Finset ι := fun j => if h : j.1 < k then S₀ ⟨j.1, h⟩ else ∅
  let T : Fin k_max → Finset ι := fun j => if h : j.1 < k then T₀ ⟨j.1, h⟩ else ∅
  refine ⟨c, S, T, ?_, ?_⟩
  · intro j
    dsimp [c]
    split_ifs with hj
    · exact hc₀ ⟨j.1, hj⟩
    · simp only [abs_zero]; positivity
  · intro X Y
    have hsum_eq : ∀ u v : ι,
        ∑ j : Fin k_max, c j * (if u ∈ S j then 1 else 0) * (if v ∈ T j then 1 else 0) =
        ∑ j : Fin k, c₀ j * (if u ∈ S₀ j then 1 else 0) * (if v ∈ T₀ j then 1 else 0) := by
      intro u v
      have hsub : ∑ j : Fin k_max,
            c j * (if u ∈ S j then 1 else 0) * (if v ∈ T j then 1 else 0) =
          ∑ j ∈ Finset.univ.filter (fun j : Fin k_max => j.1 < k),
            c j * (if u ∈ S j then 1 else 0) * (if v ∈ T j then 1 else 0) := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        simp [c, hj]
      rw [hsub]
      symm
      refine Finset.sum_nbij (fun j : Fin k => (⟨j.1, lt_of_lt_of_le j.2 hkle⟩ : Fin k_max))
        (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩)
        (fun j₁ _ j₂ _ h => Fin.ext (by simpa using congrArg Fin.val h))
        ?_ ?_
      · intro j hj
        have hlt : j.1 < k := (Finset.mem_filter.mp hj).2
        exact ⟨⟨j.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
      · intro j _
        simp [c, S, T, j.2]
    simp_rw [hsum_eq]
    exact hE₀ X Y

private noncomputable def gridPt {D M : ℕ} (g : Fin D → Fin (M + 1)) : Fin D → ℝ :=
  fun r => -1 + 2 * ((g r : ℕ) : ℝ) / (M : ℝ)

private noncomputable def projGrid {D M : ℕ} (g : Fin D → Fin (M + 1)) : Fin D → ℝ :=
  if vecNorm (gridPt g) ≤ 1 then gridPt g else fun r => gridPt g r / vecNorm (gridPt g)

private lemma projGrid_norm_le_one {D M : ℕ} (g : Fin D → Fin (M + 1)) :
    vecNorm (projGrid g) ≤ 1 := by
  unfold projGrid
  split_ifs with h
  · exact h
  · push Not at h
    have hpos : 0 < vecNorm (gridPt g) := by linarith
    have hsq : vecNormSq (fun r => gridPt g r / vecNorm (gridPt g)) = 1 := by
      simp only [vecNormSq, div_pow, ← Finset.sum_div]
      change vecNormSq (gridPt g) / vecNorm (gridPt g) ^ 2 = 1
      rw [vecNorm_sq, div_self (ne_of_gt (by rw [← vecNorm_sq]; positivity))]
    rw [vecNorm, hsq, Real.sqrt_one]

private lemma exists_projGrid_approx {D M : ℕ} (hM : 0 < M) (u : Fin D → ℝ)
    (hu : vecNormSq u = 1) :
    ∃ g : Fin D → Fin (M + 1), vecNorm (u - projGrid g) ≤ Real.sqrt (D : ℝ) / (M : ℝ) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hu_bound : ∀ r : Fin D, -1 ≤ u r ∧ u r ≤ 1 := by
    intro r
    have h1 : |u r| ≤ vecNorm u := abs_coord_le_vecNorm u r
    have h2 : vecNorm u = 1 := by simp [vecNorm, hu]
    rw [h2] at h1
    exact abs_le.mp h1
  let mNat : Fin D → ℕ := fun r => Nat.floor (((u r + 1) / 2) * (M : ℝ) + 1 / 2)
  have hm_le : ∀ r : Fin D, mNat r ≤ M := by
    intro r
    have hy : ((u r + 1) / 2) * (M : ℝ) ≤ (M : ℝ) := by
      have : (u r + 1) / 2 ≤ 1 := by linarith [(hu_bound r).2]
      nlinarith
    have hlt : ((u r + 1) / 2) * (M : ℝ) + 1 / 2 < ((M + 1 : ℕ) : ℝ) := by
      push_cast; linarith
    have hltNat : mNat r < M + 1 := (Nat.floor_lt (by
      have : 0 ≤ (u r + 1) / 2 := by linarith [(hu_bound r).1]
      nlinarith)).mpr hlt
    omega
  let g : Fin D → Fin (M + 1) := fun r => ⟨mNat r, Nat.lt_succ_of_le (hm_le r)⟩
  refine ⟨g, ?_⟩
  have hcoord : ∀ r : Fin D, |u r - gridPt g r| ≤ 1 / (M : ℝ) := by
    intro r
    set y : ℝ := ((u r + 1) / 2) * (M : ℝ)
    have hy0 : 0 ≤ y := mul_nonneg (by linarith [(hu_bound r).1]) (le_of_lt hMpos)
    have hm1 : ((mNat r : ℕ) : ℝ) ≤ y + 1 / 2 :=
      Nat.floor_le (by dsimp [y] at hy0; linarith)
    have hm2 : y + 1 / 2 < ((mNat r : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one _
    have hdiff : |y - ((mNat r : ℕ) : ℝ)| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    have heq : u r - gridPt g r = (2 / (M : ℝ)) * (y - ((mNat r : ℕ) : ℝ)) := by
      dsimp [gridPt, g, y]
      field_simp
      ring
    rw [heq, abs_mul, abs_of_pos (div_pos (by norm_num) hMpos)]
    calc (2 / (M : ℝ)) * |y - ((mNat r : ℕ) : ℝ)|
        ≤ (2 / (M : ℝ)) * (1 / 2) := mul_le_mul_of_nonneg_left hdiff (by positivity)
      _ = 1 / (M : ℝ) := by ring
  have hnormSq_grid : vecNormSq (u - gridPt g) ≤ (D : ℝ) / (M : ℝ) ^ 2 := by
    calc vecNormSq (u - gridPt g)
        = ∑ r : Fin D, (u r - gridPt g r) ^ 2 := rfl
      _ ≤ ∑ _r : Fin D, (1 / (M : ℝ)) ^ 2 :=
          Finset.sum_le_sum fun r _ => by
            rw [← sq_abs]
            exact sq_le_sq' (by linarith [abs_nonneg (u r - gridPt g r), hcoord r]) (hcoord r)
      _ = (D : ℝ) / (M : ℝ) ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  have hnormSq_proj : vecNormSq (u - projGrid g) ≤ vecNormSq (u - gridPt g) := by
    unfold projGrid
    split_ifs with h
    · exact le_rfl
    · push Not at h
      exact vecNormSq_sub_unit_proj_le hu h
  have hsq : vecNorm (u - projGrid g) ^ 2 ≤ (Real.sqrt (D : ℝ) / (M : ℝ)) ^ 2 := by
    rw [vecNorm_sq, div_pow, Real.sq_sqrt (Nat.cast_nonneg D)]
    exact le_trans hnormSq_proj hnormSq_grid
  nlinarith [vecNorm_nonneg (u - projGrid g), div_nonneg (Real.sqrt_nonneg (D : ℝ)) (le_of_lt hMpos)]

private lemma exists_zonotope_proj {ι : Type*} [Fintype ι] {D : ℕ}
    (N : ℝ) (Φ : ι → (Fin D → ℝ)) (z : Fin D → ℝ) :
    let L : (ι → ℝ) → (Fin D → ℝ) := fun x r => (1 / N) * ∑ v : ι, x v * Φ v r
    ∃ x : ι → ℝ, (∀ v, 0 ≤ x v ∧ x v ≤ 1) ∧
      ∀ y : ι → ℝ, (∀ v, 0 ≤ y v ∧ y v ≤ 1) →
        vecDot (z - L x) (L y - L x) ≤ 0 := by
  intro L
  let K : Set (ι → ℝ) := Set.pi Set.univ (fun _ => Set.Icc (0 : ℝ) 1)
  have hK_compact : IsCompact K := isCompact_univ_pi fun _ => isCompact_Icc
  have hK_ne : K.Nonempty := ⟨fun _ => 0, fun _ _ => ⟨le_rfl, zero_le_one⟩⟩
  have hL_cont : Continuous L := by
    refine continuous_pi fun r => ?_
    refine continuous_const.mul (continuous_finsetSum _ fun v _ => ?_)
    exact (continuous_apply v).mul continuous_const
  have hobj_cont : Continuous (fun x : ι → ℝ => vecNormSq (z - L x)) := by
    refine continuous_finsetSum _ fun r _ => ?_
    exact (continuous_const.sub ((continuous_apply r).comp hL_cont)).pow 2
  obtain ⟨x, hxK, hxmin⟩ := hK_compact.exists_isMinOn hK_ne hobj_cont.continuousOn
  have hx : ∀ v, 0 ≤ x v ∧ x v ≤ 1 := fun v => hxK v (Set.mem_univ v)
  refine ⟨x, hx, ?_⟩
  intro y hy
  by_contra hpos
  push Not at hpos
  set a : ℝ := vecDot (z - L x) (L y - L x)
  set b : ℝ := vecNormSq (L y - L x)
  have hb0 : 0 ≤ b := vecNormSq_nonneg _
  set t : ℝ := min 1 (a / (b + 1))
  have ht0 : 0 < t := lt_min zero_lt_one (div_pos hpos (by linarith))
  have ht1 : t ≤ 1 := min_le_left _ _
  have ht_le : t ≤ a / (b + 1) := min_le_right _ _
  let x_t : ι → ℝ := fun v => (1 - t) * x v + t * y v
  have hxtK : x_t ∈ K := by
    intro v _
    constructor
    · nlinarith [(hx v).1, (hy v).1]
    · nlinarith [(hx v).2, (hy v).2]
  have hL_xt : L x_t = L x + t • (L y - L x) := by
    ext r
    simp only [L, x_t, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    have hsum : ∑ v : ι, ((1 - t) * x v + t * y v) * Φ v r =
        (1 - t) * (∑ v : ι, x v * Φ v r) + t * (∑ v : ι, y v * Φ v r) := by
      have : ∀ v : ι, ((1 - t) * x v + t * y v) * Φ v r =
          (1 - t) * (x v * Φ v r) + t * (y v * Φ v r) := fun v => by ring
      simp_rw [this, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hsum]
    ring
  have hsub_eq : z - L x_t = (z - L x) - t • (L y - L x) := by
    rw [hL_xt]; ext r; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hnorm_xt : vecNormSq (z - L x_t) =
      vecNormSq (z - L x) - 2 * t * a + t ^ 2 * b := by
    rw [hsub_eq, vecNormSq_sub]
    have h1 : vecDot (z - L x) (t • (L y - L x)) = t * a := by
      rw [vecDot_comm, vecDot_smul_left, vecDot_comm]
    have h2 : vecNormSq (t • (L y - L x)) = t ^ 2 * b := by
      simp only [vecNormSq, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum, b]
    rw [h1, h2]
    ring
  have hmin_le : vecNormSq (z - L x) ≤ vecNormSq (z - L x_t) := hxmin hxtK
  have ht_mul : t * (b + 1) ≤ a := (le_div_iff₀ (by linarith)).mp ht_le
  have htb : t * b < 2 * a := by nlinarith
  nlinarith

private lemma zonotope_dist_le_support {ι : Type*} [Fintype ι] {D : ℕ}
    {N p τ : ℝ} (hN : 0 < N) (hp : 0 < p) (hτ : 0 ≤ τ)
    (Φ : ι → (Fin D → ℝ))
    (S_B A_B : Finset ι) (hSA : S_B ⊆ A_B)
    (hsupp : ∀ u : Fin D → ℝ, vecNormSq u = 1 →
      (1 / (p * N)) * ∑ v ∈ A_B, max 0 (vecDot u (Φ v)) -
        (1 / N) * ∑ v : ι, max 0 (vecDot u (Φ v)) ≤ τ)
    (x : ι → ℝ)
    (hproj : ∀ y : ι → ℝ, (∀ v, 0 ≤ y v ∧ y v ≤ 1) →
      vecDot ((fun r => (1 / (p * N)) * ∑ v ∈ S_B, Φ v r) -
          (fun r => (1 / N) * ∑ v : ι, x v * Φ v r))
        ((fun r => (1 / N) * ∑ v : ι, y v * Φ v r) -
          (fun r => (1 / N) * ∑ v : ι, x v * Φ v r)) ≤ 0) :
    vecNorm ((fun r => (1 / (p * N)) * ∑ v ∈ S_B, Φ v r) -
      (fun r => (1 / N) * ∑ v : ι, x v * Φ v r)) ≤ τ := by
  set z : Fin D → ℝ := fun r => (1 / (p * N)) * ∑ v ∈ S_B, Φ v r
  set z_star : Fin D → ℝ := fun r => (1 / N) * ∑ v : ι, x v * Φ v r
  by_cases h0 : vecNorm (z - z_star) = 0
  · linarith
  · have hpos : 0 < vecNorm (z - z_star) :=
      lt_of_le_of_ne (vecNorm_nonneg _) (Ne.symm h0)
    set u : Fin D → ℝ := (1 / vecNorm (z - z_star)) • (z - z_star)
    have hu_sq : vecNormSq u = 1 := by
      simp only [vecNormSq, u, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
      change (1 / vecNorm (z - z_star)) ^ 2 * vecNormSq (z - z_star) = 1
      rw [← vecNorm_sq]
      field_simp
    have hnorm_eq : vecNorm (z - z_star) = vecDot u z - vecDot u z_star := by
      rw [← vecDot_sub_right]
      dsimp [u]
      rw [vecDot_smul_left, vecDot_self, ← vecNorm_sq]
      field_simp
    have hdot_z : vecDot u z ≤ (1 / (p * N)) * ∑ v ∈ A_B, max 0 (vecDot u (Φ v)) := by
      have hre : vecDot u z = (1 / (p * N)) * ∑ v ∈ S_B, vecDot u (Φ v) := by
        simp only [vecDot, z]
        calc ∑ r : Fin D, u r * ((1 / (p * N)) * ∑ v ∈ S_B, Φ v r)
            = (1 / (p * N)) * ∑ r : Fin D, ∑ v ∈ S_B, u r * Φ v r := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun r _ => ?_
              rw [← mul_assoc, mul_comm (u r), mul_assoc, Finset.mul_sum, Finset.mul_sum]
          _ = (1 / (p * N)) * ∑ v ∈ S_B, ∑ r : Fin D, u r * Φ v r := by
              rw [Finset.sum_comm]
      rw [hre]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      calc ∑ v ∈ S_B, vecDot u (Φ v)
          ≤ ∑ v ∈ S_B, max 0 (vecDot u (Φ v)) :=
            Finset.sum_le_sum fun v _ => le_max_right _ _
        _ ≤ ∑ v ∈ A_B, max 0 (vecDot u (Φ v)) :=
            Finset.sum_le_sum_of_subset_of_nonneg hSA fun _ _ _ => le_max_left _ _
    let y : ι → ℝ := fun v => if 0 ≤ vecDot u (Φ v) then 1 else 0
    have hy : ∀ v, 0 ≤ y v ∧ y v ≤ 1 := fun v => by
      dsimp [y]; split_ifs <;> norm_num
    set w : Fin D → ℝ := fun r => (1 / N) * ∑ v : ι, y v * Φ v r
    have hdot_w : vecDot u w = (1 / N) * ∑ v : ι, max 0 (vecDot u (Φ v)) := by
      simp only [vecDot, w]
      calc ∑ r : Fin D, u r * ((1 / N) * ∑ v : ι, y v * Φ v r)
          = (1 / N) * ∑ r : Fin D, ∑ v : ι, y v * (u r * Φ v r) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [← mul_assoc, mul_comm (u r), mul_assoc, Finset.mul_sum]
            congr 1
            refine Finset.sum_congr rfl fun v _ => by ring
        _ = (1 / N) * ∑ v : ι, y v * ∑ r : Fin D, u r * Φ v r := by
            rw [Finset.sum_comm]
            congr 1
            refine Finset.sum_congr rfl fun v _ => (Finset.mul_sum _ _ _).symm
        _ = (1 / N) * ∑ v : ι, max 0 (vecDot u (Φ v)) := by
            congr 1
            refine Finset.sum_congr rfl fun v _ => ?_
            change (if 0 ≤ vecDot u (Φ v) then (1 : ℝ) else 0) * vecDot u (Φ v) =
              max 0 (vecDot u (Φ v))
            split_ifs with h
            · rw [one_mul, max_eq_right h]
            · rw [zero_mul, max_eq_left (le_of_lt (not_le.mp h))]
    have hdot_le : vecDot u w ≤ vecDot u z_star := by
      have h1 : vecDot u (w - z_star) ≤ 0 := by
        dsimp [u]
        rw [vecDot_smul_left]
        exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (hproj y hy)
      rw [vecDot_sub_right] at h1
      linarith
    have hsup := hsupp u hu_sq
    linarith

open Classical in
private lemma cutDense_fractional_lower {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (B : Finset V) (d : ℝ) (hd : 0 ≤ d)
    (hcd : IsCutDense G B d) (x : B → ℝ) (hx : ∀ v, 0 ≤ x v ∧ x v ≤ 1) :
    d * ((∑ u : B, x u) * (∑ v : B, (1 - x v)) - (B.card : ℝ) / 4) ≤
      ∑ u : B, ∑ v : B, (if G.Adj u.1 v.1 then (1 : ℝ) else 0) * x u * (1 - x v) := by
  classical
  let Q := bernProb B x (fun v => (hx v).1) (fun v => (hx v).2)
  let Sη : (B → Bool) → Finset V := fun η =>
    B.filter (fun v => if h : v ∈ B then η ⟨v, h⟩ = true else false)
  have hpoint : ∀ η : B → Bool,
      d * ((Sη η).card : ℝ) * (((B \ Sη η).card : ℝ)) ≤
        (cutEdges G (Sη η) (B \ Sη η) : ℝ) :=
    fun η => hcd (Sη η) (Finset.filter_subset _ B)
  have hexp_le : Q.expect (fun η => d * ((Sη η).card : ℝ) * (((B \ Sη η).card : ℝ))) ≤
      Q.expect (fun η => (cutEdges G (Sη η) (B \ Sη η) : ℝ)) :=
    Q.expect_mono hpoint
  have hS_card : ∀ η : B → Bool, ((Sη η).card : ℝ) =
      ∑ u : B, if η u = true then (1 : ℝ) else 0 := by
    intro η
    have hbij : (Sη η).card = (Finset.univ.filter (fun u : B => η u = true)).card := by
      refine Finset.card_bij (fun v hv => ⟨v, (Finset.mem_filter.mp hv).1⟩) ?_ ?_ ?_
      · intro v hv
        have h1 := Finset.mem_filter.mp hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        simpa [h1.1] using h1.2
      · intro v₁ _ v₂ _ h; exact congrArg Subtype.val h
      · intro u hu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
        exact ⟨u.1, Finset.mem_filter.mpr ⟨u.2, by simp [u.2, hu]⟩, rfl⟩
    rw [hbij, Finset.card_filter]
    push_cast
    rfl
  have hT_card : ∀ η : B → Bool, ((B \ Sη η).card : ℝ) =
      ∑ v : B, if η v = false then (1 : ℝ) else 0 := by
    intro η
    have hbij : (B \ Sη η).card = (Finset.univ.filter (fun v : B => η v = false)).card := by
      refine Finset.card_bij (fun v hv => ⟨v, (Finset.mem_sdiff.mp hv).1⟩) ?_ ?_ ?_
      · intro v hv
        have h1 := Finset.mem_sdiff.mp hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hnot : ¬ (η ⟨v, h1.1⟩ = true) := by
          intro ht
          exact h1.2 (Finset.mem_filter.mpr ⟨h1.1, by simp [h1.1, ht]⟩)
        cases hb : η ⟨v, h1.1⟩ with
        | false => rfl
        | true => exact (hnot hb).elim
      · intro v₁ _ v₂ _ h; exact congrArg Subtype.val h
      · intro v hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
        refine ⟨v.1, Finset.mem_sdiff.mpr ⟨v.2, ?_⟩, rfl⟩
        intro hmem
        have h2 := (Finset.mem_filter.mp hmem).2
        simp [v.2, hv] at h2
    rw [hbij, Finset.card_filter]
    push_cast
    rfl
  have hcut_eq : ∀ η : B → Bool,
      (cutEdges G (Sη η) (B \ Sη η) : ℝ) =
        ∑ u : B, ∑ v : B, (if G.Adj u.1 v.1 then (1 : ℝ) else 0) *
          ((if η u = true then (1 : ℝ) else 0) * (if η v = false then (1 : ℝ) else 0)) := by
    intro η
    rw [cutEdges_eq_card_filter]
    have hbij : ((Sη η ×ˢ (B \ Sη η)).filter (fun p => G.Adj p.1 p.2)).card =
        ((Finset.univ ×ˢ Finset.univ : Finset (B × B)).filter
          (fun p => G.Adj p.1.1 p.2.1 ∧ η p.1 = true ∧ η p.2 = false)).card := by
      refine Finset.card_bij
        (fun p hp =>
          let h1 := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
          (⟨p.1, (Finset.mem_filter.mp h1.1).1⟩, ⟨p.2, (Finset.mem_sdiff.mp h1.2).1⟩))
        ?_ ?_ ?_
      · intro p hp
        have h1 := Finset.mem_filter.mp hp
        have h2 := Finset.mem_product.mp h1.1
        have hp1 := Finset.mem_filter.mp h2.1
        have hp2 := Finset.mem_sdiff.mp h2.2
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_self, true_and]
        refine ⟨h1.2, ?_, ?_⟩
        · simpa [hp1.1] using hp1.2
        · cases hb : η ⟨p.2, hp2.1⟩ with
          | false => rfl
          | true =>
            exfalso
            exact hp2.2 (Finset.mem_filter.mpr ⟨hp2.1, by simp [hp2.1, hb]⟩)
      · intro p _ q _ h
        exact Prod.ext (congrArg (fun z => z.1.1) h) (congrArg (fun z => z.2.1) h)
      · intro q hq
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_self, true_and] at hq
        refine ⟨(q.1.1, q.2.1), ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff, Sη]
        refine ⟨⟨⟨q.1.2, by simp [q.1.2, hq.2.1]⟩, ⟨q.2.2, ?_⟩⟩, hq.1⟩
        intro hmem
        simp [q.2.2, hq.2.2] at hmem
    rw [hbij, Finset.card_filter, Finset.sum_product]
    push_cast
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    by_cases hadj : G.Adj u.1 v.1 <;> by_cases hu : η u = true <;> by_cases hv : η v = false <;>
      simp [hadj, hu, hv]
  have hpair_exp : ∀ u v : B,
      Q.expect (fun η => (if η u = true then (1 : ℝ) else 0) *
        (if η v = false then (1 : ℝ) else 0)) =
      if u = v then 0 else x u * (1 - x v) := by
    intro u v
    by_cases huv : u = v
    · subst huv
      have h0 : ∀ η : B → Bool, (if η u = true then (1 : ℝ) else 0) *
          (if η u = false then (1 : ℝ) else 0) = 0 := fun η => by
        cases η u <;> simp
      simp_rw [h0]
      simp [Q.expect_const]
    · rw [if_neg huv, Q.expect_coord_pair huv (fun b => if b = true then (1 : ℝ) else 0)
        (fun b => if b = false then (1 : ℝ) else 0)]
      simp [Q, bernProb]
  have hrhs_eq : Q.expect (fun η => (cutEdges G (Sη η) (B \ Sη η) : ℝ)) =
      ∑ u : B, ∑ v : B, (if G.Adj u.1 v.1 then (1 : ℝ) else 0) * x u * (1 - x v) := by
    simp_rw [hcut_eq, Q.expect_sum, Q.expect_const_mul, hpair_exp]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    by_cases huv : u = v
    · subst huv; simp
    · simp [huv]
  have hlhs_eq : Q.expect (fun η => d * ((Sη η).card : ℝ) * (((B \ Sη η).card : ℝ))) =
      d * ((∑ u : B, x u) * (∑ v : B, (1 - x v)) - ∑ u : B, x u * (1 - x u)) := by
    have hprod : ∀ η : B → Bool,
        d * ((Sη η).card : ℝ) * (((B \ Sη η).card : ℝ)) =
        d * ∑ u : B, ∑ v : B,
          (if η u = true then (1 : ℝ) else 0) * (if η v = false then (1 : ℝ) else 0) := by
      intro η
      rw [hS_card η, hT_card η, mul_assoc, Finset.sum_mul_sum]
    simp_rw [hprod, Q.expect_const_mul, Q.expect_sum, hpair_exp]
    congr 1
    have hsplit : ∑ u : B, ∑ v : B, (if u = v then (0 : ℝ) else x u * (1 - x v)) =
        (∑ u : B, ∑ v : B, x u * (1 - x v)) - ∑ u : B, x u * (1 - x u) := by
      have : ∀ u : B, ∑ v : B, (if u = v then (0 : ℝ) else x u * (1 - x v)) =
          (∑ v : B, x u * (1 - x v)) - x u * (1 - x u) := by
        intro u
        have hadd : (∑ v : B, (if u = v then (0 : ℝ) else x u * (1 - x v))) +
            (∑ v : B, (if u = v then x u * (1 - x v) else 0)) =
            ∑ v : B, x u * (1 - x v) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun v _ => by split_ifs <;> ring
        have hdiag : ∑ v : B, (if u = v then x u * (1 - x v) else 0) = x u * (1 - x u) := by
          rw [Finset.sum_ite_eq]
          simp
        linarith
      simp_rw [this, Finset.sum_sub_distrib]
    rw [hsplit, Finset.sum_mul_sum]
  have hdiag_le : ∑ u : B, x u * (1 - x u) ≤ (B.card : ℝ) / 4 := by
    calc ∑ u : B, x u * (1 - x u)
        ≤ ∑ _u : B, (1 / 4 : ℝ) :=
          Finset.sum_le_sum fun u _ => by nlinarith [sq_nonneg (x u - 1 / 2)]
      _ = (B.card : ℝ) / 4 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
          ring
  rw [hrhs_eq, hlhs_eq] at hexp_le
  have hmono : d * ((∑ u : B, x u) * (∑ v : B, (1 - x v)) - (B.card : ℝ) / 4) ≤
      d * ((∑ u : B, x u) * (∑ v : B, (1 - x v)) - ∑ u : B, x u * (1 - x u)) :=
    mul_le_mul_of_nonneg_left (by linarith) hd
  exact le_trans hmono hexp_le

private lemma bilinear_error_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (E : ι → ι → ℝ) {C : ℝ}
    (hE : ∀ X Y : Finset ι, |∑ u ∈ X, ∑ v ∈ Y, E u v| ≤ C)
    (x y : ι → ℝ) (hx : ∀ v, 0 ≤ x v ∧ x v ≤ 1) (hy : ∀ v, 0 ≤ y v ∧ y v ≤ 1) :
    |∑ u : ι, ∑ v : ι, E u v * x u * y v| ≤ C := by
  let Q₁ := bernProb ι x (fun v => (hx v).1) (fun v => (hx v).2)
  let Q₂ := bernProb ι y (fun v => (hy v).1) (fun v => (hy v).2)
  let Q := Q₁.prod Q₂
  let Z : (ι → Bool) × (ι → Bool) → ℝ := fun ω =>
    ∑ u : ι, ∑ v : ι, E u v * (if ω.1 u = true then (1 : ℝ) else 0) *
      (if ω.2 v = true then (1 : ℝ) else 0)
  have hEZ : Q.expect Z = ∑ u : ι, ∑ v : ι, E u v * x u * y v := by
    have hZ : Z = fun ω => ∑ u : ι, ∑ v : ι,
        E u v * ((if ω.1 u = true then (1 : ℝ) else 0) *
          (if ω.2 v = true then (1 : ℝ) else 0)) := by
      ext ω; simp only [Z, mul_assoc]
    rw [hZ]
    simp_rw [Q.expect_sum, Q.expect_const_mul]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    rw [Q.expect_mul (fun ω₁ => if ω₁ u = true then (1 : ℝ) else 0)
      (fun ω₂ => if ω₂ v = true then (1 : ℝ) else 0)]
    dsimp [Q, ProdProb.prod, Q₁, Q₂]
    rw [bernProb_expect_bool, bernProb_expect_bool, mul_assoc]
  have hZ_le : ∀ ω, |Z ω| ≤ C := by
    intro ω
    let X : Finset ι := Finset.univ.filter (fun u => ω.1 u = true)
    let Y : Finset ι := Finset.univ.filter (fun v => ω.2 v = true)
    have hEq : Z ω = ∑ u ∈ X, ∑ v ∈ Y, E u v := by
      dsimp [Z, X, Y]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_filter]
      by_cases hu : ω.1 u = true
      · simp only [hu, if_true, mul_one]
        refine Finset.sum_congr rfl fun v _ => by by_cases hv : ω.2 v = true <;> simp [hv]
      · simp [hu, mul_zero, Finset.sum_const_zero]
    rw [hEq]
    exact hE X Y
  calc |∑ u : ι, ∑ v : ι, E u v * x u * y v|
      = |Q.expect Z| := by rw [hEZ]
    _ ≤ Q.expect (fun ω => |Z ω|) := Q.abs_expect_le Z
    _ ≤ Q.expect (fun _ => C) := Q.expect_mono hZ_le
    _ = C := Q.expect_const C

/-- Helper bounding the failure probabilities of the grid support-function event and the
center concentration event in `prob_cut_density_inheritance`. -/
private lemma cutDense_prob_grid_center {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hι : 0 < Fintype.card ι) {p τ : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) (hτ : 0 < τ)
    {D M : ℕ} (hD : 0 < D) (Φ : ι → Fin D → ℝ) (hΦ01 : ∀ v r, 0 ≤ Φ v r ∧ Φ v r ≤ 1) :
    let P := bernProb ι (fun _ => p) (fun _ => le_of_lt hp) (fun _ => hp1)
    let N : ℝ := (Fintype.card ι : ℝ)
    let h_A : (ι → Bool) → (Fin D → ℝ) → ℝ := fun ω u =>
      (1 / (p * N)) * ∑ v : ι, (if ω v = true then (1 : ℝ) else 0) * max 0 (vecDot u (Φ v))
    let h_B : (Fin D → ℝ) → ℝ := fun u => (1 / N) * ∑ v : ι, max 0 (vecDot u (Φ v))
    let z_A : (ι → Bool) → (Fin D → ℝ) := fun ω r =>
      (1 / (p * N)) * ∑ v : ι, (if ω v = true then (1 : ℝ) else 0) * Φ v r
    let z_B : Fin D → ℝ := fun r => (1 / N) * ∑ v : ι, Φ v r
    P.prob (fun ω => ∃ g : Fin D → Fin (M + 1), τ / 2 ≤ |h_A ω (projGrid g) - h_B (projGrid g)|) +
    P.prob (fun ω => ∃ r : Fin D, τ / Real.sqrt (D : ℝ) ≤ |z_A ω r - z_B r|) ≤
      ((M + 1 : ℝ) ^ D + (D : ℝ)) * 2 * Real.exp (-p ^ 2 * τ ^ 2 * N / (2 * (D : ℝ))) := by
  intro P N h_A h_B z_A z_B
  have hNpos : 0 < N := Nat.cast_pos.mpr hι
  have hDposR : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hΦ_norm : ∀ v : ι, vecNorm (Φ v) ≤ Real.sqrt (D : ℝ) := by
    intro v
    apply Real.sqrt_le_sqrt
    calc vecNormSq (Φ v) = ∑ r : Fin D, (Φ v r) ^ 2 := rfl
      _ ≤ ∑ _r : Fin D, (1 : ℝ) :=
          Finset.sum_le_sum fun r _ => by nlinarith [(hΦ01 v r).1, (hΦ01 v r).2]
      _ = (D : ℝ) := by simp
  have hprob_grid :
      P.prob (fun ω => ∃ g : Fin D → Fin (M + 1), τ / 2 ≤ |h_A ω (projGrid g) - h_B (projGrid g)|) ≤
      ((M + 1 : ℝ) ^ D) * (2 * Real.exp (-p ^ 2 * τ ^ 2 * N / (2 * (D : ℝ)))) := by
    have h1 : P.prob (fun ω => ∃ g : Fin D → Fin (M + 1),
          τ / 2 ≤ |h_A ω (projGrid g) - h_B (projGrid g)|) ≤
        ∑ g ∈ (Finset.univ : Finset (Fin D → Fin (M + 1))),
          P.prob (fun ω => τ / 2 ≤ |h_A ω (projGrid g) - h_B (projGrid g)|) :=
      le_trans (P.prob_mono fun ω ⟨g, hg⟩ => ⟨g, Finset.mem_univ g, hg⟩)
        (P.prob_exists_finset_le Finset.univ _)
    have h2 : ∀ g : Fin D → Fin (M + 1),
        P.prob (fun ω => τ / 2 ≤ |h_A ω (projGrid g) - h_B (projGrid g)|) ≤
        2 * Real.exp (-p ^ 2 * τ ^ 2 * N / (2 * (D : ℝ))) := by
      intro g
      set u' := projGrid g
      have hu'_norm : vecNorm u' ≤ 1 := projGrid_norm_le_one g
      let Xg : ι → Bool → ℝ := fun v b =>
        (1 / (p * N)) * (if b = true then (1 : ℝ) else 0) * max 0 (vecDot u' (Φ v))
      let bnd : ι → ℝ := fun _ => Real.sqrt (D : ℝ) / (p * N)
      have hXg_bnd : ∀ v b, (0 : ℝ) ≤ Xg v b ∧ Xg v b ≤ bnd v := by
        intro v b
        dsimp [Xg, bnd]
        have hmax0 : 0 ≤ max 0 (vecDot u' (Φ v)) := le_max_left _ _
        have hmax_le : max 0 (vecDot u' (Φ v)) ≤ Real.sqrt (D : ℝ) := by
          refine max_le (Real.sqrt_nonneg _) ?_
          calc vecDot u' (Φ v) ≤ |vecDot u' (Φ v)| := le_abs_self _
            _ ≤ vecNorm u' * vecNorm (Φ v) := abs_vecDot_le u' (Φ v)
            _ ≤ 1 * Real.sqrt (D : ℝ) :=
                mul_le_mul hu'_norm (hΦ_norm v) (vecNorm_nonneg _) zero_le_one
            _ = Real.sqrt (D : ℝ) := one_mul _
        constructor
        · cases b
          · simp
          · simp only [↓reduceIte, mul_one]
            exact mul_nonneg (by positivity) hmax0
        · cases b
          · simp only [Bool.false_eq_true, ↓reduceIte, mul_zero, zero_mul]
            positivity
          · simp only [↓reduceIte, mul_one]
            calc (1 / (p * N)) * max 0 (vecDot u' (Φ v))
                ≤ (1 / (p * N)) * Real.sqrt (D : ℝ) :=
                  mul_le_mul_of_nonneg_left hmax_le (by positivity)
              _ = Real.sqrt (D : ℝ) / (p * N) := by ring
      have hsum_Xg : ∀ ω : ι → Bool, ∑ v : ι, Xg v (ω v) = h_A ω u' := by
        intro ω; simp only [Xg, h_A, Finset.mul_sum, mul_assoc]
      have hμ_Xg : ∑ v : ι, ∑ b : Bool, P.pmf v b * Xg v b = h_B u' := by
        have hinner : ∀ v : ι, ∑ b : Bool, P.pmf v b * Xg v b =
            (1 / N) * max 0 (vecDot u' (Φ v)) := by
          intro v
          simp only [P, bernProb, Xg, Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true,
            mul_zero, zero_mul, add_zero, mul_one]
          have hpne : p ≠ 0 := ne_of_gt hp
          have hNne : N ≠ 0 := ne_of_gt hNpos
          field_simp
        simp_rw [hinner, ← Finset.mul_sum]; rfl
      have hV_Xg : ∑ v : ι, (bnd v - 0) ^ 2 = (D : ℝ) / (p ^ 2 * N) := by
        simp only [bnd, sub_zero, div_pow, Real.sq_sqrt (Nat.cast_nonneg D), Finset.sum_const,
          Finset.card_univ, nsmul_eq_mul]
        have hNne : N ≠ 0 := ne_of_gt hNpos
        have hpne : p ≠ 0 := ne_of_gt hp
        change N * ((D : ℝ) / (p * N) ^ 2) = (D : ℝ) / (p ^ 2 * N)
        field_simp
      have hV_pos : 0 < ∑ v : ι, (bnd v - 0) ^ 2 := by rw [hV_Xg]; positivity
      have hhoeff := P.hoeffding_two_sided Xg (fun _ => 0) bnd hXg_bnd (t := τ / 2)
        (by linarith) hV_pos
      simp_rw [hsum_Xg, hμ_Xg, hV_Xg] at hhoeff
      convert hhoeff using 2
      have hDne : (D : ℝ) ≠ 0 := ne_of_gt hDposR
      have hpne : p ≠ 0 := ne_of_gt hp
      have hNne : N ≠ 0 := ne_of_gt hNpos
      field_simp
    calc P.prob (fun ω => ∃ g : Fin D → Fin (M + 1), τ / 2 ≤ |h_A ω (projGrid g) - h_B (projGrid g)|)
        ≤ ∑ _g ∈ (Finset.univ : Finset (Fin D → Fin (M + 1))),
            (2 * Real.exp (-p ^ 2 * τ ^ 2 * N / (2 * (D : ℝ)))) :=
          le_trans h1 (Finset.sum_le_sum fun g _ => h2 g)
      _ = ((M + 1 : ℝ) ^ D) * (2 * Real.exp (-p ^ 2 * τ ^ 2 * N / (2 * (D : ℝ)))) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
            nsmul_eq_mul]
          push_cast
          ring
  have hprob_center :
      P.prob (fun ω => ∃ r : Fin D, τ / Real.sqrt (D : ℝ) ≤ |z_A ω r - z_B r|) ≤
      (D : ℝ) * (2 * Real.exp (-p ^ 2 * τ ^ 2 * N / (2 * (D : ℝ)))) := by
    have h1 : P.prob (fun ω => ∃ r : Fin D, τ / Real.sqrt (D : ℝ) ≤ |z_A ω r - z_B r|) ≤
        ∑ r ∈ (Finset.univ : Finset (Fin D)),
          P.prob (fun ω => τ / Real.sqrt (D : ℝ) ≤ |z_A ω r - z_B r|) :=
      le_trans (P.prob_mono fun ω ⟨r, hr⟩ => ⟨r, Finset.mem_univ r, hr⟩)
        (P.prob_exists_finset_le Finset.univ _)
    have h2 : ∀ r : Fin D,
        P.prob (fun ω => τ / Real.sqrt (D : ℝ) ≤ |z_A ω r - z_B r|) ≤
        2 * Real.exp (-p ^ 2 * τ ^ 2 * N / (2 * (D : ℝ))) := by
      intro r
      let Xr : ι → Bool → ℝ := fun v b =>
        (1 / (p * N)) * (if b = true then (1 : ℝ) else 0) * Φ v r
      let bnd : ι → ℝ := fun _ => 1 / (p * N)
      have hXr_bnd : ∀ v b, (0 : ℝ) ≤ Xr v b ∧ Xr v b ≤ bnd v := by
        intro v b
        dsimp [Xr, bnd]
        constructor
        · cases b
          · simp
          · simp only [↓reduceIte, mul_one]
            exact mul_nonneg (by positivity) (hΦ01 v r).1
        · cases b
          · simp only [Bool.false_eq_true, ↓reduceIte, mul_zero, zero_mul]; positivity
          · simp only [↓reduceIte, mul_one]
            calc (1 / (p * N)) * Φ v r ≤ (1 / (p * N)) * 1 :=
                  mul_le_mul_of_nonneg_left (hΦ01 v r).2 (by positivity)
              _ = 1 / (p * N) := mul_one _
      have hsum_Xr : ∀ ω : ι → Bool, ∑ v : ι, Xr v (ω v) = z_A ω r := by
        intro ω; simp only [Xr, z_A, Finset.mul_sum, mul_assoc]
      have hμ_Xr : ∑ v : ι, ∑ b : Bool, P.pmf v b * Xr v b = z_B r := by
        have hinner : ∀ v : ι, ∑ b : Bool, P.pmf v b * Xr v b = (1 / N) * Φ v r := by
          intro v
          simp only [P, bernProb, Xr, Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true,
            mul_zero, zero_mul, add_zero, mul_one]
          have hpne : p ≠ 0 := ne_of_gt hp
          have hNne : N ≠ 0 := ne_of_gt hNpos
          field_simp
        simp_rw [hinner, ← Finset.mul_sum]; rfl
      have hV_Xr : ∑ v : ι, (bnd v - 0) ^ 2 = 1 / (p ^ 2 * N) := by
        simp only [bnd, sub_zero, div_pow, one_pow, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul]
        have hpne : p ≠ 0 := ne_of_gt hp
        have hNne : N ≠ 0 := ne_of_gt hNpos
        change N * (1 / (p * N) ^ 2) = 1 / (p ^ 2 * N)
        field_simp
      have hV_pos : 0 < ∑ v : ι, (bnd v - 0) ^ 2 := by rw [hV_Xr]; positivity
      have hhoeff := P.hoeffding_two_sided Xr (fun _ => 0) bnd hXr_bnd
        (t := τ / Real.sqrt (D : ℝ)) (by positivity) hV_pos
      simp_rw [hsum_Xr, hμ_Xr, hV_Xr] at hhoeff
      calc P.prob (fun ω => τ / Real.sqrt (D : ℝ) ≤ |z_A ω r - z_B r|)
          ≤ 2 * Real.exp (-2 * (τ / Real.sqrt (D : ℝ)) ^ 2 / (1 / (p ^ 2 * N))) := hhoeff
        _ ≤ 2 * Real.exp (-p ^ 2 * τ ^ 2 * N / (2 * (D : ℝ))) := by
            refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
            rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg D)]
            have hDne : (D : ℝ) ≠ 0 := ne_of_gt hDposR
            have hpne : p ≠ 0 := ne_of_gt hp
            have hNne : N ≠ 0 := ne_of_gt hNpos
            have heq : -2 * (τ ^ 2 / (D : ℝ)) / (1 / (p ^ 2 * N)) =
                -2 * (p ^ 2 * τ ^ 2 * N / (D : ℝ)) := by field_simp
            have heq2 : -p ^ 2 * τ ^ 2 * N / (2 * (D : ℝ)) =
                -(1 / 2) * (p ^ 2 * τ ^ 2 * N / (D : ℝ)) := by ring
            rw [heq, heq2]
            have hnn : 0 ≤ p ^ 2 * τ ^ 2 * N / (D : ℝ) := by positivity
            linarith
    calc P.prob (fun ω => ∃ r : Fin D, τ / Real.sqrt (D : ℝ) ≤ |z_A ω r - z_B r|)
        ≤ ∑ _r ∈ (Finset.univ : Finset (Fin D)),
            (2 * Real.exp (-p ^ 2 * τ ^ 2 * N / (2 * (D : ℝ)))) :=
          le_trans h1 (Finset.sum_le_sum fun r _ => h2 r)
      _ = (D : ℝ) * (2 * Real.exp (-p ^ 2 * τ ^ 2 * N / (2 * (D : ℝ)))) := by
          simp
  linarith

/-- Helper bounding the failure probabilities of the minimum-degree and subset-size events
in `prob_cut_density_inheritance`. -/
private lemma cutDense_prob_deg_size {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (B : Finset V) {d p : ℝ}
    (hp : 0 < p) (hp1 : p ≤ 1) (hcd : IsCutDense G B d) :
    let P := bernProb B (fun _ => p) (fun _ => le_of_lt hp) (fun _ => hp1)
    let N : ℝ := (B.card : ℝ)
    let Aset : (B → Bool) → Finset V := fun ω =>
      B.filter (fun v => if h : v ∈ B then ω ⟨v, h⟩ = true else false)
    P.prob (fun ω =>
      open Classical in
      ∃ v ∈ B, ((G.neighborFinset v ∩ Aset ω).card : ℝ) < (3 / 4) * p * d * (N - 1)) ≤
      N * Real.exp (-p * d * (N - 1) / 32) ∧
    P.prob (fun ω =>
      ((Aset ω).card : ℝ) < (3 / 4) * p * N ∨ (5 / 4) * p * N < ((Aset ω).card : ℝ)) ≤
      2 * Real.exp (-p * N / 48) := by
  classical
  intro P N Aset
  have hA_card : ∀ ω : B → Bool, ((Aset ω).card : ℝ) =
      ∑ v : B, if ω v = true then (1 : ℝ) else 0 := by
    intro ω
    have hbij : (Aset ω).card = (Finset.univ.filter (fun v : B => ω v = true)).card := by
      refine Finset.card_bij (fun v hv => ⟨v, (Finset.mem_filter.mp hv).1⟩) ?_ ?_ ?_
      · intro v hv
        have h1 := Finset.mem_filter.mp hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        simpa [h1.1] using h1.2
      · intro v₁ _ v₂ _ h; exact congrArg Subtype.val h
      · intro u hu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
        exact ⟨u.1, Finset.mem_filter.mpr ⟨u.2, by simp [u.2, hu]⟩, rfl⟩
    rw [hbij, Finset.card_filter]
    push_cast
    rfl
  constructor
  · calc P.prob (fun ω => ∃ v ∈ B,
            ((G.neighborFinset v ∩ Aset ω).card : ℝ) < (3 / 4) * p * d * (N - 1))
        ≤ ∑ v ∈ B, P.prob (fun ω =>
            ((G.neighborFinset v ∩ Aset ω).card : ℝ) < (3 / 4) * p * d * (N - 1)) :=
          P.prob_exists_finset_le B _
      _ ≤ ∑ _v ∈ B, Real.exp (-p * d * (N - 1) / 32) := by
          refine Finset.sum_le_sum fun v hv => ?_
          let Xv : B → Bool → ℝ := fun i b =>
            if i.1 ∈ G.neighborFinset v ∧ b = true then 1 else 0
          have hXv01 : ∀ i b, 0 ≤ Xv i b ∧ Xv i b ≤ 1 := fun i b => by
            dsimp [Xv]; split_ifs <;> norm_num
          have hsum_deg : ∀ ω : B → Bool,
              ((G.neighborFinset v ∩ Aset ω).card : ℝ) = ∑ i : B, Xv i (ω i) := by
            intro ω
            have hbij : (G.neighborFinset v ∩ Aset ω).card =
                (Finset.univ.filter (fun i : B => i.1 ∈ G.neighborFinset v ∧ ω i = true)).card := by
              refine Finset.card_bij
                (fun w hw => ⟨w, (Finset.mem_filter.mp (Finset.mem_inter.mp hw).2).1⟩)
                ?_ ?_ ?_
              · intro w hw
                have h1 := Finset.mem_inter.mp hw
                have h2 := Finset.mem_filter.mp h1.2
                simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                exact ⟨h1.1, by simpa [h2.1] using h2.2⟩
              · intro w₁ _ w₂ _ h; exact congrArg Subtype.val h
              · intro i hi
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
                exact ⟨i.1, Finset.mem_inter.mpr ⟨hi.1,
                  Finset.mem_filter.mpr ⟨i.2, by simp [i.2, hi.2]⟩⟩, rfl⟩
            rw [hbij, Finset.card_filter]
            push_cast
            rfl
          set μv : ℝ := ∑ i : B, ∑ b : Bool, P.pmf i b * Xv i b
          have hμv_eq : μv = p * ((G.neighborFinset v ∩ B).card : ℝ) := by
            have hinner : ∀ i : B, ∑ b : Bool, P.pmf i b * Xv i b =
                if i.1 ∈ G.neighborFinset v then p else 0 := by
              intro i
              simp only [P, bernProb, Xv, Fintype.sum_bool]
              by_cases hi : i.1 ∈ G.neighborFinset v
              · simp [hi]
              · simp [hi]
            have hsum_eq : ∑ i : B, ∑ b : Bool, P.pmf i b * Xv i b =
                ∑ i : B, if i.1 ∈ G.neighborFinset v then p else 0 :=
              Finset.sum_congr rfl fun i _ => hinner i
            have hbij : (G.neighborFinset v ∩ B).card =
                (Finset.univ.filter (fun i : B => i.1 ∈ G.neighborFinset v)).card := by
              refine Finset.card_bij (fun w hw => ⟨w, (Finset.mem_inter.mp hw).2⟩) ?_ ?_ ?_
              · intro w hw
                simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                exact (Finset.mem_inter.mp hw).1
              · intro w₁ _ w₂ _ h; exact congrArg Subtype.val h
              · intro i hi
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
                exact ⟨i.1, Finset.mem_inter.mpr ⟨hi, i.2⟩, rfl⟩
            change ∑ i : B, ∑ b : Bool, P.pmf i b * Xv i b = p * ((G.neighborFinset v ∩ B).card : ℝ)
            rw [hsum_eq, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ← hbij, mul_comm]
          have hμv_ge : p * d * (N - 1) ≤ μv := by
            rw [hμv_eq]
            have hmin := hcd.min_deg hv
            nlinarith
          have hmono : P.prob (fun ω =>
                ((G.neighborFinset v ∩ Aset ω).card : ℝ) < (3 / 4) * p * d * (N - 1)) ≤
              P.prob (fun ω => ∑ i : B, Xv i (ω i) ≤ (1 - 1 / 4) * μv) := by
            refine P.prob_mono fun ω hω => ?_
            rw [← hsum_deg ω]
            linarith
          calc P.prob (fun ω =>
                ((G.neighborFinset v ∩ Aset ω).card : ℝ) < (3 / 4) * p * d * (N - 1))
              ≤ Real.exp (-(1 / 4 : ℝ) ^ 2 * μv / 2) :=
                le_trans hmono (P.chernoff_lower Xv hXv01 (by norm_num) (by norm_num))
            _ ≤ Real.exp (-p * d * (N - 1) / 32) := by
                apply Real.exp_le_exp.mpr
                linarith
      _ = N * Real.exp (-p * d * (N - 1) / 32) := by simp [N]
  · let Xsz : B → Bool → ℝ := fun _ b => if b = true then 1 else 0
    have hXsz01 : ∀ i b, 0 ≤ Xsz i b ∧ Xsz i b ≤ 1 := fun _ b => by
      dsimp [Xsz]; split_ifs <;> norm_num
    have hμsz : ∑ i : B, ∑ b : Bool, P.pmf i b * Xsz i b = p * N := by
      have h1 : ∀ i : B, ∑ b : Bool, P.pmf i b * Xsz i b = p := fun _ => by
        simp [P, bernProb, Xsz]
      simp_rw [h1]
      simp [N, mul_comm]
    have hlow : P.prob (fun ω => ((Aset ω).card : ℝ) < (3 / 4) * p * N) ≤
        Real.exp (-p * N / 48) := by
      have hm : P.prob (fun ω => ((Aset ω).card : ℝ) < (3 / 4) * p * N) ≤
          P.prob (fun ω => ∑ i : B, Xsz i (ω i) ≤ (1 - 1 / 4) * (p * N)) := by
        refine P.prob_mono fun ω hω => ?_
        rw [← hA_card ω]
        linarith
      have hch := P.chernoff_lower Xsz hXsz01 (δ := 1 / 4) (by norm_num) (by norm_num)
      rw [hμsz] at hch
      calc P.prob (fun ω => ((Aset ω).card : ℝ) < (3 / 4) * p * N)
          ≤ Real.exp (-(1 / 4 : ℝ) ^ 2 * (p * N) / 2) := le_trans hm hch
        _ ≤ Real.exp (-p * N / 48) := by
            apply Real.exp_le_exp.mpr
            have : 0 ≤ p * N := by positivity
            linarith
    have hhigh : P.prob (fun ω => (5 / 4) * p * N < ((Aset ω).card : ℝ)) ≤
        Real.exp (-p * N / 48) := by
      have hm : P.prob (fun ω => (5 / 4) * p * N < ((Aset ω).card : ℝ)) ≤
          P.prob (fun ω => (1 + 1 / 4) * (p * N) ≤ ∑ i : B, Xsz i (ω i)) := by
        refine P.prob_mono fun ω hω => ?_
        rw [← hA_card ω]
        linarith
      have hch := P.chernoff_upper Xsz hXsz01 (δ := 1 / 4) (by norm_num) (by norm_num)
      rw [hμsz] at hch
      calc P.prob (fun ω => (5 / 4) * p * N < ((Aset ω).card : ℝ))
          ≤ Real.exp (-(1 / 4 : ℝ) ^ 2 * (p * N) / 3) := le_trans hm hch
        _ = Real.exp (-p * N / 48) := by congr 1; ring
    calc P.prob (fun ω => ((Aset ω).card : ℝ) < (3 / 4) * p * N ∨
            (5 / 4) * p * N < ((Aset ω).card : ℝ))
        ≤ P.prob (fun ω => ((Aset ω).card : ℝ) < (3 / 4) * p * N) +
          P.prob (fun ω => (5 / 4) * p * N < ((Aset ω).card : ℝ)) := P.prob_or_le _ _
      _ ≤ Real.exp (-p * N / 48) + Real.exp (-p * N / 48) := add_le_add hlow hhigh
      _ = 2 * Real.exp (-p * N / 48) := by ring

/-- Helper extending the zonotope support-function bound from the projected finite grid to all
unit vectors `u ∈ ℝ^D`. -/
private lemma cutDense_support_of_grid {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hι : 0 < Fintype.card ι) {p τ : ℝ} (hp : 0 < p) (hτ : 0 < τ)
    {D M : ℕ} (hD : 0 < D) (hM : 0 < M) (hM_ge : 12 * (D : ℝ) / τ ≤ (M : ℝ))
    (Φ : ι → Fin D → ℝ) (hΦ01 : ∀ v r, 0 ≤ Φ v r ∧ Φ v r ≤ 1)
    (ω : ι → Bool)
    (hsize_up : ((Finset.univ.filter (fun v : ι => ω v = true)).card : ℝ) ≤
      (5 / 4) * p * (Fintype.card ι : ℝ))
    (hgrid : ∀ g : Fin D → Fin (M + 1),
      |(1 / (p * (Fintype.card ι : ℝ))) *
          (∑ v : ι, (if ω v = true then (1 : ℝ) else 0) * max 0 (vecDot (projGrid g) (Φ v))) -
        (1 / (Fintype.card ι : ℝ)) * (∑ v : ι, max 0 (vecDot (projGrid g) (Φ v)))| < τ / 2)
    (u : Fin D → ℝ) (hu : vecNormSq u = 1) :
    (1 / (p * (Fintype.card ι : ℝ))) *
        (∑ v ∈ Finset.univ.filter (fun v : ι => ω v = true), max 0 (vecDot u (Φ v))) -
      (1 / (Fintype.card ι : ℝ)) * (∑ v : ι, max 0 (vecDot u (Φ v))) ≤ τ := by
  set N : ℝ := (Fintype.card ι : ℝ)
  have hNpos : 0 < N := Nat.cast_pos.mpr hι
  have hDposR : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  set AB : Finset ι := Finset.univ.filter (fun v : ι => ω v = true)
  have hΦ_norm : ∀ v : ι, vecNorm (Φ v) ≤ Real.sqrt (D : ℝ) := by
    intro v
    apply Real.sqrt_le_sqrt
    calc vecNormSq (Φ v) = ∑ r : Fin D, (Φ v r) ^ 2 := rfl
      _ ≤ ∑ _r : Fin D, (1 : ℝ) :=
          Finset.sum_le_sum fun r _ => by nlinarith [(hΦ01 v r).1, (hΦ01 v r).2]
      _ = (D : ℝ) := by simp
  let hA : (Fin D → ℝ) → ℝ := fun w =>
    (1 / (p * N)) * ∑ v ∈ AB, max 0 (vecDot w (Φ v))
  let hB : (Fin D → ℝ) → ℝ := fun w =>
    (1 / N) * ∑ v : ι, max 0 (vecDot w (Φ v))
  have hhA_sum : ∀ w : Fin D → ℝ,
      (1 / (p * N)) * ∑ v : ι, (if ω v = true then (1 : ℝ) else 0) * max 0 (vecDot w (Φ v)) =
        hA w := by
    intro w
    dsimp [hA, AB]
    congr 1
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun v _ => by split_ifs <;> simp
  obtain ⟨g, hg⟩ := exists_projGrid_approx hM u hu
  set u' := projGrid g
  have hdist_u : vecNorm (u - u') ≤ τ / (12 * Real.sqrt (D : ℝ)) := by
    set s := Real.sqrt (D : ℝ)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr hDposR
    have hs2 : s * s = (D : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg D)
    calc vecNorm (u - u') ≤ s / (M : ℝ) := hg
      _ ≤ s / (12 * (D : ℝ) / τ) :=
          div_le_div_of_nonneg_left (le_of_lt hs_pos) (by positivity) hM_ge
      _ = τ / (12 * s) := by
          have hsne : s ≠ 0 := ne_of_gt hs_pos
          have hτne : τ ≠ 0 := ne_of_gt hτ
          have hDne : (D : ℝ) ≠ 0 := ne_of_gt hDposR
          rw [div_eq_div_iff (by positivity) (by positivity)]
          calc s * (12 * s) = 12 * (s * s) := by ring
            _ = 12 * (D : ℝ) := by rw [hs2]
            _ = τ * (12 * (D : ℝ) / τ) := by field_simp
  have hmax_diff : ∀ v : ι, |max 0 (vecDot u (Φ v)) - max 0 (vecDot u' (Φ v))| ≤ τ / 12 := by
    intro v
    have hlip : |max 0 (vecDot u (Φ v)) - max 0 (vecDot u' (Φ v))| ≤
        |vecDot u (Φ v) - vecDot u' (Φ v)| := by
      rw [abs_le]
      constructor
      · have h1 : (0 : ℝ) ≤ max 0 (vecDot u (Φ v)) := le_max_left _ _
        have h2 : vecDot u (Φ v) ≤ max 0 (vecDot u (Φ v)) := le_max_right _ _
        have h3 := (abs_le.mp (le_refl |vecDot u (Φ v) - vecDot u' (Φ v)|)).1
        have h4 : max 0 (vecDot u' (Φ v)) ≤
            max 0 (vecDot u (Φ v)) + |vecDot u (Φ v) - vecDot u' (Φ v)| :=
          max_le (by linarith [abs_nonneg (vecDot u (Φ v) - vecDot u' (Φ v))]) (by linarith)
        linarith
      · have h1 : (0 : ℝ) ≤ max 0 (vecDot u' (Φ v)) := le_max_left _ _
        have h2 : vecDot u' (Φ v) ≤ max 0 (vecDot u' (Φ v)) := le_max_right _ _
        have h3 := (abs_le.mp (le_refl |vecDot u (Φ v) - vecDot u' (Φ v)|)).2
        have h4 : max 0 (vecDot u (Φ v)) ≤
            max 0 (vecDot u' (Φ v)) + |vecDot u (Φ v) - vecDot u' (Φ v)| :=
          max_le (by linarith [abs_nonneg (vecDot u (Φ v) - vecDot u' (Φ v))]) (by linarith)
        linarith
    calc |max 0 (vecDot u (Φ v)) - max 0 (vecDot u' (Φ v))|
        ≤ |vecDot (u - u') (Φ v)| := by rwa [← vecDot_sub_left] at hlip
      _ ≤ vecNorm (u - u') * vecNorm (Φ v) := abs_vecDot_le _ _
      _ ≤ (τ / (12 * Real.sqrt (D : ℝ))) * Real.sqrt (D : ℝ) :=
          mul_le_mul hdist_u (hΦ_norm v) (vecNorm_nonneg _) (by positivity)
      _ = τ / 12 := by
          have hsne : Real.sqrt (D : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hDposR)
          field_simp
  have hhA_diff : |hA u - hA u'| ≤ (5 / 48) * τ := by
    dsimp only [hA]
    rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < 1 / (p * N))]
    have hsum_le : |∑ v ∈ AB, (max 0 (vecDot u (Φ v)) - max 0 (vecDot u' (Φ v)))| ≤
        (AB.card : ℝ) * (τ / 12) := by
      calc |∑ v ∈ AB, (max 0 (vecDot u (Φ v)) - max 0 (vecDot u' (Φ v)))|
          ≤ ∑ v ∈ AB, |max 0 (vecDot u (Φ v)) - max 0 (vecDot u' (Φ v))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _v ∈ AB, (τ / 12) := Finset.sum_le_sum fun v _ => hmax_diff v
        _ = (AB.card : ℝ) * (τ / 12) := by simp
    have hcard_mul : (AB.card : ℝ) * (τ / 12) ≤ ((5 / 4) * p * N) * (τ / 12) :=
      mul_le_mul_of_nonneg_right hsize_up (by positivity)
    calc (1 / (p * N)) * |∑ v ∈ AB, (max 0 (vecDot u (Φ v)) - max 0 (vecDot u' (Φ v)))|
        ≤ (1 / (p * N)) * (((5 / 4) * p * N) * (τ / 12)) :=
          mul_le_mul_of_nonneg_left (le_trans hsum_le hcard_mul) (by positivity)
      _ = (5 / 48) * τ := by
          have hpne : p ≠ 0 := ne_of_gt hp
          have hNne : N ≠ 0 := ne_of_gt hNpos
          field_simp; ring
  have hhB_diff : |hB u - hB u'| ≤ (1 / 12) * τ := by
    dsimp only [hB]
    rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < 1 / N)]
    have hsum_le : |∑ v : ι, (max 0 (vecDot u (Φ v)) - max 0 (vecDot u' (Φ v)))| ≤
        N * (τ / 12) := by
      calc |∑ v : ι, (max 0 (vecDot u (Φ v)) - max 0 (vecDot u' (Φ v)))|
          ≤ ∑ v : ι, |max 0 (vecDot u (Φ v)) - max 0 (vecDot u' (Φ v))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _v : ι, (τ / 12) := Finset.sum_le_sum fun v _ => hmax_diff v
        _ = N * (τ / 12) := by simp [N]
    calc (1 / N) * |∑ v : ι, (max 0 (vecDot u (Φ v)) - max 0 (vecDot u' (Φ v)))|
        ≤ (1 / N) * (N * (τ / 12)) := mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = (1 / 12) * τ := by
          have hNne : N ≠ 0 := ne_of_gt hNpos
          field_simp
  have hgrid_g : |hA u' - hB u'| ≤ τ / 2 := by
    have hg' := hgrid g
    rw [hhA_sum u'] at hg'
    exact le_of_lt hg'
  have h1 := (abs_le.mp hhA_diff).2
  have h2 := (abs_le.mp hgrid_g).2
  have h3 := (abs_le.mp hhB_diff).1
  change hA u - hB u ≤ τ
  linarith

/-- Helper bounding the difference between structured Frieze-Kannan sums for `(a_v, b_v)` and
`(a'_v, b'_v)` in terms of their Euclidean distances. -/
private lemma cutDense_struct_diff {k_max : ℕ} {d ε τ : ℝ}
    (hεpos : 0 < ε) (hτpos : 0 < τ)
    (hk_le : (k_max : ℝ) ≤ 2 / ε ^ 2) (hτ_eq : τ = ε ^ 2 * d ^ 2 / 400)
    (c_fk a_v a'_v b_v b'_v : Fin k_max → ℝ)
    (hc_fk : ∀ j, |c_fk j| ≤ 1 / ε)
    (ha'_le : ∀ j, 0 ≤ a'_v j ∧ a'_v j ≤ 1)
    (hb_le : ∀ j, 0 ≤ b_v j ∧ b_v j ≤ 5 / 4)
    (hnorm_a : vecNorm (a_v - a'_v) ≤ τ)
    (hnorm_b : vecNorm (b_v - b'_v) ≤ 2 * τ) :
    |(∑ j : Fin k_max, c_fk j * a_v j * b_v j) -
      (∑ j : Fin k_max, c_fk j * a'_v j * b'_v j)| ≤ (39 / 3200) * d ^ 2 := by
  have hsqrt_k : Real.sqrt (k_max : ℝ) ≤ (3 / 2) / ε := by
    have hsq : Real.sqrt (k_max : ℝ) ^ 2 ≤ ((3 / 2) / ε) ^ 2 := by
      rw [Real.sq_sqrt (Nat.cast_nonneg k_max), div_pow]
      have hε2pos : 0 < ε ^ 2 := sq_pos_of_pos hεpos
      calc (k_max : ℝ) ≤ 2 / ε ^ 2 := hk_le
        _ ≤ (3 / 2) ^ 2 / ε ^ 2 := div_le_div_of_nonneg_right (by norm_num) (le_of_lt hε2pos)
    nlinarith [Real.sqrt_nonneg (k_max : ℝ), div_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2)
      (le_of_lt hεpos)]
  have hsum_a : ∑ j : Fin k_max, |a_v j - a'_v j| ≤ Real.sqrt (k_max : ℝ) * τ := by
    calc ∑ j : Fin k_max, |a_v j - a'_v j|
        ≤ Real.sqrt (k_max : ℝ) * vecNorm (a_v - a'_v) := sum_abs_le_sqrt_mul_vecNorm _
      _ ≤ Real.sqrt (k_max : ℝ) * τ :=
          mul_le_mul_of_nonneg_left hnorm_a (Real.sqrt_nonneg _)
  have hsum_b : ∑ j : Fin k_max, |b_v j - b'_v j| ≤ Real.sqrt (k_max : ℝ) * (2 * τ) := by
    calc ∑ j : Fin k_max, |b_v j - b'_v j|
        ≤ Real.sqrt (k_max : ℝ) * vecNorm (b_v - b'_v) := sum_abs_le_sqrt_mul_vecNorm _
      _ ≤ Real.sqrt (k_max : ℝ) * (2 * τ) :=
          mul_le_mul_of_nonneg_left hnorm_b (Real.sqrt_nonneg _)
  rw [← Finset.sum_sub_distrib]
  calc |∑ j : Fin k_max, (c_fk j * a_v j * b_v j - c_fk j * a'_v j * b'_v j)|
      ≤ ∑ j : Fin k_max, |c_fk j * a_v j * b_v j - c_fk j * a'_v j * b'_v j| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : Fin k_max, (1 / ε) * ((5 / 4) * |a_v j - a'_v j| + |b_v j - b'_v j|) := by
        refine Finset.sum_le_sum fun j _ => ?_
        have hdecomp : c_fk j * a_v j * b_v j - c_fk j * a'_v j * b'_v j =
            c_fk j * ((a_v j - a'_v j) * b_v j + a'_v j * (b_v j - b'_v j)) := by ring
        rw [hdecomp, abs_mul]
        have htri : |(a_v j - a'_v j) * b_v j + a'_v j * (b_v j - b'_v j)| ≤
            (5 / 4) * |a_v j - a'_v j| + |b_v j - b'_v j| := by
          calc |(a_v j - a'_v j) * b_v j + a'_v j * (b_v j - b'_v j)|
              ≤ |(a_v j - a'_v j) * b_v j| + |a'_v j * (b_v j - b'_v j)| := abs_add_le _ _
            _ = |a_v j - a'_v j| * |b_v j| + |a'_v j| * |b_v j - b'_v j| := by
                rw [abs_mul, abs_mul]
            _ ≤ |a_v j - a'_v j| * (5 / 4) + 1 * |b_v j - b'_v j| := by
                have hb_abs : |b_v j| ≤ 5 / 4 := by
                  rw [abs_of_nonneg (hb_le j).1]; exact (hb_le j).2
                have ha'_abs : |a'_v j| ≤ 1 := by
                  rw [abs_of_nonneg (ha'_le j).1]; exact (ha'_le j).2
                gcongr
            _ = (5 / 4) * |a_v j - a'_v j| + |b_v j - b'_v j| := by ring
        exact mul_le_mul (hc_fk j) htri (abs_nonneg _) (div_nonneg zero_le_one (le_of_lt hεpos))
    _ = (1 / ε) * ((5 / 4) * (∑ j : Fin k_max, |a_v j - a'_v j|) +
          ∑ j : Fin k_max, |b_v j - b'_v j|) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ (1 / ε) * ((5 / 4) * (Real.sqrt (k_max : ℝ) * τ) +
          Real.sqrt (k_max : ℝ) * (2 * τ)) := by
        have hε0 : 0 ≤ 1 / ε := div_nonneg zero_le_one (le_of_lt hεpos)
        exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hsum_a (by norm_num)) hsum_b) hε0
    _ = (13 / 4) * (Real.sqrt (k_max : ℝ) / ε) * τ := by ring
    _ ≤ (13 / 4) * (((3 / 2) / ε) / ε) * τ := by
        have h1 : Real.sqrt (k_max : ℝ) / ε ≤ ((3 / 2) / ε) / ε :=
          div_le_div_of_nonneg_right hsqrt_k (le_of_lt hεpos)
        have h2 := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 13 / 4)
        exact mul_le_mul_of_nonneg_right h2 (le_of_lt hτpos)
    _ = (39 / 3200) * d ^ 2 := by
        rw [hτ_eq]
        have hεne : ε ≠ 0 := ne_of_gt hεpos
        field_simp
        ring

/-- Large-cut case of `prob_cut_density_inheritance`: given a balanced partition `(S_B, T_B)`
of `AB ⊆ B` and zonotope/center approximation within `τ`, the cut density is at least `d / 4`. -/
private lemma cutDense_large_cut {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (B : Finset V) {d p ε τ : ℝ} {k_max D : ℕ}
    (hd : 0 < d) (hd1 : d ≤ 1) (hp : 0 < p) (hp1 : p ≤ 1)
    (hcd : IsCutDense G B d)
    (hN10 : 10 ≤ B.card) (hNd : 25 / d ≤ (B.card : ℝ))
    (hε_eq : ε = p ^ 2 * d ^ 2 / 100)
    (hk_le : (k_max : ℝ) ≤ 2 / ε ^ 2)
    (hτ_eq : τ = ε ^ 2 * d ^ 2 / 400)
    (c_fk : Fin k_max → ℝ) (S_fk T_fk : Fin k_max → Finset B)
    (hc_fk : ∀ j, |c_fk j| ≤ 1 / ε)
    (hE_fk_bound : ∀ X Y : Finset B,
      open Classical in
      |∑ u ∈ X, ∑ v ∈ Y,
        ((if G.Adj u.1 v.1 then (1 : ℝ) else 0) -
          ∑ j : Fin k_max,
            c_fk j * (if u ∈ S_fk j then (1 : ℝ) else 0) * (if v ∈ T_fk j then (1 : ℝ) else 0))| ≤
      ε * (B.card : ℝ) ^ 2)
    (idx0 : Fin D) (idxS idxT : Fin k_max → Fin D)
    (hidxS_inj : Function.Injective idxS) (hidxT_inj : Function.Injective idxT)
    (Φ : B → Fin D → ℝ)
    (hΦ_0 : ∀ v : B, Φ v idx0 = 1)
    (hΦ_S : ∀ v : B, ∀ j : Fin k_max, Φ v (idxS j) = if v ∈ S_fk j then 1 else 0)
    (hΦ_T : ∀ v : B, ∀ j : Fin k_max, Φ v (idxT j) = if v ∈ T_fk j then 1 else 0)
    (AB S_B T_B : Finset B)
    (hdisj_STB : Disjoint S_B T_B) (hunion_STB : S_B ∪ T_B = AB)
    (hsize_AB : (3 / 4) * p * (B.card : ℝ) ≤ (AB.card : ℝ) ∧
      (AB.card : ℝ) ≤ (5 / 4) * p * (B.card : ℝ))
    (hSlarge : (1 / 4) * p * d * ((B.card : ℝ) - 1) < (S_B.card : ℝ))
    (hTlarge : (1 / 4) * p * d * ((B.card : ℝ) - 1) < (T_B.card : ℝ))
    (hsupp_all : ∀ u : Fin D → ℝ, vecNormSq u = 1 →
      (1 / (p * (B.card : ℝ))) * ∑ v ∈ AB, max 0 (vecDot u (Φ v)) -
        (1 / (B.card : ℝ)) * ∑ v : B, max 0 (vecDot u (Φ v)) ≤ τ)
    (hdist_center : vecNorm ((fun r : Fin D => (1 / (p * (B.card : ℝ))) * ∑ v ∈ AB, Φ v r) -
      (fun r : Fin D => (1 / (B.card : ℝ)) * ∑ v : B, Φ v r)) ≤ τ) :
    open Classical in
    (d / 4) * (S_B.card : ℝ) * (T_B.card : ℝ) ≤
      ∑ u ∈ S_B, ∑ v ∈ T_B, (if G.Adj u.1 v.1 then (1 : ℝ) else 0) := by
  classical
  let N : ℝ := (B.card : ℝ)
  have hN10R : (10 : ℝ) ≤ N := Nat.cast_le.mpr hN10
  have hNpos : 0 < N := by linarith
  have hNne : N ≠ 0 := ne_of_gt hNpos
  have hpne : p ≠ 0 := ne_of_gt hp
  have hpNpos : 0 < p * N := mul_pos hp hNpos
  have hεpos : 0 < ε := by rw [hε_eq]; positivity
  have hε_le : ε ≤ 1 / 100 := by
    rw [hε_eq]
    have hp2 : p ^ 2 ≤ 1 := by nlinarith only [hp, hp1]
    have hd2 : d ^ 2 ≤ 1 := by nlinarith only [hd, hd1]
    nlinarith only [hp2, hd2, sq_nonneg d]
  have hτpos : 0 < τ := by rw [hτ_eq]; positivity
  have hSB_sub : S_B ⊆ AB := by rw [← hunion_STB]; exact Finset.subset_union_left
  have hTB_sub : T_B ⊆ AB := by rw [← hunion_STB]; exact Finset.subset_union_right
  let z_A : Fin D → ℝ := fun r => (1 / (p * N)) * ∑ v ∈ AB, Φ v r
  let z_B : Fin D → ℝ := fun r => (1 / N) * ∑ v : B, Φ v r
  let z_S : Fin D → ℝ := fun r => (1 / (p * N)) * ∑ v ∈ S_B, Φ v r
  let z_T : Fin D → ℝ := fun r => (1 / (p * N)) * ∑ v ∈ T_B, Φ v r
  obtain ⟨x, hx01, hproj⟩ := exists_zonotope_proj N Φ z_S
  let z_star : Fin D → ℝ := fun r => (1 / N) * ∑ v : B, x v * Φ v r
  let z_star_T : Fin D → ℝ := fun r => (1 / N) * ∑ v : B, (1 - x v) * Φ v r
  have hdist_S : vecNorm (z_S - z_star) ≤ τ :=
    zonotope_dist_le_support hNpos hp (le_of_lt hτpos) Φ S_B AB hSB_sub hsupp_all x hproj
  have hzT_eq : z_T = z_A - z_S := by
    ext r
    simp only [z_T, z_A, z_S, Pi.sub_apply]
    rw [← hunion_STB, Finset.sum_union hdisj_STB]
    ring
  have hzstarT_eq : z_star_T = z_B - z_star := by
    ext r
    simp only [z_star_T, z_B, z_star, Pi.sub_apply]
    have hsub : ∑ v : B, (1 - x v) * Φ v r = (∑ v : B, Φ v r) - ∑ v : B, x v * Φ v r := by
      have : ∀ v : B, (1 - x v) * Φ v r = Φ v r - x v * Φ v r := fun v => by ring
      simp_rw [this, Finset.sum_sub_distrib]
    rw [hsub]
    ring
  have hdist_T : vecNorm (z_T - z_star_T) ≤ 2 * τ := by
    have heq : z_T - z_star_T = (z_A - z_B) - (z_S - z_star) := by
      rw [hzT_eq, hzstarT_eq]; ext r; simp only [Pi.sub_apply]; ring
    rw [heq]
    have hc : vecNorm (z_A - z_B) ≤ τ := hdist_center
    linarith only [hc, hdist_S, vecNorm_sub_le (z_A - z_B) (z_S - z_star)]
  -- Coordinate 0: cut sizes α, β, α', β'
  let α : ℝ := z_S idx0
  let β : ℝ := z_T idx0
  let α' : ℝ := z_star idx0
  let β' : ℝ := z_star_T idx0
  have hα_eq : α = (S_B.card : ℝ) / (p * N) := by
    simp only [α, z_S, hΦ_0, Finset.sum_const, nsmul_eq_mul, mul_one]; ring
  have hβ_eq : β = (T_B.card : ℝ) / (p * N) := by
    simp only [β, z_T, hΦ_0, Finset.sum_const, nsmul_eq_mul, mul_one]; ring
  have hα'_eq : α' = (1 / N) * ∑ v : B, x v := by simp only [α', z_star, hΦ_0, mul_one]
  have hβ'_eq : β' = (1 / N) * ∑ v : B, (1 - x v) := by simp only [β', z_star_T, hΦ_0, mul_one]
  have hα'_01 : 0 ≤ α' ∧ α' ≤ 1 := by
    rw [hα'_eq]
    have hinvN : 0 ≤ 1 / N := div_nonneg zero_le_one (le_of_lt hNpos)
    constructor
    · exact mul_nonneg hinvN (Finset.sum_nonneg fun v _ => (hx01 v).1)
    · calc (1 / N) * ∑ v : B, x v ≤ (1 / N) * ∑ _v : B, (1 : ℝ) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun v _ => (hx01 v).2) hinvN
        _ = 1 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, mul_one]
            change (1 / N) * N = 1
            field_simp
  have hβ_le : β ≤ 5 / 4 := by
    rw [hβ_eq, div_le_iff₀ hpNpos]
    have h1 : (T_B.card : ℝ) ≤ (AB.card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hTB_sub)
    linarith only [h1, hsize_AB.2]
  have hα_diff : |α - α'| ≤ τ := le_trans (abs_coord_le_vecNorm (z_S - z_star) idx0) hdist_S
  have hβ_diff : |β - β'| ≤ 2 * τ := le_trans (abs_coord_le_vecNorm (z_T - z_star_T) idx0) hdist_T
  have hαβ_diff : α * β - α' * β' ≤ (13 / 4) * τ := by
    have h1 : α - α' ≤ τ := (abs_le.mp hα_diff).2
    have h2 : β - β' ≤ 2 * τ := (abs_le.mp hβ_diff).2
    have hβ0 : 0 ≤ β := by rw [hβ_eq]; exact div_nonneg (Nat.cast_nonneg _) (le_of_lt hpNpos)
    have heq : α * β - α' * β' = (α - α') * β + α' * (β - β') := by ring
    rw [heq]
    nlinarith only [h1, h2, hβ0, hβ_le, hα'_01.1, hα'_01.2, hτpos]
  -- Structured Frieze-Kannan coordinates
  let a_v : Fin k_max → ℝ := fun j => z_S (idxS j)
  let a'_v : Fin k_max → ℝ := fun j => z_star (idxS j)
  let b_v : Fin k_max → ℝ := fun j => z_T (idxT j)
  let b'_v : Fin k_max → ℝ := fun j => z_star_T (idxT j)
  have ha'_le : ∀ j : Fin k_max, 0 ≤ a'_v j ∧ a'_v j ≤ 1 := by
    intro j
    have hinvN : 0 ≤ 1 / N := div_nonneg zero_le_one (le_of_lt hNpos)
    dsimp only [a'_v, z_star]
    simp_rw [hΦ_S]
    constructor
    · refine mul_nonneg hinvN (Finset.sum_nonneg fun v _ => ?_)
      split_ifs
      · linarith [(hx01 v).1]
      · simp
    · calc (1 / N) * ∑ v : B, x v * (if v ∈ S_fk j then (1 : ℝ) else 0)
          ≤ (1 / N) * ∑ _v : B, (1 : ℝ) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun v _ => by
              split_ifs
              · linarith [(hx01 v).2]
              · simp) hinvN
        _ = 1 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, mul_one]
            change (1 / N) * N = 1
            field_simp
  have hb_le : ∀ j : Fin k_max, 0 ≤ b_v j ∧ b_v j ≤ 5 / 4 := by
    intro j
    have hinvpN : 0 ≤ 1 / (p * N) := div_nonneg zero_le_one (le_of_lt hpNpos)
    dsimp only [b_v, z_T]
    simp_rw [hΦ_T]
    constructor
    · refine mul_nonneg hinvpN (Finset.sum_nonneg fun v _ => ?_)
      split_ifs <;> norm_num
    · calc (1 / (p * N)) * ∑ v ∈ T_B, (if v ∈ T_fk j then (1 : ℝ) else 0)
          ≤ (1 / (p * N)) * ∑ _v ∈ T_B, (1 : ℝ) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun v _ => by
              split_ifs <;> norm_num) hinvpN
        _ = β := by rw [hβ_eq]; simp; ring
        _ ≤ 5 / 4 := hβ_le
  have hnorm_a : vecNorm (a_v - a'_v) ≤ τ := by
    have hsq : vecNormSq (a_v - a'_v) ≤ vecNormSq (z_S - z_star) := by
      dsimp only [vecNormSq, a_v, a'_v, Pi.sub_apply]
      rw [← Finset.sum_image (f := fun r : Fin D => (z_S r - z_star r) ^ 2)
        (fun j₁ _ j₂ _ h => hidxS_inj h)]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
    exact le_trans (Real.sqrt_le_sqrt hsq) hdist_S
  have hnorm_b : vecNorm (b_v - b'_v) ≤ 2 * τ := by
    have hsq : vecNormSq (b_v - b'_v) ≤ vecNormSq (z_T - z_star_T) := by
      dsimp only [vecNormSq, b_v, b'_v, Pi.sub_apply]
      rw [← Finset.sum_image (f := fun r : Fin D => (z_T r - z_star_T r) ^ 2)
        (fun j₁ _ j₂ _ h => hidxT_inj h)]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
    exact le_trans (Real.sqrt_le_sqrt hsq) hdist_T
  have hstruct_diff :
      |(∑ j : Fin k_max, c_fk j * a_v j * b_v j) -
        (∑ j : Fin k_max, c_fk j * a'_v j * b'_v j)| ≤ (39 / 3200) * d ^ 2 :=
    cutDense_struct_diff hεpos hτpos hk_le hτ_eq c_fk a_v a'_v b_v b'_v hc_fk ha'_le hb_le
      hnorm_a hnorm_b
  -- Decompose cut sum and fractional cut sum
  let W : B → B → ℝ := fun u v => if G.Adj u.1 v.1 then 1 else 0
  let E_fk : B → B → ℝ := fun u v =>
    W u v - ∑ j : Fin k_max,
      c_fk j * (if u ∈ S_fk j then (1 : ℝ) else 0) * (if v ∈ T_fk j then (1 : ℝ) else 0)
  have hcut_decomp :
      (∑ u ∈ S_B, ∑ v ∈ T_B, W u v) / (p * N) ^ 2 =
        (∑ j : Fin k_max, c_fk j * a_v j * b_v j) +
        (∑ u ∈ S_B, ∑ v ∈ T_B, E_fk u v) / (p * N) ^ 2 := by
    have hW_eq : ∀ u v : B, W u v =
        (∑ j : Fin k_max, c_fk j * (if u ∈ S_fk j then (1 : ℝ) else 0) *
          (if v ∈ T_fk j then (1 : ℝ) else 0)) + E_fk u v := fun u v => by
      dsimp only [E_fk]; ring
    simp_rw [hW_eq, Finset.sum_add_distrib, add_div]
    congr 1
    have hswap : (∑ u ∈ S_B, ∑ v ∈ T_B, ∑ j : Fin k_max,
          c_fk j * (if u ∈ S_fk j then (1 : ℝ) else 0) * (if v ∈ T_fk j then (1 : ℝ) else 0)) =
        ∑ j : Fin k_max, c_fk j *
          (∑ u ∈ S_B, (if u ∈ S_fk j then (1 : ℝ) else 0)) *
          (∑ v ∈ T_B, (if v ∈ T_fk j then (1 : ℝ) else 0)) := by
      calc ∑ u ∈ S_B, ∑ v ∈ T_B, ∑ j : Fin k_max,
            c_fk j * (if u ∈ S_fk j then (1 : ℝ) else 0) * (if v ∈ T_fk j then (1 : ℝ) else 0)
          = ∑ u ∈ S_B, ∑ j : Fin k_max, ∑ v ∈ T_B,
              c_fk j * (if u ∈ S_fk j then (1 : ℝ) else 0) *
                (if v ∈ T_fk j then (1 : ℝ) else 0) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ j : Fin k_max, ∑ u ∈ S_B, ∑ v ∈ T_B,
              c_fk j * (if u ∈ S_fk j then (1 : ℝ) else 0) *
                (if v ∈ T_fk j then (1 : ℝ) else 0) := Finset.sum_comm
        _ = ∑ j : Fin k_max, c_fk j *
              (∑ u ∈ S_B, (if u ∈ S_fk j then (1 : ℝ) else 0)) *
              (∑ v ∈ T_B, (if v ∈ T_fk j then (1 : ℝ) else 0)) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            simp_rw [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]
    rw [hswap, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [a_v, b_v, z_S, z_T]
    simp_rw [hΦ_S, hΦ_T]
    ring
  have hfrac_decomp :
      (∑ u : B, ∑ v : B, W u v * x u * (1 - x v)) / N ^ 2 =
        (∑ j : Fin k_max, c_fk j * a'_v j * b'_v j) +
        (∑ u : B, ∑ v : B, E_fk u v * x u * (1 - x v)) / N ^ 2 := by
    have hW_eq : ∀ u v : B, W u v * x u * (1 - x v) =
        (∑ j : Fin k_max, c_fk j * (x u * (if u ∈ S_fk j then (1 : ℝ) else 0)) *
          ((1 - x v) * (if v ∈ T_fk j then (1 : ℝ) else 0))) +
        E_fk u v * x u * (1 - x v) := fun u v => by
      dsimp only [E_fk]
      have h1 : (∑ j : Fin k_max, c_fk j * (if u ∈ S_fk j then (1 : ℝ) else 0) *
            (if v ∈ T_fk j then (1 : ℝ) else 0)) * x u * (1 - x v) =
          ∑ j : Fin k_max, c_fk j * (x u * (if u ∈ S_fk j then (1 : ℝ) else 0)) *
            ((1 - x v) * (if v ∈ T_fk j then (1 : ℝ) else 0)) := by
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => by ring
      linarith only [h1]
    simp_rw [hW_eq, Finset.sum_add_distrib, add_div]
    congr 1
    have hswap : (∑ u : B, ∑ v : B, ∑ j : Fin k_max,
          c_fk j * (x u * (if u ∈ S_fk j then (1 : ℝ) else 0)) *
            ((1 - x v) * (if v ∈ T_fk j then (1 : ℝ) else 0))) =
        ∑ j : Fin k_max, c_fk j *
          (∑ u : B, x u * (if u ∈ S_fk j then (1 : ℝ) else 0)) *
          (∑ v : B, (1 - x v) * (if v ∈ T_fk j then (1 : ℝ) else 0)) := by
      calc ∑ u : B, ∑ v : B, ∑ j : Fin k_max,
            c_fk j * (x u * (if u ∈ S_fk j then (1 : ℝ) else 0)) *
              ((1 - x v) * (if v ∈ T_fk j then (1 : ℝ) else 0))
          = ∑ u : B, ∑ j : Fin k_max, ∑ v : B,
              c_fk j * (x u * (if u ∈ S_fk j then (1 : ℝ) else 0)) *
                ((1 - x v) * (if v ∈ T_fk j then (1 : ℝ) else 0)) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ j : Fin k_max, ∑ u : B, ∑ v : B,
              c_fk j * (x u * (if u ∈ S_fk j then (1 : ℝ) else 0)) *
                ((1 - x v) * (if v ∈ T_fk j then (1 : ℝ) else 0)) := Finset.sum_comm
        _ = ∑ j : Fin k_max, c_fk j *
              (∑ u : B, x u * (if u ∈ S_fk j then (1 : ℝ) else 0)) *
              (∑ v : B, (1 - x v) * (if v ∈ T_fk j then (1 : ℝ) else 0)) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            simp_rw [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]
    rw [hswap, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [a'_v, b'_v, z_star, z_star_T]
    simp_rw [hΦ_S, hΦ_T]
    ring
  have hE_ST : |(∑ u ∈ S_B, ∑ v ∈ T_B, E_fk u v) / (p * N) ^ 2| ≤ d ^ 2 / 100 := by
    rw [abs_div, abs_of_pos (sq_pos_of_pos hpNpos)]
    calc |∑ u ∈ S_B, ∑ v ∈ T_B, E_fk u v| / (p * N) ^ 2
        ≤ (ε * N ^ 2) / (p * N) ^ 2 :=
          div_le_div_of_nonneg_right (hE_fk_bound S_B T_B) (sq_nonneg _)
      _ = d ^ 2 / 100 := by
          rw [hε_eq]
          have hpn2 : (p * N) ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos hpNpos)
          calc (p ^ 2 * d ^ 2 / 100 * N ^ 2) / (p * N) ^ 2
              = (d ^ 2 / 100) * ((p * N) ^ 2 / (p * N) ^ 2) := by ring
            _ = d ^ 2 / 100 := by rw [div_self hpn2, mul_one]
  have hE_frac : |(∑ u : B, ∑ v : B, E_fk u v * x u * (1 - x v)) / N ^ 2| ≤ d ^ 2 / 100 := by
    rw [abs_div, abs_of_pos (sq_pos_of_pos hNpos)]
    have hbil := bilinear_error_bound E_fk hE_fk_bound x (fun v => 1 - x v) hx01
      (fun v => ⟨by linarith only [(hx01 v).2], by linarith only [(hx01 v).1]⟩)
    calc |∑ u : B, ∑ v : B, E_fk u v * x u * (1 - x v)| / N ^ 2
        ≤ (ε * N ^ 2) / N ^ 2 := div_le_div_of_nonneg_right hbil (sq_nonneg _)
      _ = ε := mul_div_cancel_right₀ ε (pow_ne_zero 2 hNne)
      _ ≤ d ^ 2 / 100 := by
          rw [hε_eq]
          have hp2 : p ^ 2 ≤ 1 := by nlinarith only [hp, hp1]
          nlinarith only [hp2, sq_nonneg d]
  have hfrac_lb : d * (α' * β' - 1 / (4 * N)) ≤
      (∑ u : B, ∑ v : B, W u v * x u * (1 - x v)) / N ^ 2 := by
    have hcd_f := cutDense_fractional_lower G B d (le_of_lt hd) hcd x hx01
    have hdiv := div_le_div_of_nonneg_right hcd_f (sq_nonneg N)
    have hlhs : d * ((∑ u : B, x u) * (∑ v : B, (1 - x v)) - N / 4) / N ^ 2 =
        d * (α' * β' - 1 / (4 * N)) := by
      rw [hα'_eq, hβ'_eq]
      calc d * ((∑ u : B, x u) * (∑ v : B, (1 - x v)) - N / 4) / N ^ 2
          = d * (1 / N * (∑ u : B, x u) * (1 / N * ∑ v : B, (1 - x v)) - (N / N) / (4 * N)) := by
            ring
        _ = d * (1 / N * (∑ u : B, x u) * (1 / N * ∑ v : B, (1 - x v)) - 1 / (4 * N)) := by
            rw [div_self hNne]
    rwa [hlhs] at hdiv
  have hαβ_lb : (81 / 1280) * d ^ 2 ≤ (3 / 4) * d * (α * β) := by
    have hα_ge : (9 / 40) * d ≤ α := by
      rw [hα_eq, le_div_iff₀ hpNpos]
      have hN9 : (9 / 10 : ℝ) * N ≤ N - 1 := by linarith only [hN10R]
      have hpd0 : 0 ≤ p * d := mul_nonneg (le_of_lt hp) (le_of_lt hd)
      nlinarith only [hSlarge, hN9, hpd0]
    have hβ_ge : (9 / 40) * d ≤ β := by
      rw [hβ_eq, le_div_iff₀ hpNpos]
      have hN9 : (9 / 10 : ℝ) * N ≤ N - 1 := by linarith only [hN10R]
      have hpd0 : 0 ≤ p * d := mul_nonneg (le_of_lt hp) (le_of_lt hd)
      nlinarith only [hTlarge, hN9, hpd0]
    have hsum_αβ : 3 / 4 ≤ α + β := by
      rw [hα_eq, hβ_eq, ← add_div, le_div_iff₀ hpNpos]
      have hcard : S_B.card + T_B.card = AB.card := by
        rw [← Finset.card_union_of_disjoint hdisj_STB, hunion_STB]
      have hcardR : (S_B.card : ℝ) + (T_B.card : ℝ) = (AB.card : ℝ) := by exact_mod_cast hcard
      linarith only [hcardR, hsize_AB.1]
    have hprod_ge : (27 / 320) * d ≤ α * β := by
      rcases le_total α β with hle | hle
      · have hβ38 : 3 / 8 ≤ β := by linarith only [hle, hsum_αβ]
        nlinarith only [hα_ge, hβ38, hd]
      · have hα38 : 3 / 8 ≤ α := by linarith only [hle, hsum_αβ]
        nlinarith only [hβ_ge, hα38, hd]
    nlinarith only [hprod_ge, hd]
  have hdN_le : d / (4 * N) ≤ d ^ 2 / 100 := by
    have h1 : 25 ≤ N * d := (div_le_iff₀ hd).mp hNd
    rw [div_le_div_iff₀ (by linarith only [hNpos] : 0 < 4 * N) (by norm_num)]
    nlinarith only [h1, hd]
  have hdτ_le : (13 / 4) * d * τ ≤ (1 / 100) * d ^ 2 := by
    rw [hτ_eq]
    have hε2 : ε ^ 2 ≤ 1 / 10000 := by nlinarith only [hεpos, hε_le]
    have hd3 : d * d ^ 2 ≤ d ^ 2 := by nlinarith only [hd, hd1, sq_nonneg d]
    have hεd : ε ^ 2 * (d * d ^ 2) ≤ (1 / 10000) * d ^ 2 :=
      mul_le_mul hε2 hd3 (mul_nonneg (le_of_lt hd) (sq_nonneg d)) (by norm_num)
    calc (13 / 4) * d * (ε ^ 2 * d ^ 2 / 400)
        = (13 / 1600) * (ε ^ 2 * (d * d ^ 2)) := by ring
      _ ≤ (13 / 1600) * ((1 / 10000) * d ^ 2) := by linarith only [hεd]
      _ ≤ (1 / 100) * d ^ 2 := by linarith only [sq_nonneg d]
  have hE_ST_neg : -(d ^ 2 / 100) ≤ (∑ u ∈ S_B, ∑ v ∈ T_B, E_fk u v) / (p * N) ^ 2 :=
    (abs_le.mp hE_ST).1
  have hE_frac_pos : (∑ u : B, ∑ v : B, E_fk u v * x u * (1 - x v)) / N ^ 2 ≤ d ^ 2 / 100 :=
    (abs_le.mp hE_frac).2
  have hstruct_neg : -(39 / 3200) * d ^ 2 ≤
      (∑ j : Fin k_max, c_fk j * a_v j * b_v j) -
        (∑ j : Fin k_max, c_fk j * a'_v j * b'_v j) := by
    have h1 := (abs_le.mp hstruct_diff).1
    linarith only [h1]
  have hcut_div_ge : (d / 4) * (α * β) ≤ (∑ u ∈ S_B, ∑ v ∈ T_B, W u v) / (p * N) ^ 2 := by
    have h1 : d * (α' * β') - d / (4 * N) - d ^ 2 / 100 ≤
        ∑ j : Fin k_max, c_fk j * a'_v j * b'_v j := by
      have hring : d * (α' * β' - 1 / (4 * N)) = d * (α' * β') - d / (4 * N) := by ring
      linarith only [hfrac_lb, hfrac_decomp, hE_frac_pos, hring]
    have h2 : d * (α * β) - (13 / 4) * d * τ ≤ d * (α' * β') := by
      nlinarith only [hαβ_diff, hd]
    have h3 : (d / 4) * (α * β) + (81 / 1280) * d ^ 2 ≤ d * (α * β) := by
      linarith only [hαβ_lb]
    have hd2_nn : 0 ≤ d ^ 2 := sq_nonneg d
    linarith only [hcut_decomp, hE_ST_neg, hstruct_neg, h1, h2, h3, hdN_le, hdτ_le, hd2_nn]
  have hmul := mul_le_mul_of_nonneg_right hcut_div_ge (sq_nonneg (p * N))
  have hpn_ne : (p * N) ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos hpNpos)
  have hlhs : (d / 4) * (α * β) * (p * N) ^ 2 = (d / 4) * (S_B.card : ℝ) * (T_B.card : ℝ) := by
    rw [hα_eq, hβ_eq]
    calc (d / 4) * ((S_B.card : ℝ) / (p * N) * ((T_B.card : ℝ) / (p * N))) * (p * N) ^ 2
        = (d / 4) * (S_B.card : ℝ) * (T_B.card : ℝ) * ((p * N) ^ 2 / (p * N) ^ 2) := by ring
      _ = (d / 4) * (S_B.card : ℝ) * (T_B.card : ℝ) := by rw [div_self hpn_ne, mul_one]
  rw [hlhs, div_mul_cancel₀ _ hpn_ne] at hmul
  exact hmul

/-- Deterministic core of `prob_cut_density_inheritance`: if a sample `ω` avoids all four
bad events (minimum degree, subset size, support-function grid, and center concentration),
then `A(ω)` is `(d / 4)`-cut-dense. -/
private lemma cutDense_det_of_good {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (B : Finset V) {d p ε τ : ℝ} {k_max D M : ℕ}
    (hd : 0 < d) (hd1 : d ≤ 1) (hp : 0 < p) (hp1 : p ≤ 1)
    (hcd : IsCutDense G B d)
    (hN10 : 10 ≤ B.card) (hNd : 25 / d ≤ (B.card : ℝ))
    (hε_eq : ε = p ^ 2 * d ^ 2 / 100)
    (hk_le : (k_max : ℝ) ≤ 2 / ε ^ 2)
    (hD_eq : D = 2 * k_max + 1)
    (hτ_eq : τ = ε ^ 2 * d ^ 2 / 400)
    (hMpos : 0 < M) (hM_ge : 12 * (D : ℝ) / τ ≤ (M : ℝ))
    (c_fk : Fin k_max → ℝ) (S_fk T_fk : Fin k_max → Finset B)
    (hc_fk : ∀ j, |c_fk j| ≤ 1 / ε)
    (hE_fk_bound : ∀ X Y : Finset B,
      open Classical in
      |∑ u ∈ X, ∑ v ∈ Y,
        ((if G.Adj u.1 v.1 then (1 : ℝ) else 0) -
          ∑ j : Fin k_max,
            c_fk j * (if u ∈ S_fk j then (1 : ℝ) else 0) * (if v ∈ T_fk j then (1 : ℝ) else 0))| ≤
      ε * (B.card : ℝ) ^ 2)
    (idx0 : Fin D) (idxS idxT : Fin k_max → Fin D)
    (hidxS_inj : Function.Injective idxS) (hidxT_inj : Function.Injective idxT)
    (Φ : B → Fin D → ℝ)
    (hΦ_0 : ∀ v : B, Φ v idx0 = 1)
    (hΦ_S : ∀ v : B, ∀ j : Fin k_max, Φ v (idxS j) = if v ∈ S_fk j then 1 else 0)
    (hΦ_T : ∀ v : B, ∀ j : Fin k_max, Φ v (idxT j) = if v ∈ T_fk j then 1 else 0)
    (hΦ01 : ∀ v : B, ∀ r : Fin D, 0 ≤ Φ v r ∧ Φ v r ≤ 1)
    (ω : B → Bool)
    (hdeg : open Classical in ∀ v ∈ B,
      (3 / 4) * p * d * ((B.card : ℝ) - 1) ≤
        ((G.neighborFinset v ∩
          B.filter (fun w => if h : w ∈ B then ω ⟨w, h⟩ = true else false)).card : ℝ))
    (hsize : (3 / 4) * p * (B.card : ℝ) ≤
        ((B.filter (fun w => if h : w ∈ B then ω ⟨w, h⟩ = true else false)).card : ℝ) ∧
      ((B.filter (fun w => if h : w ∈ B then ω ⟨w, h⟩ = true else false)).card : ℝ) ≤
        (5 / 4) * p * (B.card : ℝ))
    (hgrid : ∀ g : Fin D → Fin (M + 1),
      |(1 / (p * (B.card : ℝ))) *
          (∑ v : B, (if ω v = true then (1 : ℝ) else 0) * max 0 (vecDot (projGrid g) (Φ v))) -
        (1 / (B.card : ℝ)) * (∑ v : B, max 0 (vecDot (projGrid g) (Φ v)))| < τ / 2)
    (hcenter : ∀ r : Fin D,
      |(1 / (p * (B.card : ℝ))) *
          (∑ v : B, (if ω v = true then (1 : ℝ) else 0) * Φ v r) -
        (1 / (B.card : ℝ)) * (∑ v : B, Φ v r)| < τ / Real.sqrt (D : ℝ)) :
    IsCutDense G (B.filter (fun w => if h : w ∈ B then ω ⟨w, h⟩ = true else false)) (d / 4) := by
  classical
  set N : ℝ := (B.card : ℝ)
  have hN10R : (10 : ℝ) ≤ N := Nat.cast_le.mpr hN10
  have hDpos : 0 < D := by omega
  have hDposR : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hDpos
  have hεpos : 0 < ε := by rw [hε_eq]; positivity
  have hτpos : 0 < τ := by rw [hτ_eq]; positivity
  set Aset : Finset V := B.filter (fun w => if h : w ∈ B then ω ⟨w, h⟩ = true else false)
  let AB : Finset B := Finset.univ.filter (fun v : B => ω v = true)
  have hA_card_eq : (Aset.card : ℝ) = (AB.card : ℝ) := by
    have hbij : Aset.card = AB.card := by
      refine Finset.card_bij (fun v hv => ⟨v, (Finset.mem_filter.mp hv).1⟩) ?_ ?_ ?_
      · intro v hv
        have h1 := Finset.mem_filter.mp hv
        simp only [AB, Finset.mem_filter, Finset.mem_univ, true_and]
        simpa [h1.1] using h1.2
      · intro v₁ _ v₂ _ h; exact congrArg Subtype.val h
      · intro u hu
        simp only [AB, Finset.mem_filter, Finset.mem_univ, true_and] at hu
        exact ⟨u.1, Finset.mem_filter.mpr ⟨u.2, by simp [u.2, hu]⟩, rfl⟩
    exact_mod_cast hbij
  intro S hSA
  set T : Finset V := Aset \ S
  have hTA : T ⊆ Aset := Finset.sdiff_subset
  have hAsubB : Aset ⊆ B := Finset.filter_subset _ B
  have hdisjST : Disjoint S T := Finset.disjoint_sdiff
  have hunionST : S ∪ T = Aset := Finset.union_sdiff_of_subset hSA
  -- Small-cut helper
  have hsmall_cut : ∀ X Y : Finset V, X ⊆ Aset → Y ⊆ Aset →
      Disjoint X Y → X ∪ Y = Aset →
      (X.card : ℝ) ≤ (1 / 4) * p * d * (N - 1) →
      (d / 4) * (X.card : ℝ) * (Y.card : ℝ) ≤ (cutEdges G X Y : ℝ) := by
    intro X Y hXA hYA hdisjXY hunionXY hXsmall
    have hcut_eq : (cutEdges G X Y : ℝ) = ∑ v ∈ X, ((G.neighborFinset v ∩ Y).card : ℝ) := by
      rw [cutEdges_eq_sum]; push_cast; rfl
    rw [hcut_eq]
    have hY_le : (Y.card : ℝ) ≤ (5 / 4) * p * N := by
      have h1 : (Y.card : ℝ) ≤ (Aset.card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hYA)
      linarith [hsize.2]
    have hrow : ∀ v ∈ X, (d / 4) * (Y.card : ℝ) ≤ ((G.neighborFinset v ∩ Y).card : ℝ) := by
      intro v hvX
      have hvB : v ∈ B := hAsubB (hXA hvX)
      have hdv : (3 / 4) * p * d * (N - 1) ≤ ((G.neighborFinset v ∩ Aset).card : ℝ) := hdeg v hvB
      have hsplit : ((G.neighborFinset v ∩ Aset).card : ℝ) =
          ((G.neighborFinset v ∩ X).card : ℝ) + ((G.neighborFinset v ∩ Y).card : ℝ) := by
        have := neighborFinset_inter_union G v hdisjXY
        rw [hunionXY] at this
        exact_mod_cast this
      have hdegX : ((G.neighborFinset v ∩ X).card : ℝ) ≤ (X.card : ℝ) :=
        Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_right)
      have hdegY : (1 / 2) * p * d * (N - 1) ≤ ((G.neighborFinset v ∩ Y).card : ℝ) := by linarith
      have hcmp : (d / 4) * (Y.card : ℝ) ≤ (1 / 2) * p * d * (N - 1) := by
        have h516 : (d / 4) * (Y.card : ℝ) ≤ (5 / 16) * p * d * N := by nlinarith
        have hNcmp : (5 / 16 : ℝ) * N ≤ (1 / 2) * (N - 1) := by linarith
        have hpd : 0 ≤ p * d := mul_nonneg (le_of_lt hp) (le_of_lt hd)
        nlinarith
      linarith
    calc (d / 4) * (X.card : ℝ) * (Y.card : ℝ)
        = ∑ _v ∈ X, ((d / 4) * (Y.card : ℝ)) := by simp; ring
      _ ≤ ∑ v ∈ X, ((G.neighborFinset v ∩ Y).card : ℝ) := Finset.sum_le_sum hrow
  -- Split into small cuts vs large cuts
  by_cases hSsmall : (S.card : ℝ) ≤ (1 / 4) * p * d * (N - 1)
  · exact hsmall_cut S T hSA hTA hdisjST hunionST hSsmall
  by_cases hTsmall : (T.card : ℝ) ≤ (1 / 4) * p * d * (N - 1)
  · rw [cutEdges_comm G S T]
    have hcomm := hsmall_cut T S hTA hSA hdisjST.symm (by rw [Finset.union_comm, hunionST])
      hTsmall
    linarith
  push Not at hSsmall hTsmall
  -- Large cut case: lift S, T to subsets of B and invoke `cutDense_large_cut`
  let S_B : Finset B := Finset.univ.filter (fun v : B => v.1 ∈ S)
  let T_B : Finset B := Finset.univ.filter (fun v : B => v.1 ∈ T)
  have hdisj_STB : Disjoint S_B T_B := by
    rw [Finset.disjoint_left]
    intro v hvS hvT
    simp only [S_B, T_B, Finset.mem_filter, Finset.mem_univ, true_and] at hvS hvT
    exact Finset.disjoint_left.mp hdisjST hvS hvT
  have hunion_STB : S_B ∪ T_B = AB := by
    ext v
    simp only [Finset.mem_union, S_B, T_B, AB, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (hvS | hvT)
      · have hvA : v.1 ∈ Aset := hSA hvS
        simpa [v.2] using (Finset.mem_filter.mp hvA).2
      · have hvA : v.1 ∈ Aset := hTA hvT
        simpa [v.2] using (Finset.mem_filter.mp hvA).2
    · intro hωv
      have hvA : v.1 ∈ Aset := Finset.mem_filter.mpr ⟨v.2, by simp [v.2, hωv]⟩
      rw [← hunionST] at hvA
      exact Finset.mem_union.mp hvA
  have hSB_card : S_B.card = S.card := by
    refine Finset.card_bij (fun v _ => v.1) ?_ ?_ ?_
    · intro v hv; exact (Finset.mem_filter.mp hv).2
    · intro v₁ _ v₂ _ h; exact Subtype.ext h
    · intro w hw
      exact ⟨⟨w, hAsubB (hSA hw)⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩, rfl⟩
  have hTB_card : T_B.card = T.card := by
    refine Finset.card_bij (fun v _ => v.1) ?_ ?_ ?_
    · intro v hv; exact (Finset.mem_filter.mp hv).2
    · intro v₁ _ v₂ _ h; exact Subtype.ext h
    · intro w hw
      exact ⟨⟨w, hAsubB (hTA hw)⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩, rfl⟩
  have hsupp_all : ∀ u : Fin D → ℝ, vecNormSq u = 1 →
      (1 / (p * (B.card : ℝ))) * ∑ v ∈ AB, max 0 (vecDot u (Φ v)) -
        (1 / (B.card : ℝ)) * ∑ v : B, max 0 (vecDot u (Φ v)) ≤ τ := by
    intro u hu
    have hcard_pos : 0 < Fintype.card B := by rw [Fintype.card_coe]; omega
    have hsize_AB_up : ((Finset.univ.filter (fun v : B => ω v = true)).card : ℝ) ≤
        (5 / 4) * p * (Fintype.card B : ℝ) := by
      change (AB.card : ℝ) ≤ (5 / 4) * p * (Fintype.card B : ℝ)
      rw [← hA_card_eq, Fintype.card_coe]
      exact hsize.2
    have hgrid_coe : ∀ g : Fin D → Fin (M + 1),
        |(1 / (p * (Fintype.card B : ℝ))) *
            (∑ v : B, (if ω v = true then (1 : ℝ) else 0) * max 0 (vecDot (projGrid g) (Φ v))) -
          (1 / (Fintype.card B : ℝ)) * (∑ v : B, max 0 (vecDot (projGrid g) (Φ v)))| < τ / 2 := by
      intro g; simpa [Fintype.card_coe] using hgrid g
    simpa [AB, Fintype.card_coe] using
      cutDense_support_of_grid hcard_pos hp hτpos hDpos hMpos hM_ge Φ hΦ01 ω hsize_AB_up hgrid_coe u hu
  have hdist_center :
      vecNorm ((fun r : Fin D => (1 / (p * (B.card : ℝ))) * ∑ v ∈ AB, Φ v r) -
        (fun r : Fin D => (1 / (B.card : ℝ)) * ∑ v : B, Φ v r)) ≤ τ := by
    have hsq : vecNormSq ((fun r : Fin D => (1 / (p * (B.card : ℝ))) * ∑ v ∈ AB, Φ v r) -
        (fun r : Fin D => (1 / (B.card : ℝ)) * ∑ v : B, Φ v r)) ≤ τ ^ 2 := by
      calc vecNormSq ((fun r : Fin D => (1 / (p * (B.card : ℝ))) * ∑ v ∈ AB, Φ v r) -
            (fun r : Fin D => (1 / (B.card : ℝ)) * ∑ v : B, Φ v r))
          = ∑ r : Fin D, ((1 / (p * (B.card : ℝ))) * (∑ v ∈ AB, Φ v r) -
              (1 / (B.card : ℝ)) * (∑ v : B, Φ v r)) ^ 2 := rfl
        _ ≤ ∑ _r : Fin D, (τ / Real.sqrt (D : ℝ)) ^ 2 :=
            Finset.sum_le_sum fun r _ => by
              have hAB_sum : ∑ v : B, (if ω v = true then (1 : ℝ) else 0) * Φ v r =
                  ∑ v ∈ AB, Φ v r := by
                dsimp only [AB]; rw [Finset.sum_filter]
                refine Finset.sum_congr rfl fun v _ => by split_ifs <;> simp
              have hcr : |(1 / (p * (B.card : ℝ))) * (∑ v ∈ AB, Φ v r) -
                  (1 / (B.card : ℝ)) * (∑ v : B, Φ v r)| ≤ τ / Real.sqrt (D : ℝ) := by
                rw [← hAB_sum]; exact le_of_lt (hcenter r)
              rw [← sq_abs]
              exact sq_le_sq' (by linarith [abs_nonneg ((1 / (p * (B.card : ℝ))) *
                (∑ v ∈ AB, Φ v r) - (1 / (B.card : ℝ)) * (∑ v : B, Φ v r)), hcr]) hcr
        _ = τ ^ 2 := by
            simp only [div_pow, Real.sq_sqrt (Nat.cast_nonneg D), Finset.sum_const,
              Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            have hDne : (D : ℝ) ≠ 0 := ne_of_gt hDposR
            field_simp
    have hsq2 : vecNorm ((fun r : Fin D => (1 / (p * (B.card : ℝ))) * ∑ v ∈ AB, Φ v r) -
        (fun r : Fin D => (1 / (B.card : ℝ)) * ∑ v : B, Φ v r)) ^ 2 ≤ τ ^ 2 := by
      rw [vecNorm_sq]; exact hsq
    nlinarith [vecNorm_nonneg ((fun r : Fin D => (1 / (p * (B.card : ℝ))) * ∑ v ∈ AB, Φ v r) -
      (fun r : Fin D => (1 / (B.card : ℝ)) * ∑ v : B, Φ v r)), hτpos]
  have hcut_ST : (cutEdges G S T : ℝ) =
      ∑ u ∈ S_B, ∑ v ∈ T_B, (if G.Adj u.1 v.1 then (1 : ℝ) else 0) := by
    rw [cutEdges_eq_card_filter]
    have hbij : ((S ×ˢ T).filter (fun q => G.Adj q.1 q.2)).card =
        ((S_B ×ˢ T_B).filter (fun q => G.Adj q.1.1 q.2.1)).card := by
      refine Finset.card_bij
        (fun q hq =>
          let h1 := Finset.mem_product.mp (Finset.mem_filter.mp hq).1
          (⟨q.1, hAsubB (hSA h1.1)⟩, ⟨q.2, hAsubB (hTA h1.2)⟩))
        ?_ ?_ ?_
      · intro q hq
        have h1 := Finset.mem_filter.mp hq
        have h2 := Finset.mem_product.mp h1.1
        simp only [Finset.mem_filter, Finset.mem_product, S_B, T_B, Finset.mem_univ, true_and]
        exact ⟨⟨h2.1, h2.2⟩, h1.2⟩
      · intro q₁ _ q₂ _ h
        exact Prod.ext (congrArg (fun z => z.1.1) h) (congrArg (fun z => z.2.1) h)
      · intro q hq
        simp only [Finset.mem_filter, Finset.mem_product, S_B, T_B, Finset.mem_univ, true_and] at hq
        exact ⟨(q.1.1, q.2.1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr hq.1, hq.2⟩, rfl⟩
    rw [hbij, Finset.card_filter, Finset.sum_product]
    push_cast
    rfl
  have hsize_AB : (3 / 4) * p * (B.card : ℝ) ≤ (AB.card : ℝ) ∧
      (AB.card : ℝ) ≤ (5 / 4) * p * (B.card : ℝ) := by
    rw [← hA_card_eq]; exact hsize
  have hSlarge : (1 / 4) * p * d * ((B.card : ℝ) - 1) < (S_B.card : ℝ) := by
    rw [hSB_card]; exact hSsmall
  have hTlarge : (1 / 4) * p * d * ((B.card : ℝ) - 1) < (T_B.card : ℝ) := by
    rw [hTB_card]; exact hTsmall
  have hlarge := cutDense_large_cut G B hd hd1 hp hp1 hcd hN10 hNd hε_eq hk_le hτ_eq
    c_fk S_fk T_fk hc_fk hE_fk_bound idx0 idxS idxT hidxS_inj hidxT_inj Φ hΦ_0 hΦ_S hΦ_T
    AB S_B T_B hdisj_STB hunion_STB hsize_AB hSlarge hTlarge hsupp_all hdist_center
  rw [hcut_ST, ← hSB_card, ← hTB_card]
  exact hlarge

/-- **Cut-Density Inheritance Theorem**: if `G` is `d`-cut-dense on `B` (`|B| ≥ max(10, 25/d)`)
and `A ⊆ B` is formed by keeping each vertex independently with probability `p ∈ (0, 1]`,
then `G` is `(d / 4)`-cut-dense on `A` except with exponentially small probability. -/
theorem prob_cut_density_inheritance {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (B : Finset V) (d p : ℝ)
    (hd : 0 < d) (hd1 : d ≤ 1) (hp : 0 < p) (hp1 : p ≤ 1)
    (hcd : IsCutDense G B d)
    (hN10 : 10 ≤ B.card) (hNd : 25 / d ≤ (B.card : ℝ)) :
    let P := bernProb B (fun _ => p) (fun _ => le_of_lt hp) (fun _ => hp1)
    let ε := p ^ 2 * d ^ 2 / 100
    let k_max : ℕ := Nat.ceil (1 / ε ^ 2)
    let D : ℕ := 2 * k_max + 1
    let τ := ε ^ 2 * d ^ 2 / 400
    let M : ℕ := Nat.ceil (12 * (D : ℝ) / τ)
    P.prob (fun ω =>
      let A := B.filter (fun v => if h : v ∈ B then ω ⟨v, h⟩ = true else false)
      ¬ IsCutDense G A (d / 4)) ≤
      (B.card : ℝ) * Real.exp (-p * d * ((B.card : ℝ) - 1) / 32) +
      2 * Real.exp (-p * (B.card : ℝ) / 48) +
      ((M + 1 : ℝ) ^ D + (D : ℝ)) * 2 * Real.exp (-p ^ 2 * τ ^ 2 * (B.card : ℝ) / (2 * (D : ℝ))) := by
  classical
  intro P ε k_max D τ M
  have hN_card_pos : 0 < Fintype.card B := by rw [Fintype.card_coe]; omega
  have hεpos : 0 < ε := by dsimp [ε]; positivity
  have hε_le : ε ≤ 1 / 100 := by
    dsimp [ε]
    have hp2 : p ^ 2 ≤ 1 := by nlinarith
    have hd2 : d ^ 2 ≤ 1 := by nlinarith
    nlinarith
  have hk_le : (k_max : ℝ) ≤ 2 / ε ^ 2 := by
    have h1 : (k_max : ℝ) < 1 / ε ^ 2 + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : (1 : ℝ) ≤ 1 / ε ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    have h3 : 1 / ε ^ 2 + 1 / ε ^ 2 = 2 / ε ^ 2 := by ring
    linarith
  have hDpos : 0 < D := by dsimp [D]; omega
  have hτpos : 0 < τ := by dsimp [τ]; positivity
  have hMpos : 0 < M := Nat.ceil_pos.mpr (by positivity)
  have hM_ge : 12 * (D : ℝ) / τ ≤ (M : ℝ) := Nat.le_ceil _
  -- Frieze-Kannan rank-1 cut decomposition
  let W : B → B → ℝ := fun u v => if G.Adj u.1 v.1 then 1 else 0
  have hW01 : ∀ u v : B, 0 ≤ W u v ∧ W u v ≤ 1 := fun u v => by
    dsimp [W]; split_ifs <;> norm_num
  obtain ⟨c_fk, S_fk, T_fk, hc_fk, hE_fk⟩ := frieze_kannan_padded hN_card_pos hεpos W hW01
  have hE_fk_bound : ∀ X Y : Finset B,
      |∑ u ∈ X, ∑ v ∈ Y,
        ((if G.Adj u.1 v.1 then (1 : ℝ) else 0) -
          ∑ j : Fin k_max,
            c_fk j * (if u ∈ S_fk j then (1 : ℝ) else 0) * (if v ∈ T_fk j then (1 : ℝ) else 0))| ≤
      ε * (B.card : ℝ) ^ 2 := by
    intro X Y; simpa [W, Fintype.card_coe] using hE_fk X Y
  -- Feature map Φ : B → (Fin D → ℝ)
  let idx0 : Fin D := ⟨0, by dsimp [D]; omega⟩
  let idxS : Fin k_max → Fin D := fun j => ⟨1 + j.1, by dsimp [D]; omega⟩
  let idxT : Fin k_max → Fin D := fun j => ⟨1 + k_max + j.1, by dsimp [D]; omega⟩
  have hidxS_inj : Function.Injective idxS := fun j₁ j₂ h =>
    Fin.ext (by have := congrArg Fin.val h; dsimp [idxS] at this; omega)
  have hidxT_inj : Function.Injective idxT := fun j₁ j₂ h =>
    Fin.ext (by have := congrArg Fin.val h; dsimp [idxT] at this; omega)
  let Φ : B → Fin D → ℝ := fun v r =>
    if h0 : r.1 = 0 then 1
    else if h1 : r.1 < 1 + k_max then
      if v ∈ S_fk ⟨r.1 - 1, by omega⟩ then 1 else 0
    else if h2 : r.1 < 1 + 2 * k_max then
      if v ∈ T_fk ⟨r.1 - 1 - k_max, by omega⟩ then 1 else 0
    else 0
  have hΦ_0 : ∀ v : B, Φ v idx0 = 1 := fun v => by simp [Φ, idx0]
  have hΦ_S : ∀ v : B, ∀ j : Fin k_max, Φ v (idxS j) = if v ∈ S_fk j then 1 else 0 := by
    intro v j
    have h1 : (idxS j).1 ≠ 0 := by dsimp [idxS]; omega
    have h2 : (idxS j).1 < 1 + k_max := by dsimp [idxS]; omega
    have h3 : (⟨(idxS j).1 - 1, by omega⟩ : Fin k_max) = j := Fin.ext (by dsimp [idxS]; omega)
    dsimp only [Φ]
    rw [dif_neg h1, dif_pos h2, h3]
  have hΦ_T : ∀ v : B, ∀ j : Fin k_max, Φ v (idxT j) = if v ∈ T_fk j then 1 else 0 := by
    intro v j
    have h1 : (idxT j).1 ≠ 0 := by dsimp [idxT]; omega
    have h2 : ¬ (idxT j).1 < 1 + k_max := by dsimp [idxT]; omega
    have h3 : (idxT j).1 < 1 + 2 * k_max := by dsimp [idxT]; omega
    have h4 : (⟨(idxT j).1 - 1 - k_max, by omega⟩ : Fin k_max) = j :=
      Fin.ext (by dsimp [idxT]; omega)
    dsimp only [Φ]
    rw [dif_neg h1, dif_neg h2, dif_pos h3, h4]
  have hΦ01 : ∀ v : B, ∀ r : Fin D, 0 ≤ Φ v r ∧ Φ v r ≤ 1 := by
    intro v r; dsimp [Φ]; split_ifs <;> norm_num
  -- Combine probability bounds with deterministic implication
  have hdeg_size := cutDense_prob_deg_size G B hp hp1 hcd
  have hgrid_center := cutDense_prob_grid_center hN_card_pos hp hp1 hτpos hDpos (M := M) Φ hΦ01
  simp only [Fintype.card_coe] at hgrid_center
  let bad_deg : (B → Bool) → Prop := fun ω =>
    ∃ v ∈ B, ((G.neighborFinset v ∩
      B.filter (fun w => if h : w ∈ B then ω ⟨w, h⟩ = true else false)).card : ℝ) <
      (3 / 4) * p * d * ((B.card : ℝ) - 1)
  let bad_size : (B → Bool) → Prop := fun ω =>
    ((B.filter (fun w => if h : w ∈ B then ω ⟨w, h⟩ = true else false)).card : ℝ) <
      (3 / 4) * p * (B.card : ℝ) ∨
    (5 / 4) * p * (B.card : ℝ) <
      ((B.filter (fun w => if h : w ∈ B then ω ⟨w, h⟩ = true else false)).card : ℝ)
  let bad_grid : (B → Bool) → Prop := fun ω =>
    ∃ g : Fin D → Fin (M + 1),
      τ / 2 ≤ |(1 / (p * (B.card : ℝ))) *
          (∑ v : B, (if ω v = true then (1 : ℝ) else 0) * max 0 (vecDot (projGrid g) (Φ v))) -
        (1 / (B.card : ℝ)) * (∑ v : B, max 0 (vecDot (projGrid g) (Φ v)))|
  let bad_center : (B → Bool) → Prop := fun ω =>
    ∃ r : Fin D,
      τ / Real.sqrt (D : ℝ) ≤ |(1 / (p * (B.card : ℝ))) *
          (∑ v : B, (if ω v = true then (1 : ℝ) else 0) * Φ v r) -
        (1 / (B.card : ℝ)) * (∑ v : B, Φ v r)|
  have hdet : ∀ ω : B → Bool,
      ¬ IsCutDense G (B.filter (fun v => if h : v ∈ B then ω ⟨v, h⟩ = true else false)) (d / 4) →
      bad_deg ω ∨ bad_size ω ∨ bad_grid ω ∨ bad_center ω := by
    intro ω hnot
    by_contra hgood
    dsimp only [bad_deg, bad_size, bad_grid, bad_center] at hgood
    push Not at hgood
    rcases hgood with ⟨hdeg, hsize, hgrid, hcenter⟩
    exact hnot (cutDense_det_of_good G B hd hd1 hp hp1 hcd hN10 hNd rfl hk_le rfl rfl
      hMpos hM_ge c_fk S_fk T_fk hc_fk hE_fk_bound idx0 idxS idxT hidxS_inj hidxT_inj Φ
      hΦ_0 hΦ_S hΦ_T hΦ01 ω hdeg hsize hgrid hcenter)
  calc P.prob (fun ω =>
        ¬ IsCutDense G (B.filter (fun v => if h : v ∈ B then ω ⟨v, h⟩ = true else false)) (d / 4))
      ≤ P.prob (fun ω => bad_deg ω ∨ bad_size ω ∨ bad_grid ω ∨ bad_center ω) := P.prob_mono hdet
    _ ≤ P.prob bad_deg + P.prob (fun ω => bad_size ω ∨ bad_grid ω ∨ bad_center ω) :=
        P.prob_or_le _ _
    _ ≤ P.prob bad_deg + (P.prob bad_size + P.prob (fun ω => bad_grid ω ∨ bad_center ω)) := by
        gcongr; exact P.prob_or_le _ _
    _ ≤ P.prob bad_deg + (P.prob bad_size + (P.prob bad_grid + P.prob bad_center)) := by
        gcongr; exact P.prob_or_le _ _
    _ ≤ (B.card : ℝ) * Real.exp (-p * d * ((B.card : ℝ) - 1) / 32) +
        2 * Real.exp (-p * (B.card : ℝ) / 48) +
        ((M + 1 : ℝ) ^ D + (D : ℝ)) * 2 * Real.exp (-p ^ 2 * τ ^ 2 * (B.card : ℝ) / (2 * (D : ℝ))) := by
        linarith [hdeg_size.1, hdeg_size.2, hgrid_center]

end CutDensityInheritance

/-
## 4. Sparsity of Random Edge-Sampled Subgraphs (`gnqlem`)
-/

section GnqSparse

open Classical in
/-- `G` is `(ε, γ)`-sparse if every nonempty subset `X` of vertices induces at most
`γ * |X|^(2 - ε)` edges. -/
def IsEpsGammaSparse {V : Type*} [Fintype V] (G : SimpleGraph V) (ε γ : ℝ) : Prop :=
  ∀ X : Finset V, X.Nonempty →
    ((inducedSubgraph G (X : Set V)).edgeFinset.card : ℝ) ≤ γ * (X.card : ℝ) ^ (2 - ε)

open Classical in
/-- Random edge-sampled subgraph of `G`: keeps edge `e ∈ G.edgeFinset` iff `ω ⟨e, he⟩ = true`. -/
def edgeSampleGraph {V : Type*} [Fintype V] (G : SimpleGraph V)
    (ω : G.edgeFinset → Bool) : SimpleGraph V where
  Adj u v := ∃ h : s(u, v) ∈ G.edgeFinset, ω ⟨s(u, v), h⟩ = true
  symm := ⟨fun _ _ ⟨h, hω⟩ => by
    refine ⟨by rwa [Sym2.eq_swap], ?_⟩
    convert hω using 2
    exact Subtype.ext Sym2.eq_swap⟩
  loopless := ⟨fun v ⟨h, _⟩ => by
    rw [SimpleGraph.mem_edgeFinset] at h
    exact G.loopless.irrefl v h⟩

open Classical in
lemma edgeSampleGraph_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    (ω : G.edgeFinset → Bool) : edgeSampleGraph G ω ≤ G :=
  fun _ _ ⟨h, _⟩ => (SimpleGraph.mem_edgeFinset).mp h

/-- Elementary binomial upper bound: `C(n, v) ≤ (e * n / v)^v` for `v > 0`. -/
lemma choose_le_exp_mul_div_pow (n v : ℕ) (hv : 0 < v) :
    (n.choose v : ℝ) ≤ (Real.exp 1 * (n : ℝ) / (v : ℝ)) ^ v := by
  have hvR : (0 : ℝ) < (v : ℝ) := Nat.cast_pos.mpr hv
  have hfact_pos : (0 : ℝ) < (v.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos v)
  have hchoose_le : (n.choose v : ℝ) ≤ (n : ℝ) ^ v / (v.factorial : ℝ) := by
    rw [le_div_iff₀ hfact_pos]
    have hnat : n.choose v * v.factorial ≤ n ^ v := by
      rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.descFactorial_le_pow n v
    exact_mod_cast hnat
  have hpow_le_exp : (v : ℝ) ^ v / (v.factorial : ℝ) ≤ (Real.exp 1) ^ v := by
    have hsum : (v : ℝ) ^ v / (v.factorial : ℝ) ≤
        ∑ i ∈ Finset.range (v + 1), (v : ℝ) ^ i / (i.factorial : ℝ) :=
      Finset.single_le_sum (f := fun i => (v : ℝ) ^ i / (i.factorial : ℝ))
        (fun i _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self v))
    have hexp : ∑ i ∈ Finset.range (v + 1), (v : ℝ) ^ i / (i.factorial : ℝ) ≤ Real.exp (v : ℝ) :=
      Real.sum_le_exp_of_nonneg (Nat.cast_nonneg v) (v + 1)
    have hexp_eq : Real.exp (v : ℝ) = (Real.exp 1) ^ v := by
      rw [← Real.exp_nat_mul, mul_one]
    linarith
  calc (n.choose v : ℝ)
      ≤ (n : ℝ) ^ v / (v.factorial : ℝ) := hchoose_le
    _ = ((v : ℝ) ^ v / (v.factorial : ℝ)) * ((n : ℝ) / (v : ℝ)) ^ v := by
        rw [div_pow]
        have hvpow : (v : ℝ) ^ v ≠ 0 := pow_ne_zero v (ne_of_gt hvR)
        field_simp
    _ ≤ (Real.exp 1) ^ v * ((n : ℝ) / (v : ℝ)) ^ v :=
        mul_le_mul_of_nonneg_right hpow_le_exp (by positivity)
    _ = (Real.exp 1 * (n : ℝ) / (v : ℝ)) ^ v := by
        rw [← mul_pow, mul_div_assoc]

open Classical in
private lemma induced_edgeFinset_card_le_half_sq {V : Type*} [Fintype V]
    (G : SimpleGraph V) (X : Finset V) :
    ((inducedSubgraph G (X : Set V)).edgeFinset.card : ℝ) ≤ (X.card : ℝ) ^ 2 / 2 := by
  have h1 := cutEdges_self_eq_twice_induced G X
  have h2 := cutEdges_le_mul G X X
  have hnat : 2 * (inducedSubgraph G (X : Set V)).edgeFinset.card ≤ X.card * X.card := by omega
  have h3 : (2 : ℝ) * ((inducedSubgraph G (X : Set V)).edgeFinset.card : ℝ) ≤
      (X.card : ℝ) * (X.card : ℝ) := by exact_mod_cast hnat
  nlinarith

open Classical in
private lemma induced_edgeSample_card_eq_sum {V : Type*} [Fintype V]
    (G : SimpleGraph V) (X : Finset V) (ω : G.edgeFinset → Bool) :
    ((inducedSubgraph (edgeSampleGraph G ω) (X : Set V)).edgeFinset.card : ℝ) =
      ∑ e : G.edgeFinset, if (∀ w ∈ e.1, w ∈ X) ∧ ω e = true then (1 : ℝ) else 0 := by
  have hiff : ∀ e : Sym2 V,
      e ∈ (inducedSubgraph (edgeSampleGraph G ω) (X : Set V)).edgeFinset ↔
        ∃ h : e ∈ G.edgeFinset, (∀ w ∈ e, w ∈ X) ∧ ω ⟨e, h⟩ = true := by
    intro e
    induction e using Sym2.ind with
    | _ u v =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
      change (u ∈ (X : Set V) ∧ v ∈ (X : Set V) ∧
          ∃ h : s(u, v) ∈ G.edgeFinset, ω ⟨s(u, v), h⟩ = true) ↔
        ∃ h : s(u, v) ∈ G.edgeFinset, (∀ w ∈ s(u, v), w ∈ X) ∧ ω ⟨s(u, v), h⟩ = true
      simp only [Finset.mem_coe, Sym2.mem_iff]
      constructor
      · rintro ⟨hu, hv, h, hω⟩
        refine ⟨h, fun w hw => ?_, hω⟩
        rcases hw with rfl | rfl <;> assumption
      · rintro ⟨h, hall, hω⟩
        exact ⟨hall u (Or.inl rfl), hall v (Or.inr rfl), h, hω⟩
  have hcard : (inducedSubgraph (edgeSampleGraph G ω) (X : Set V)).edgeFinset.card =
      (Finset.univ.filter (fun e : G.edgeFinset => (∀ w ∈ e.1, w ∈ X) ∧ ω e = true)).card := by
    refine Finset.card_bij
      (fun e he => ⟨e, (hiff e).mp he |>.1⟩) ?_ ?_ ?_
    · intro e he
      rcases (hiff e).mp he with ⟨h, hall, hω⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hall, hω⟩
    · intro e₁ _ e₂ _ h
      exact congrArg Subtype.val h
    · intro e he
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
      exact ⟨e.1, (hiff e.1).mpr ⟨e.2, he.1, he.2⟩, rfl⟩
  rw [hcard, Finset.card_filter]
  push_cast
  rfl

open Classical in
private lemma induced_host_card_eq_sum {V : Type*} [Fintype V]
    (G : SimpleGraph V) (X : Finset V) :
    ((inducedSubgraph G (X : Set V)).edgeFinset.card : ℝ) =
      ∑ e : G.edgeFinset, if ∀ w ∈ e.1, w ∈ X then (1 : ℝ) else 0 := by
  have hiff : ∀ e : Sym2 V,
      e ∈ (inducedSubgraph G (X : Set V)).edgeFinset ↔
        e ∈ G.edgeFinset ∧ ∀ w ∈ e, w ∈ X := by
    intro e
    induction e using Sym2.ind with
    | _ u v =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
        SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
      change (u ∈ (X : Set V) ∧ v ∈ (X : Set V) ∧ G.Adj u v) ↔
        G.Adj u v ∧ ∀ w ∈ s(u, v), w ∈ X
      simp only [Finset.mem_coe, Sym2.mem_iff]
      constructor
      · rintro ⟨hu, hv, hadj⟩
        refine ⟨hadj, fun w hw => ?_⟩
        rcases hw with rfl | rfl <;> assumption
      · rintro ⟨hadj, hall⟩
        exact ⟨hall u (Or.inl rfl), hall v (Or.inr rfl), hadj⟩
  have hcard : (inducedSubgraph G (X : Set V)).edgeFinset.card =
      (Finset.univ.filter (fun e : G.edgeFinset => ∀ w ∈ e.1, w ∈ X)).card := by
    refine Finset.card_bij (fun e he => ⟨e, ((hiff e).mp he).1⟩) ?_ ?_ ?_
    · intro e he
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ((hiff e).mp he).2
    · intro e₁ _ e₂ _ h
      exact congrArg Subtype.val h
    · intro e he
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
      exact ⟨e.1, (hiff e.1).mpr ⟨e.2, he⟩, rfl⟩
  rw [hcard, Finset.card_filter]
  push_cast
  rfl

private lemma exp_one_div_hundred_le : Real.exp 1 / 100 ≤ Real.exp (-2) := by
  have he3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hpow : Real.exp 3 < 100 := by
    have h1 : Real.exp 3 = (Real.exp 1) ^ 3 := by
      have : (3 : ℝ) = (3 : ℕ) * (1 : ℝ) := by norm_num
      rw [this, Real.exp_nat_mul]
    rw [h1]
    have he0 : 0 < Real.exp 1 := Real.exp_pos 1
    nlinarith [sq_nonneg (Real.exp 1)]
  rw [Real.exp_neg, div_le_iff₀ (by norm_num : (0 : ℝ) < 100),
    inv_mul_eq_div, le_div_iff₀ (Real.exp_pos 2)]
  have hmul : Real.exp 1 * Real.exp 2 = Real.exp 3 := by rw [← Real.exp_add]; norm_num
  linarith

open Classical in
/-- Single-subset Chernoff tail bound for `prob_gnq_sparse`. -/
private lemma prob_gnq_single_set {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hn : 0 < Fintype.card V)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hq : q ≤ (Fintype.card V : ℝ) ^ (-(1 : ℝ) / 25))
    {v : ℕ} (hv1 : 1 ≤ v) (hvn : v ≤ Fintype.card V)
    (X : Finset V) (hXcard : X.card = v) :
    let P := bernProb G.edgeFinset (fun _ => q) (fun _ => hq0) (fun _ => hq1)
    let n : ℝ := (Fintype.card V : ℝ)
    let t : ℝ := 50 * (v : ℝ) ^ (2 - (1 : ℝ) / 25)
    P.prob (fun ω => t < ((inducedSubgraph (edgeSampleGraph G ω) (X : Set V)).edgeFinset.card : ℝ)) ≤
      (Real.exp (-2) * ((v : ℝ) / n) ^ ((1 : ℝ) / 25)) ^ t := by
  intro P n t
  have hn_pos : 0 < n := Nat.cast_pos.mpr hn
  have hv_pos : (0 : ℝ) < (v : ℝ) := Nat.cast_pos.mpr (by omega)
  have hvnR : (v : ℝ) ≤ n := Nat.cast_le.mpr hvn
  have ht_pos : 0 < t := by dsimp [t]; positivity
  have hrhs_nn : 0 ≤ (Real.exp (-2) * ((v : ℝ) / n) ^ ((1 : ℝ) / 25)) ^ t :=
    Real.rpow_nonneg (by positivity) t
  set mX : ℝ := ((inducedSubgraph G (X : Set V)).edgeFinset.card : ℝ)
  -- Degenerate case `q = 0` or `mX = 0`: probability is 0
  by_cases hqm : q = 0 ∨ mX = 0
  · have hzero : P.prob (fun ω =>
        t < ((inducedSubgraph (edgeSampleGraph G ω) (X : Set V)).edgeFinset.card : ℝ)) = 0 := by
      unfold ProdProb.prob
      refine Finset.sum_eq_zero fun ω hω => ?_
      have hgt : t < ((inducedSubgraph (edgeSampleGraph G ω) (X : Set V)).edgeFinset.card : ℝ) :=
        (Finset.mem_filter.mp hω).2
      rcases hqm with hq_eq | hm_eq
      · have hpos_card : 0 < (inducedSubgraph (edgeSampleGraph G ω) (X : Set V)).edgeFinset.card := by
          have : (0 : ℝ) < ((inducedSubgraph (edgeSampleGraph G ω) (X : Set V)).edgeFinset.card : ℝ) :=
            lt_trans ht_pos hgt
          exact_mod_cast this
        obtain ⟨e, he⟩ := Finset.card_pos.mp hpos_card
        have heG : ∃ h : e ∈ G.edgeFinset, ω ⟨e, h⟩ = true := by
          induction e using Sym2.ind with
          | _ a b =>
            rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
            exact he.2.2
        rcases heG with ⟨hG, hωtrue⟩
        unfold ProdProb.weight
        refine Finset.prod_eq_zero (Finset.mem_univ ⟨e, hG⟩) ?_
        simp [P, bernProb, hωtrue, hq_eq]
      · exfalso
        have hle : (inducedSubgraph (edgeSampleGraph G ω) (X : Set V)).edgeFinset.card ≤
            (inducedSubgraph G (X : Set V)).edgeFinset.card := by
          refine Finset.card_le_card fun e he => ?_
          rw [SimpleGraph.mem_edgeFinset] at he ⊢
          induction e using Sym2.ind with
          | _ a b =>
            rw [SimpleGraph.mem_edgeSet] at he ⊢
            exact ⟨he.1, he.2.1, edgeSampleGraph_le G ω he.2.2⟩
        have hleR : ((inducedSubgraph (edgeSampleGraph G ω) (X : Set V)).edgeFinset.card : ℝ) ≤ mX :=
          Nat.cast_le.mpr hle
        linarith
    rw [hzero]
    exact hrhs_nn
  push Not at hqm
  have hq_pos : 0 < q := lt_of_le_of_ne hq0 (Ne.symm hqm.1)
  have hm_pos : 0 < mX := lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm hqm.2)
  -- Apply `chernoff_upper_large` to edge indicators
  let Xe : G.edgeFinset → Bool → ℝ := fun e b =>
    if (∀ w ∈ e.1, w ∈ X) ∧ b = true then 1 else 0
  have hXe01 : ∀ e b, 0 ≤ Xe e b ∧ Xe e b ≤ 1 := fun e b => by
    dsimp [Xe]; split_ifs <;> norm_num
  have hsum_Xe : ∀ ω : G.edgeFinset → Bool,
      ∑ e : G.edgeFinset, Xe e (ω e) =
        ((inducedSubgraph (edgeSampleGraph G ω) (X : Set V)).edgeFinset.card : ℝ) := by
    intro ω
    exact (induced_edgeSample_card_eq_sum G X ω).symm
  have hμ_eq : ∑ e : G.edgeFinset, ∑ b : Bool, P.pmf e b * Xe e b = q * mX := by
    have hinner : ∀ e : G.edgeFinset, ∑ b : Bool, P.pmf e b * Xe e b =
        q * (if ∀ w ∈ e.1, w ∈ X then (1 : ℝ) else 0) := by
      intro e
      simp only [P, bernProb, Xe, Fintype.sum_bool]
      by_cases h : ∀ w ∈ e.1, w ∈ X <;> simp [h]
    simp_rw [hinner, ← Finset.mul_sum]
    rw [← induced_host_card_eq_sum G X]
  have hμ_pos : 0 < q * mX := mul_pos hq_pos hm_pos
  have hm_le : mX ≤ (v : ℝ) ^ 2 / 2 := by
    rw [← hXcard]
    exact induced_edgeFinset_card_le_half_sq G X
  have hratio_le : Real.exp 1 * (q * mX) / t ≤ Real.exp (-2) * ((v : ℝ) / n) ^ ((1 : ℝ) / 25) := by
    have ht_eq : t = 50 * (v : ℝ) ^ 2 * (v : ℝ) ^ (-(1 : ℝ) / 25) := by
      dsimp [t]
      have hadd : (2 : ℝ) - 1 / 25 = (2 : ℝ) + (-(1 : ℝ) / 25) := by ring
      rw [hadd, Real.rpow_add hv_pos, Real.rpow_two]
      ring
    have hqm_le : q * mX ≤ n ^ (-(1 : ℝ) / 25) * ((v : ℝ) ^ 2 / 2) :=
      mul_le_mul hq hm_le (le_of_lt hm_pos) (Real.rpow_nonneg (le_of_lt hn_pos) _)
    have hrpow_div : n ^ (-(1 : ℝ) / 25) / (v : ℝ) ^ (-(1 : ℝ) / 25) =
        ((v : ℝ) / n) ^ ((1 : ℝ) / 25) := by
      have hneg1 : -(1 : ℝ) / 25 = -((1 : ℝ) / 25) := by ring
      rw [hneg1, Real.rpow_neg (le_of_lt hn_pos), Real.rpow_neg (le_of_lt hv_pos),
        div_inv_eq_mul, inv_mul_eq_div, Real.div_rpow (le_of_lt hv_pos) (le_of_lt hn_pos)]
    calc Real.exp 1 * (q * mX) / t
        ≤ Real.exp 1 * (n ^ (-(1 : ℝ) / 25) * ((v : ℝ) ^ 2 / 2)) / t := by
          gcongr
      _ = (Real.exp 1 / 100) * (n ^ (-(1 : ℝ) / 25) / (v : ℝ) ^ (-(1 : ℝ) / 25)) := by
          rw [ht_eq]
          have hv2 : (v : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hv_pos)
          have hvr : (v : ℝ) ^ (-(1 : ℝ) / 25) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hv_pos _)
          field_simp
          ring
      _ = (Real.exp 1 / 100) * ((v : ℝ) / n) ^ ((1 : ℝ) / 25) := by rw [hrpow_div]
      _ ≤ Real.exp (-2) * ((v : ℝ) / n) ^ ((1 : ℝ) / 25) :=
          mul_le_mul_of_nonneg_right exp_one_div_hundred_le (Real.rpow_nonneg (by positivity) _)
  have hμt : q * mX ≤ t := by
    have hvn1 : (v : ℝ) / n ≤ 1 := (div_le_one hn_pos).mpr hvnR
    have hr1 : ((v : ℝ) / n) ^ ((1 : ℝ) / 25) ≤ 1 :=
      Real.rpow_le_one (by positivity) hvn1 (by norm_num)
    have he2 : Real.exp (-2) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    have h1le_e : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
    have hmul1 : q * mX / t ≤ Real.exp 1 * (q * mX) / t := by
      have : 1 * (q * mX) ≤ Real.exp 1 * (q * mX) :=
        mul_le_mul_of_nonneg_right h1le_e (le_of_lt hμ_pos)
      simpa using div_le_div_of_nonneg_right this (le_of_lt ht_pos)
    have hle1 : q * mX / t ≤ 1 :=
      le_trans hmul1 (le_trans hratio_le (by nlinarith [Real.exp_pos (-2)]))
    exact (div_le_one ht_pos).mp hle1
  have hch := P.chernoff_upper_large Xe hXe01 (t := t) (by rwa [hμ_eq]) (by rwa [hμ_eq])
  rw [hμ_eq] at hch
  calc P.prob (fun ω => t < ((inducedSubgraph (edgeSampleGraph G ω) (X : Set V)).edgeFinset.card : ℝ))
      ≤ P.prob (fun ω => t ≤ ∑ e : G.edgeFinset, Xe e (ω e)) :=
        P.prob_mono fun ω hω => by rw [hsum_Xe ω]; exact le_of_lt hω
    _ ≤ (Real.exp 1 * (q * mX) / t) ^ t := hch
    _ ≤ (Real.exp (-2) * ((v : ℝ) / n) ^ ((1 : ℝ) / 25)) ^ t :=
        Real.rpow_le_rpow (by positivity) hratio_le (le_of_lt ht_pos)

/-- Pure real-analytic estimate bounding the union-bound contribution of subsets of size `v`
with `v^(1/25) > 100` in `prob_gnq_sparse`. -/
private lemma gnq_term_le {n v : ℕ} (hv1 : 1 ≤ v) (hvn : v ≤ n)
    (hv_large : 100 < (v : ℝ) ^ ((1 : ℝ) / 25)) :
    let t : ℝ := 50 * (v : ℝ) ^ (2 - (1 : ℝ) / 25)
    (n.choose v : ℝ) * (Real.exp (-2) * ((v : ℝ) / (n : ℝ)) ^ ((1 : ℝ) / 25)) ^ t ≤
      (n : ℝ) ^ (-(3 : ℝ) / 2) + Real.exp (-Real.sqrt (n : ℝ)) := by
  intro t
  have hv_pos : (0 : ℝ) < (v : ℝ) := Nat.cast_pos.mpr (by omega)
  have hv1R : (1 : ℝ) ≤ (v : ℝ) := Nat.one_le_cast.mpr hv1
  have hvnR : (v : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hvn
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le hv_pos hvnR
  have hn1R : (1 : ℝ) ≤ (n : ℝ) := le_trans hv1R hvnR
  have hv_gt100 : (100 : ℝ) < (v : ℝ) := by
    by_contra hle
    push Not at hle
    have h1 : (v : ℝ) ^ ((1 : ℝ) / 25) ≤ (v : ℝ) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hv1R (by norm_num)
    rw [Real.rpow_one] at h1
    linarith
  have ht_ge : 50 * (v : ℝ) ≤ t := by
    dsimp [t]
    have hsplit : (2 : ℝ) - 1 / 25 = (1 : ℝ) + 24 / 25 := by ring
    rw [hsplit, Real.rpow_add hv_pos, Real.rpow_one]
    have hge1 : (1 : ℝ) ≤ (v : ℝ) ^ ((24 : ℝ) / 25) := Real.one_le_rpow hv1R (by norm_num)
    nlinarith
  have ht_pos : 0 < t := by linarith
  have hvn_pos : 0 < (v : ℝ) / (n : ℝ) := div_pos hv_pos hn_pos
  have hvn_le1 : (v : ℝ) / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr hvnR
  -- Rewrite the product using `choose_le_exp_mul_div_pow`
  have hchoose := choose_le_exp_mul_div_pow n v (by omega)
  have h1 : (Real.exp 1 * (n : ℝ) / (v : ℝ)) ^ v =
      Real.exp (v : ℝ) * ((v : ℝ) / (n : ℝ)) ^ (-(v : ℝ)) := by
    rw [mul_div_assoc, mul_pow, ← Real.exp_nat_mul, mul_one, ← Real.rpow_natCast,
      Real.rpow_neg (le_of_lt hvn_pos), ← Real.inv_rpow (le_of_lt hvn_pos), inv_div]
  have h2 : (Real.exp (-2) * ((v : ℝ) / (n : ℝ)) ^ ((1 : ℝ) / 25)) ^ t =
      Real.exp (-2 * t) * ((v : ℝ) / (n : ℝ)) ^ (t / 25) := by
    rw [Real.mul_rpow (le_of_lt (Real.exp_pos _)) (Real.rpow_nonneg (le_of_lt hvn_pos) _),
      ← Real.exp_mul, ← Real.rpow_mul (le_of_lt hvn_pos)]
    congr 2; ring
  have hprod : (n.choose v : ℝ) * (Real.exp (-2) * ((v : ℝ) / (n : ℝ)) ^ ((1 : ℝ) / 25)) ^ t ≤
      Real.exp (-(v : ℝ)) * ((v : ℝ) / (n : ℝ)) ^ (v : ℝ) := by
    calc (n.choose v : ℝ) * (Real.exp (-2) * ((v : ℝ) / (n : ℝ)) ^ ((1 : ℝ) / 25)) ^ t
        ≤ (Real.exp 1 * (n : ℝ) / (v : ℝ)) ^ v *
            (Real.exp (-2) * ((v : ℝ) / (n : ℝ)) ^ ((1 : ℝ) / 25)) ^ t :=
          mul_le_mul_of_nonneg_right hchoose (Real.rpow_nonneg (by positivity) _)
      _ = (Real.exp (v : ℝ) * Real.exp (-2 * t)) *
            (((v : ℝ) / (n : ℝ)) ^ (-(v : ℝ)) * ((v : ℝ) / (n : ℝ)) ^ (t / 25)) := by
          rw [h1, h2]; ring
      _ = Real.exp ((v : ℝ) - 2 * t) * ((v : ℝ) / (n : ℝ)) ^ (t / 25 - (v : ℝ)) := by
          rw [← Real.exp_add, ← Real.rpow_add hvn_pos]
          congr 2 <;> ring
      _ ≤ Real.exp (-(v : ℝ)) * ((v : ℝ) / (n : ℝ)) ^ (v : ℝ) := by
          have hexp_le : Real.exp ((v : ℝ) - 2 * t) ≤ Real.exp (-(v : ℝ)) :=
            Real.exp_le_exp.mpr (by linarith)
          have hrpow_le : ((v : ℝ) / (n : ℝ)) ^ (t / 25 - (v : ℝ)) ≤
              ((v : ℝ) / (n : ℝ)) ^ (v : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge hvn_pos hvn_le1 (by linarith)
          exact mul_le_mul hexp_le hrpow_le (Real.rpow_nonneg (le_of_lt hvn_pos) _)
            (le_of_lt (Real.exp_pos _))
  -- Split into `v ≤ √n` vs `√n < v`
  by_cases hvs : (v : ℝ) ≤ Real.sqrt (n : ℝ)
  · have hexp_le1 : Real.exp (-(v : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hdiv_le : (v : ℝ) / (n : ℝ) ≤ (n : ℝ) ^ (-(1 : ℝ) / 2) := by
      calc (v : ℝ) / (n : ℝ) ≤ Real.sqrt (n : ℝ) / (n : ℝ) :=
            div_le_div_of_nonneg_right hvs (le_of_lt hn_pos)
        _ = (n : ℝ) ^ ((1 : ℝ) / 2) / (n : ℝ) ^ (1 : ℝ) := by
            rw [Real.sqrt_eq_rpow, Real.rpow_one]
        _ = (n : ℝ) ^ (-(1 : ℝ) / 2) := by
            rw [← Real.rpow_sub hn_pos]
            congr 1; ring
    have hrpow_le : ((v : ℝ) / (n : ℝ)) ^ (v : ℝ) ≤ (n : ℝ) ^ (-(3 : ℝ) / 2) := by
      calc ((v : ℝ) / (n : ℝ)) ^ (v : ℝ)
          ≤ ((n : ℝ) ^ (-(1 : ℝ) / 2)) ^ (v : ℝ) :=
            Real.rpow_le_rpow (le_of_lt hvn_pos) hdiv_le (le_of_lt hv_pos)
        _ = (n : ℝ) ^ (-(v : ℝ) / 2) := by
            rw [← Real.rpow_mul (le_of_lt hn_pos)]
            congr 1; ring
        _ ≤ (n : ℝ) ^ (-(3 : ℝ) / 2) :=
            Real.rpow_le_rpow_of_exponent_le hn1R (by linarith)
    have hle : Real.exp (-(v : ℝ)) * ((v : ℝ) / (n : ℝ)) ^ (v : ℝ) ≤ (n : ℝ) ^ (-(3 : ℝ) / 2) := by
      calc Real.exp (-(v : ℝ)) * ((v : ℝ) / (n : ℝ)) ^ (v : ℝ)
          ≤ 1 * (n : ℝ) ^ (-(3 : ℝ) / 2) :=
            mul_le_mul hexp_le1 hrpow_le (Real.rpow_nonneg (le_of_lt hvn_pos) _) zero_le_one
        _ = (n : ℝ) ^ (-(3 : ℝ) / 2) := one_mul _
    linarith [hprod, hle, Real.exp_pos (-Real.sqrt (n : ℝ))]
  · push Not at hvs
    have hexp_le : Real.exp (-(v : ℝ)) ≤ Real.exp (-Real.sqrt (n : ℝ)) :=
      Real.exp_le_exp.mpr (by linarith)
    have hrpow_le1 : ((v : ℝ) / (n : ℝ)) ^ (v : ℝ) ≤ 1 :=
      Real.rpow_le_one (le_of_lt hvn_pos) hvn_le1 (le_of_lt hv_pos)
    have hle : Real.exp (-(v : ℝ)) * ((v : ℝ) / (n : ℝ)) ^ (v : ℝ) ≤
        Real.exp (-Real.sqrt (n : ℝ)) := by
      calc Real.exp (-(v : ℝ)) * ((v : ℝ) / (n : ℝ)) ^ (v : ℝ)
          ≤ Real.exp (-Real.sqrt (n : ℝ)) * 1 :=
            mul_le_mul hexp_le hrpow_le1 (Real.rpow_nonneg (le_of_lt hvn_pos) _)
              (le_of_lt (Real.exp_pos _))
        _ = Real.exp (-Real.sqrt (n : ℝ)) := mul_one _
    have hrnn : 0 ≤ (n : ℝ) ^ (-(3 : ℝ) / 2) := Real.rpow_nonneg (le_of_lt hn_pos) _
    linarith [hprod, hle, hrnn]

open Classical in
/-- **`gnqlem` (Sparsity of `G_{n, q}` / random edge-sampled subgraphs)**:
Given any host graph `G` on `n = |V| ≥ 1` vertices and edge-retention probability
`0 ≤ q ≤ n^(-1/25)`, the random subgraph `edgeSampleGraph G ω` keeping each edge of `G`
independently with probability `q` is `(1/25, 50)`-sparse except with probability at most
`n * (n^(-3/2) + exp(-√n))`. -/
theorem prob_gnq_sparse {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hn : 0 < Fintype.card V)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hq : q ≤ (Fintype.card V : ℝ) ^ (-(1 : ℝ) / 25)) :
    let P := bernProb G.edgeFinset (fun _ => q) (fun _ => hq0) (fun _ => hq1)
    P.prob (fun ω => ¬ IsEpsGammaSparse (edgeSampleGraph G ω) (1 / 25) 50) ≤
      (Fintype.card V : ℝ) *
        ((Fintype.card V : ℝ) ^ (-(3 : ℝ) / 2) + Real.exp (-Real.sqrt (Fintype.card V : ℝ))) := by
  intro P
  set n : ℕ := Fintype.card V
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hterm_nn : 0 ≤ (n : ℝ) ^ (-(3 : ℝ) / 2) + Real.exp (-Real.sqrt (n : ℝ)) :=
    add_nonneg (Real.rpow_nonneg (le_of_lt hn_pos) _) (le_of_lt (Real.exp_pos _))
  -- Union bound over subset sizes `v ∈ {1, ..., n}`
  let Ev : ℕ → (G.edgeFinset → Bool) → Prop := fun v ω =>
    ∃ X ∈ Finset.powersetCard v (Finset.univ : Finset V),
      50 * (v : ℝ) ^ (2 - (1 : ℝ) / 25) <
        ((inducedSubgraph (edgeSampleGraph G ω) (X : Set V)).edgeFinset.card : ℝ)
  have himp : ∀ ω : G.edgeFinset → Bool,
      ¬ IsEpsGammaSparse (edgeSampleGraph G ω) (1 / 25) 50 →
        ∃ v ∈ Finset.Icc 1 n, Ev v ω := by
    intro ω hnot
    unfold IsEpsGammaSparse at hnot
    push Not at hnot
    rcases hnot with ⟨X, hXne, hXgt⟩
    refine ⟨X.card, Finset.mem_Icc.mpr ⟨Finset.one_le_card.mpr hXne, ?_⟩,
      X, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ X, rfl⟩, hXgt⟩
    simpa [n] using Finset.card_le_univ X
  have hprob_v : ∀ v ∈ Finset.Icc 1 n,
      P.prob (Ev v) ≤ (n : ℝ) ^ (-(3 : ℝ) / 2) + Real.exp (-Real.sqrt (n : ℝ)) := by
    intro v hv
    rcases Finset.mem_Icc.mp hv with ⟨hv1, hvn⟩
    have hv_pos : (0 : ℝ) < (v : ℝ) := Nat.cast_pos.mpr (by omega)
    by_cases hv_small : (v : ℝ) ^ ((1 : ℝ) / 25) ≤ 100
    · -- Deterministic sparsity for small `v`: `e(X) ≤ v^2 / 2 ≤ 50 * v^(2 - 1/25)`
      have hfalse : ∀ ω : G.edgeFinset → Bool, ¬ Ev v ω := by
        intro ω ⟨X, hXmem, hXgt⟩
        have hXcard : X.card = v := (Finset.mem_powersetCard.mp hXmem).2
        have hle1 : ((inducedSubgraph (edgeSampleGraph G ω) (X : Set V)).edgeFinset.card : ℝ) ≤
            (v : ℝ) ^ 2 / 2 := by
          rw [← hXcard]
          exact induced_edgeFinset_card_le_half_sq (edgeSampleGraph G ω) X
        have hle2 : (v : ℝ) ^ 2 / 2 ≤ 50 * (v : ℝ) ^ (2 - (1 : ℝ) / 25) := by
          have hpow : (v : ℝ) ^ 2 =
              (v : ℝ) ^ ((1 : ℝ) / 25) * (v : ℝ) ^ (2 - (1 : ℝ) / 25) := by
            rw [← Real.rpow_add hv_pos]
            have : (1 : ℝ) / 25 + (2 - (1 : ℝ) / 25) = (2 : ℝ) := by ring
            rw [this, Real.rpow_two]
          rw [hpow]
          have hnn : 0 ≤ (v : ℝ) ^ (2 - (1 : ℝ) / 25) := Real.rpow_nonneg (le_of_lt hv_pos) _
          nlinarith
        linarith
      calc P.prob (Ev v) ≤ P.prob (fun _ => False) := P.prob_mono fun ω h => (hfalse ω h).elim
        _ = 0 := by simp [ProdProb.prob]
        _ ≤ (n : ℝ) ^ (-(3 : ℝ) / 2) + Real.exp (-Real.sqrt (n : ℝ)) := hterm_nn
    · -- Large `v`: union bound over `C(n, v)` subsets + `prob_gnq_single_set` + `gnq_term_le`
      push Not at hv_small
      set t : ℝ := 50 * (v : ℝ) ^ (2 - (1 : ℝ) / 25)
      calc P.prob (Ev v)
          ≤ ∑ X ∈ Finset.powersetCard v (Finset.univ : Finset V),
              P.prob (fun ω =>
                t < ((inducedSubgraph (edgeSampleGraph G ω) (X : Set V)).edgeFinset.card : ℝ)) :=
            P.prob_exists_finset_le _ _
        _ ≤ ∑ _X ∈ Finset.powersetCard v (Finset.univ : Finset V),
              (Real.exp (-2) * ((v : ℝ) / (n : ℝ)) ^ ((1 : ℝ) / 25)) ^ t :=
            Finset.sum_le_sum fun X hX =>
              prob_gnq_single_set G hn hq0 hq1 hq hv1 hvn X (Finset.mem_powersetCard.mp hX).2
        _ = (n.choose v : ℝ) * (Real.exp (-2) * ((v : ℝ) / (n : ℝ)) ^ ((1 : ℝ) / 25)) ^ t := by
            simp [Finset.card_powersetCard, Finset.card_univ, n]
        _ ≤ (n : ℝ) ^ (-(3 : ℝ) / 2) + Real.exp (-Real.sqrt (n : ℝ)) :=
            gnq_term_le hv1 hvn hv_small
  calc P.prob (fun ω => ¬ IsEpsGammaSparse (edgeSampleGraph G ω) (1 / 25) 50)
      ≤ P.prob (fun ω => ∃ v ∈ Finset.Icc 1 n, Ev v ω) := P.prob_mono himp
    _ ≤ ∑ v ∈ Finset.Icc 1 n, P.prob (Ev v) := P.prob_exists_finset_le _ _
    _ ≤ ∑ _v ∈ Finset.Icc 1 n,
          ((n : ℝ) ^ (-(3 : ℝ) / 2) + Real.exp (-Real.sqrt (n : ℝ))) :=
        Finset.sum_le_sum hprob_v
    _ = (n : ℝ) * ((n : ℝ) ^ (-(3 : ℝ) / 2) + Real.exp (-Real.sqrt (n : ℝ))) := by
        simp [Nat.card_Icc]; ring

end GnqSparse

end Erdos184
