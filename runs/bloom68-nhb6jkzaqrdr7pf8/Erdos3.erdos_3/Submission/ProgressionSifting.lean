import Submission.LocalBogolyubov
import Submission.CoprimeCyclicEmbedding

/-!
# Progression-Length Sifting and Exact Vanishing Identities on Finite Abelian Groups

This module formalizes the $V$-step arithmetic progression functionals $\Lambda_{j, V}$ and dual
functions $W_{j, V}$ on a finite abelian group $G$, together with:

1. **Zero-Boundary-Error Translation & Telescoping Identities (`expect_dualAP_eq_lambdaAP`, `lambdaAP_succ_const_one`):**
   Because $x$ ranges over the whole group $G$ while the step $d$ ranges over $V \subseteq G$,
   translating $x \mapsto x - d$ has zero boundary error for every $V \subseteq G$.
2. **Exact Diagonal Evaluation for $k$-AP-Free Sets (`lambdaAP_eq_of_not_hasNonTrivialAP`):**
   For any $k$-AP-free set $A \subseteq G$ and any $V \subseteq G$ with $0 \in V$, every $d \in V \setminus \{0\}$
   contributes $0$, so $\Lambda_{k, V}(\mu_A) = \frac{1}{|V|} (\frac{|G|}{|A|})^{k-1}$ identically.
3. **Exact Sifted $k$-AP Vanishing Identity (`prod_sifted_ap_eq_zero_of_ne`):**
   For any $k$-AP-free set $A \subseteq G$ and any shift tuple $t : \text{Fin } s \to G$ that is not constant
   ($\exists i_1, i_2, t \, i_1 \ne t \, i_2$), the $k$-term progression product across the sifted sets
   $A_r = \text{siftedFinset } A \, (r \cdot t)$ vanishes identically for all $x, d \in G$ (even at $d = 0$).
4. **Jensen Sifting Moment Bound (`lambdaAP_pow_two_mul_le_expect_muSet_mul`):**
   Applying `expect_pow_two_mul_le` with respect to the probability measure $\mu_{A_0}(x) \, dx$ bounds
   $(\Lambda_{j, V}(\mu_{A_0}, F_1, \dots, F_{j-1}))^{2m} \le \mathbb{E}_{x \in G} \mu_{A_0}(x) W_{j, V}(F)(x)^{2m}$
   with constant $1$ (zero loss in $\text{dens } A_0$).
-/

open scoped BigOperators ComplexConjugate

namespace Erdos3

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/- ### 1. V-Step Progression Functionals and Zero-Boundary-Error Identities -/

/-- The dual progression function `W_{j, V}(F)(x) = 𝔼 d ∈ V, ∏ r ∈ Finset.Ico 1 j, F r (x + r • d)`. -/
noncomputable def dualAP (j : ℕ) (V : Finset G) (F : ℕ → G → ℝ) (x : G) : ℝ :=
  𝔼 d ∈ V, ∏ r ∈ Finset.Ico 1 j, F r (x + r • d)

/-- The `j`-term progression functional with step set `V`:
`lambdaAP j V F = 𝔼 x : G, 𝔼 d ∈ V, ∏ r ∈ Finset.range j, F r (x + r • d)`. -/
noncomputable def lambdaAP (j : ℕ) (V : Finset G) (F : ℕ → G → ℝ) : ℝ :=
  𝔼 x : G, 𝔼 d ∈ V, ∏ r ∈ Finset.range j, F r (x + r • d)

omit [DecidableEq G] in
/-- For `j ≥ 1`, `lambdaAP j V F = 𝔼 x : G, F 0 x * dualAP j V F x`. -/
lemma lambdaAP_eq_expect_mul_dualAP {j : ℕ} (hj : 1 ≤ j) (V : Finset G) (F : ℕ → G → ℝ) :
    lambdaAP j V F = 𝔼 x : G, F 0 x * dualAP j V F x := by
  unfold lambdaAP dualAP
  refine Finset.expect_congr rfl fun x _ ↦ ?_
  rw [← smul_eq_mul, Finset.smul_expect]
  refine Finset.expect_congr rfl fun d _ ↦ ?_
  rw [smul_eq_mul]
  have h_range : Finset.range j = insert 0 (Finset.Ico 1 j) := by
    ext r
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
    omega
  have h0_notMem : (0 : ℕ) ∉ Finset.Ico 1 j := by simp
  rw [h_range, Finset.prod_insert h0_notMem, zero_nsmul, add_zero]

/-- When `F 0 = muSet A`, `lambdaAP j V F = 𝔼 x ∈ A, dualAP j V F x`. -/
lemma lambdaAP_muSet_eq_expect_dualAP {j : ℕ} (hj : 1 ≤ j) (A V : Finset G)
    (F : ℕ → G → ℝ) (hF0 : F 0 = muSet A) :
    lambdaAP j V F = 𝔼 x ∈ A, dualAP j V F x := by
  rw [lambdaAP_eq_expect_mul_dualAP hj, hF0]
  exact expect_muSet_mul A (dualAP j V F)

omit [DecidableEq G] in
/-- **Zero-Boundary-Error Translation Identity:**
For ANY step set `V : Finset G`, averaging `dualAP (j + 1) V F x` over `x : G` shifts `x ↦ x - d`
for each `d ∈ V` with zero boundary error, giving `lambdaAP j V (fun r ↦ F (r + 1))`. -/
theorem expect_dualAP_eq_lambdaAP (j : ℕ) (V : Finset G) (F : ℕ → G → ℝ) :
    (𝔼 x : G, dualAP (j + 1) V F x) = lambdaAP j V (fun r ↦ F (r + 1)) := by
  unfold dualAP lambdaAP
  rw [Finset.expect_comm]
  have h_step : ∀ d ∈ V,
      (𝔼 x : G, ∏ r ∈ Finset.Ico 1 (j + 1), F r (x + r • d)) =
        𝔼 x : G, ∏ r ∈ Finset.range j, F (r + 1) (x + r • d) := by
    intro d _
    have h_shift := expect_add_right
      (fun y : G ↦ ∏ r ∈ Finset.Ico 1 (j + 1), F r (y + r • d)) (-d)
    rw [← h_shift]
    refine Finset.expect_congr rfl fun x _ ↦ ?_
    have h_bij :
        (∏ r ∈ Finset.Ico 1 (j + 1), F r ((x + -d) + r • d)) =
          ∏ r ∈ Finset.range j, F (r + 1) (x + r • d) := by
      rw [← Finset.prod_Ico_add' (fun r ↦ F r ((x + -d) + r • d)) 0 j 1, Nat.Ico_zero_eq_range]
      refine Finset.prod_congr rfl fun r _ ↦ ?_
      congr 1
      rw [succ_nsmul]
      abel
    exact h_bij
  rw [Finset.expect_congr rfl h_step, Finset.expect_comm]

omit [DecidableEq G] in
/-- **Telescoping Step Identity:**
`lambdaAP (j + 1) V F - lambdaAP j V F =
  𝔼 x : G, 𝔼 d ∈ V, (∏ r ∈ Finset.range j, F r (x + r • d)) * (F j (x + j • d) - 1)`. -/
theorem lambdaAP_succ_sub_eq (j : ℕ) (V : Finset G) (F : ℕ → G → ℝ) :
    lambdaAP (j + 1) V F - lambdaAP j V F =
      𝔼 x : G, 𝔼 d ∈ V,
        (∏ r ∈ Finset.range j, F r (x + r • d)) * (F j (x + j • d) - 1) := by
  unfold lambdaAP
  rw [← Finset.expect_sub_distrib]
  refine Finset.expect_congr rfl fun x _ ↦ ?_
  rw [← Finset.expect_sub_distrib]
  refine Finset.expect_congr rfl fun d _ ↦ ?_
  rw [Finset.prod_range_succ]
  ring

/- ### 2. Exact Diagonal Evaluation and Sifted k-AP Vanishing -/

/-- A subset `A : Finset G` of an additive abelian group `G` contains a non-trivial `k`-term
arithmetic progression if there exist `a, d : G` with `d ≠ 0` and `∀ n < k, a + n • d ∈ A`. -/
def HasGroupAP (A : Finset G) (k : ℕ) : Prop :=
  ∃ a d : G, d ≠ 0 ∧ ∀ n < k, a + n • d ∈ A

/-- On `ZMod N`, `HasGroupAP A k` coincides with `HasNonTrivialAP A k`. -/
lemma hasGroupAP_iff_hasNonTrivialAP {N : ℕ} (A : Finset (ZMod N)) (k : ℕ) :
    HasGroupAP A k ↔ HasNonTrivialAP A k := by
  simp [HasGroupAP, HasNonTrivialAP, nsmul_eq_mul]

/-- If `¬ HasGroupAP A k`, then for every `x : G` and every `d ≠ 0`,
`∏ r ∈ Finset.range k, muSet A (x + r • d) = 0`. -/
lemma prod_muSet_ap_eq_zero_of_ne_zero {A : Finset G} {k : ℕ}
    (hno : ¬ HasGroupAP A k) (x : G) {d : G} (hd : d ≠ 0) :
    (∏ r ∈ Finset.range k, muSet A (x + r • d)) = 0 := by
  have h_not_all : ¬ ∀ r < k, x + r • d ∈ A := fun hall ↦ hno ⟨x, d, hd, hall⟩
  push Not at h_not_all
  rcases h_not_all with ⟨r₀, hr₀, hnotMem⟩
  exact Finset.prod_eq_zero (Finset.mem_range.mpr hr₀) (by simp [muSet, hnotMem])

/-- **Exact Diagonal Formula for $\Lambda_{k, V}(\mu_A)$ on a $k$-AP-Free Set:**
If `¬ HasGroupAP A k`, `A.Nonempty`, `1 ≤ k`, and `0 ∈ V`, then
`lambdaAP k V (fun _ ↦ muSet A) =
  (1 / (V.card : ℝ)) * ((Fintype.card G : ℝ) / (A.card : ℝ)) ^ (k - 1)`. -/
theorem lambdaAP_eq_of_not_hasGroupAP {A V : Finset G} {k : ℕ}
    (hk : 1 ≤ k) (hA : A.Nonempty) (h0V : (0 : G) ∈ V)
    (hno : ¬ HasGroupAP A k) :
    lambdaAP k V (fun _ ↦ muSet A) =
      (1 / (V.card : ℝ)) * ((Fintype.card G : ℝ) / (A.card : ℝ)) ^ (k - 1) := by
  have hV_ne : V.Nonempty := ⟨0, h0V⟩
  have hV_pos : (0 : ℝ) < (V.card : ℝ) := by exact_mod_cast hV_ne.card_pos
  have hA_pos : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast hA.card_pos
  have hG_pos : (0 : ℝ) < (Fintype.card G : ℝ) := by
    have : Nonempty G := ⟨0⟩
    positivity
  unfold lambdaAP
  rw [Finset.expect_comm]
  have h_d0 : ∀ d ∈ V, d ≠ 0 →
      (𝔼 x : G, ∏ r ∈ Finset.range k, muSet A (x + r • d)) = 0 := by
    intro d _ hd
    refine Finset.expect_eq_zero fun x _ ↦ ?_
    exact prod_muSet_ap_eq_zero_of_ne_zero hno x hd
  rw [Finset.expect_eq_sum_div_card, Finset.sum_eq_single (0 : G) (fun d hd hne ↦ h_d0 d hd hne)
    (fun hnot ↦ absurd h0V hnot)]
  have h_at_zero :
      (𝔼 x : G, ∏ r ∈ Finset.range k, muSet A (x + r • (0 : G))) =
        ((Fintype.card G : ℝ) / (A.card : ℝ)) ^ (k - 1) := by
    have h_pt : ∀ x : G,
        (∏ r ∈ Finset.range k, muSet A (x + r • (0 : G))) =
          ((Fintype.card G : ℝ) / (A.card : ℝ)) ^ (k - 1) * muSet A x := by
      intro x
      simp only [nsmul_zero, add_zero, Finset.prod_const, Finset.card_range]
      by_cases hx : x ∈ A
      · simp only [muSet, if_pos hx]
        rw [← pow_succ]
        have hk_eq : k - 1 + 1 = k := Nat.sub_add_cancel hk
        rw [hk_eq]
      · simp only [muSet, if_neg hx, mul_zero]
        exact zero_pow (by omega)
    simp_rw [h_pt, ← smul_eq_mul, ← Finset.smul_expect, expect_muSet hA, smul_eq_mul, mul_one]
  rw [h_at_zero, one_div_mul_eq_div]

/-- **Exact Sifted $k$-AP Vanishing Identity:**
If `¬ HasGroupAP A k` and a shift tuple `t : Fin s → G` is non-constant (`t i₁ ≠ t i₂`),
then for ALL `x, d : G` (including `d = 0`), the progression `(x + r • d)_{r < k}` cannot satisfy
`∀ r < k, x + r • d ∈ siftedFinset A (fun i ↦ r • t i)`. -/
theorem not_forall_mem_siftedFinset_of_ne {A : Finset G} {k s : ℕ}
    (hno : ¬ HasGroupAP A k) {t : Fin s → G} {i₁ i₂ : Fin s} (hne : t i₁ ≠ t i₂)
    (x d : G) :
    ¬ (∀ r < k, x + r • d ∈ siftedFinset A (fun i ↦ r • t i)) := by
  intro hall
  have h_ap : ∀ i : Fin s, ∀ r < k, x + r • (d + t i) ∈ A := by
    intro i r hr
    have h_mem := (mem_siftedFinset.mp (hall r hr)) i
    have h_eq : (x + r • d) + r • t i = x + r • (d + t i) := by
      rw [nsmul_add, add_assoc]
    rwa [h_eq] at h_mem
  have hd_eq : ∀ i : Fin s, d + t i = 0 := by
    intro i
    by_contra h_nz
    exact hno ⟨x, d + t i, h_nz, h_ap i⟩
  have h1 := hd_eq i₁
  have h2 := hd_eq i₂
  have h_ti_eq : t i₁ = t i₂ := by
    calc
      t i₁ = (d + t i₁) - d := (add_sub_cancel_left d (t i₁)).symm
      _ = (d + t i₂) - d := by rw [h1, h2]
      _ = t i₂ := add_sub_cancel_left d (t i₂)
  exact hne h_ti_eq

/-- Corollary: for any non-constant tuple `t : Fin s → G` (`t i₁ ≠ t i₂`) and `k`-AP-free set `A`,
the sifted `k`-AP product vanishes identically for all `x, d : G`. -/
theorem prod_muSet_siftedFinset_eq_zero_of_ne {A : Finset G} {k s : ℕ}
    (hno : ¬ HasGroupAP A k) {t : Fin s → G} {i₁ i₂ : Fin s} (hne : t i₁ ≠ t i₂)
    (x d : G) :
    (∏ r ∈ Finset.range k,
      muSet (siftedFinset A (fun i ↦ r • t i)) (x + r • d)) = 0 := by
  have h_not := not_forall_mem_siftedFinset_of_ne hno hne x d
  push Not at h_not
  rcases h_not with ⟨r₀, hr₀, hnotMem⟩
  exact Finset.prod_eq_zero (Finset.mem_range.mpr hr₀) (by simp [muSet, hnotMem])

/- ### 3. Jensen Sifting Moment Bound (Zero Density Loss in the Base Set) -/

/-- **Jensen Sifting Moment Bound:**
For any nonempty `A₀ : Finset G`, `1 ≤ j`, `m : ℕ`, and `F : ℕ → G → ℝ` with `F 0 = muSet A₀`,
`(lambdaAP j V F) ^ (2 * m) ≤ 𝔼 x : G, muSet A₀ x * (dualAP j V F x) ^ (2 * m)`. -/
theorem lambdaAP_pow_two_mul_le_expect_muSet_mul {j : ℕ} (hj : 1 ≤ j)
    {A₀ : Finset G} (hA₀ : A₀.Nonempty) (V : Finset G)
    (F : ℕ → G → ℝ) (hF0 : F 0 = muSet A₀) (m : ℕ) :
    (lambdaAP j V F) ^ (2 * m) ≤
      𝔼 x : G, muSet A₀ x * (dualAP j V F x) ^ (2 * m) := by
  rw [lambdaAP_muSet_eq_expect_dualAP hj A₀ V F hF0,
    expect_muSet_mul A₀ (fun x ↦ (dualAP j V F x) ^ (2 * m))]
  exact expect_pow_two_mul_le hA₀ (dualAP j V F) m

/- ### 4. Two-Scale Progression Sifting Reduction (Zero Boundary Error) -/

omit [DecidableEq G] in
/-- **Exact Two-Scale Sifting Identity:**
Expanding the `2 * m`-th power of the `V₂`-averaged dual progression function and translating
`x ↦ x - u₁` on `G` reduces a `(j + 1)`-term progression to an expectation over shift tuples
`t ∈ V₂ ^ (2 * m)` of `j`-term progressions on `V₁` with zero boundary error. -/
theorem expect_dualAP_pow_two_mul_shift_eq (j : ℕ) (V₁ V₂ : Finset G)
    (F : ℕ → G → ℝ) (m : ℕ) :
    (𝔼 x : G, 𝔼 u₁ ∈ V₁,
        (𝔼 u₂ ∈ V₂, ∏ r ∈ Finset.Ico 1 (j + 1), F r (x + r • (u₁ + u₂))) ^ (2 * m)) =
      𝔼 t ∈ Fintype.piFinset (fun _ : Fin (2 * m) ↦ V₂),
        lambdaAP j V₁ (fun r' z ↦ ∏ i : Fin (2 * m), F (r' + 1) (z + (r' + 1) • t i)) := by
  rw [Finset.expect_comm]
  have h_u1 : ∀ u₁ ∈ V₁,
      (𝔼 x : G, (𝔼 u₂ ∈ V₂, ∏ r ∈ Finset.Ico 1 (j + 1), F r (x + r • (u₁ + u₂))) ^ (2 * m)) =
        𝔼 t ∈ Fintype.piFinset (fun _ : Fin (2 * m) ↦ V₂),
          𝔼 x : G, ∏ r' ∈ Finset.range j,
            ∏ i : Fin (2 * m), F (r' + 1) ((x + r' • u₁) + (r' + 1) • t i) := by
    intro u₁ _
    have h_shift := expect_add_right
      (fun y : G ↦ (𝔼 u₂ ∈ V₂, ∏ r ∈ Finset.Ico 1 (j + 1), F r (y + r • (u₁ + u₂))) ^ (2 * m))
      (-u₁)
    rw [← h_shift]
    have h_pt : ∀ x : G,
        (𝔼 u₂ ∈ V₂, ∏ r ∈ Finset.Ico 1 (j + 1), F r ((x + -u₁) + r • (u₁ + u₂))) ^ (2 * m) =
          𝔼 t ∈ Fintype.piFinset (fun _ : Fin (2 * m) ↦ V₂),
            ∏ r' ∈ Finset.range j,
              ∏ i : Fin (2 * m), F (r' + 1) ((x + r' • u₁) + (r' + 1) • t i) := by
      intro x
      rw [Finset.expect_pow]
      refine Finset.expect_congr rfl fun t _ ↦ ?_
      rw [Finset.prod_comm]
      rw [← Finset.prod_Ico_add'
        (fun r ↦ ∏ i : Fin (2 * m), F r ((x + -u₁) + r • (u₁ + t i))) 0 j 1,
        Nat.Ico_zero_eq_range]
      refine Finset.prod_congr rfl fun r' _ ↦ ?_
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      congr 1
      rw [nsmul_add, succ_nsmul]
      abel
    simp_rw [h_pt]
    rw [Finset.expect_comm]
  rw [Finset.expect_congr rfl h_u1, Finset.expect_comm]
  refine Finset.expect_congr rfl fun t _ ↦ ?_
  unfold lambdaAP
  rw [Finset.expect_comm]

/-- **Two-Scale Progression Sifting Reduction (`two_scale_sifting_reduction`):**
For any `A₀ V₁ V₂ : Finset G` with `V₁.Nonempty` and `F 0 = muSet A₀`,
the `(2 * m)`-th moment of the `V₁ + V₂` progression average of length `j + 1` is bounded by the
average over `t ∈ V₂ ^ (2 * m)` of `j`-term progression functionals on `V₁`. -/
theorem two_scale_sifting_reduction (j : ℕ) {A₀ V₁ : Finset G} (hV₁ : V₁.Nonempty)
    (V₂ : Finset G) (F : ℕ → G → ℝ) (hF0 : F 0 = muSet A₀) (m : ℕ) :
    ((A₀.card : ℝ) / (Fintype.card G : ℝ)) *
      (𝔼 u₂ ∈ V₂, lambdaAP (j + 1) V₁ (fun r z ↦ F r (z + r • u₂))) ^ (2 * m) ≤
      𝔼 t ∈ Fintype.piFinset (fun _ : Fin (2 * m) ↦ V₂),
        lambdaAP j V₁ (fun r' z ↦ ∏ i : Fin (2 * m), F (r' + 1) (z + (r' + 1) • t i)) := by
  have h_lhs :
      (𝔼 u₂ ∈ V₂, lambdaAP (j + 1) V₁ (fun r z ↦ F r (z + r • u₂))) =
        𝔼 x : G, muSet A₀ x *
          (𝔼 u₁ ∈ V₁, 𝔼 u₂ ∈ V₂, ∏ r ∈ Finset.Ico 1 (j + 1), F r (x + r • (u₁ + u₂))) := by
    have h_u2 : ∀ u₂ ∈ V₂,
        lambdaAP (j + 1) V₁ (fun r z ↦ F r (z + r • u₂)) =
          𝔼 x : G, muSet A₀ x *
            𝔼 u₁ ∈ V₁, ∏ r ∈ Finset.Ico 1 (j + 1), F r (x + r • (u₁ + u₂)) := by
      intro u₂ _
      rw [lambdaAP_eq_expect_mul_dualAP (by omega)]
      refine Finset.expect_congr rfl fun x _ ↦ ?_
      congr 1
      · simp [hF0]
      · unfold dualAP
        refine Finset.expect_congr rfl fun u₁ _ ↦ ?_
        refine Finset.prod_congr rfl fun r _ ↦ ?_
        dsimp
        rw [nsmul_add, add_assoc]
    rw [Finset.expect_congr rfl h_u2, Finset.expect_comm]
    refine Finset.expect_congr rfl fun x _ ↦ ?_
    simp_rw [← smul_eq_mul, ← Finset.smul_expect]
    congr 1
    rw [Finset.expect_comm]
  rw [h_lhs, ← expect_dualAP_pow_two_mul_shift_eq]
  refine (dens_mul_expect_muSet_pow_le A₀ _ m).trans ?_
  refine Finset.expect_le_expect fun x _ ↦ ?_
  exact expect_pow_two_mul_le hV₁
    (fun u₁ ↦ 𝔼 u₂ ∈ V₂, ∏ r ∈ Finset.Ico 1 (j + 1), F r (x + r • (u₁ + u₂))) m

/-- **Pigeonhole Shift-Tuple Extraction (`exists_shift_tuple_lambdaAP_ge`):**
For any nonempty `V₁ V₂ : Finset G`, there exists a single shift tuple `t : Fin (2 * m) → G`
with `∀ i, t i ∈ V₂` such that the `j`-term progression functional at `t` bounds the
`(2 * m)`-th moment of the `(j + 1)`-term progression functional. -/
theorem exists_shift_tuple_lambdaAP_ge (j : ℕ) {A₀ V₁ V₂ : Finset G}
    (hV₁ : V₁.Nonempty) (hV₂ : V₂.Nonempty)
    (F : ℕ → G → ℝ) (hF0 : F 0 = muSet A₀) (m : ℕ) :
    ∃ t ∈ Fintype.piFinset (fun _ : Fin (2 * m) ↦ V₂),
      ((A₀.card : ℝ) / (Fintype.card G : ℝ)) *
        (𝔼 u₂ ∈ V₂, lambdaAP (j + 1) V₁ (fun r z ↦ F r (z + r • u₂))) ^ (2 * m) ≤
        lambdaAP j V₁ (fun r' z ↦ ∏ i : Fin (2 * m), F (r' + 1) (z + (r' + 1) • t i)) := by
  let PV₂ := Fintype.piFinset (fun _ : Fin (2 * m) ↦ V₂)
  have hPV₂ : PV₂.Nonempty := Fintype.piFinset_nonempty.mpr fun _ ↦ hV₂
  have h_avg := two_scale_sifting_reduction j hV₁ V₂ F hF0 m
  have h_neg :
      (𝔼 t ∈ PV₂, -lambdaAP j V₁ (fun r' z ↦ ∏ i : Fin (2 * m), F (r' + 1) (z + (r' + 1) • t i))) ≤
        -(((A₀.card : ℝ) / (Fintype.card G : ℝ)) *
          (𝔼 u₂ ∈ V₂, lambdaAP (j + 1) V₁ (fun r z ↦ F r (z + r • u₂))) ^ (2 * m)) := by
    rw [Finset.expect_neg_distrib]
    exact neg_le_neg h_avg
  rcases Finset.exists_le_of_expect_le hPV₂ h_neg with ⟨t, ht, hle⟩
  exact ⟨t, ht, neg_le_neg_iff.mp hle⟩

/-- **Shifted Diagonal Bound for $k$-AP-Free Sets (`lambdaAP_shift_le_of_not_hasGroupAP`):**
If `¬ HasGroupAP A k`, `1 ≤ k`, `A.Nonempty`, and `V₁.Nonempty`, then for EVERY shift `u₂ : G`,
`lambdaAP k V₁ (fun r z ↦ muSet A (z + r • u₂)) ≤
  (1 / (V₁.card : ℝ)) * ((Fintype.card G : ℝ) / (A.card : ℝ)) ^ (k - 1)`. -/
theorem lambdaAP_shift_le_of_not_hasGroupAP {A V₁ : Finset G} {k : ℕ}
    (hk : 1 ≤ k) (hA : A.Nonempty) (hV₁ : V₁.Nonempty)
    (hno : ¬ HasGroupAP A k) (u₂ : G) :
    lambdaAP k V₁ (fun r z ↦ muSet A (z + r • u₂)) ≤
      (1 / (V₁.card : ℝ)) * ((Fintype.card G : ℝ) / (A.card : ℝ)) ^ (k - 1) := by
  have hV₁_pos : (0 : ℝ) < (V₁.card : ℝ) := by exact_mod_cast hV₁.card_pos
  have hG_pos : (0 : ℝ) < (Fintype.card G : ℝ) := by
    have : Nonempty G := ⟨hA.choose⟩
    positivity
  unfold lambdaAP
  rw [Finset.expect_comm]
  have h_vanish : ∀ u₁ ∈ V₁, u₁ ≠ -u₂ →
      (𝔼 x : G, ∏ r ∈ Finset.range k, muSet A ((x + r • u₁) + r • u₂)) = 0 := by
    intro u₁ _ hne
    have hd : u₁ + u₂ ≠ 0 := fun h0 ↦ hne (eq_neg_of_add_eq_zero_left h0)
    refine Finset.expect_eq_zero fun x _ ↦ ?_
    have h_eq : (∏ r ∈ Finset.range k, muSet A ((x + r • u₁) + r • u₂)) =
        ∏ r ∈ Finset.range k, muSet A (x + r • (u₁ + u₂)) := by
      refine Finset.prod_congr rfl fun r _ ↦ ?_
      rw [nsmul_add, add_assoc]
    rw [h_eq]
    exact prod_muSet_ap_eq_zero_of_ne_zero hno x hd
  rw [Finset.expect_eq_sum_div_card]
  by_cases hmem : -u₂ ∈ V₁
  · rw [Finset.sum_eq_single (-u₂) (fun u₁ hu₁ hne ↦ h_vanish u₁ hu₁ hne)
      (fun hnot ↦ absurd hmem hnot)]
    have h_at_neg :
        (𝔼 x : G, ∏ r ∈ Finset.range k, muSet A ((x + r • (-u₂)) + r • u₂)) =
          ((Fintype.card G : ℝ) / (A.card : ℝ)) ^ (k - 1) := by
      have h_pt : ∀ x : G,
          (∏ r ∈ Finset.range k, muSet A ((x + r • (-u₂)) + r • u₂)) =
            ((Fintype.card G : ℝ) / (A.card : ℝ)) ^ (k - 1) * muSet A x := by
        intro x
        have h_cancel : ∀ r : ℕ, (x + r • (-u₂)) + r • u₂ = x := fun r ↦ by
          rw [add_assoc, ← nsmul_add, neg_add_cancel, nsmul_zero, add_zero]
        simp_rw [h_cancel, Finset.prod_const, Finset.card_range]
        by_cases hx : x ∈ A
        · simp only [muSet, if_pos hx]
          rw [← pow_succ, Nat.sub_add_cancel hk]
        · simp only [muSet, if_neg hx, mul_zero]
          exact zero_pow (by omega)
      simp_rw [h_pt, ← smul_eq_mul, ← Finset.smul_expect, expect_muSet hA, smul_eq_mul, mul_one]
    rw [h_at_neg, one_div_mul_eq_div]
  · have h_sum_zero :
        (∑ u₁ ∈ V₁, 𝔼 x : G, ∏ r ∈ Finset.range k, muSet A ((x + r • u₁) + r • u₂)) = 0 := by
      refine Finset.sum_eq_zero fun u₁ hu₁ ↦ h_vanish u₁ hu₁ ?_
      intro h_eq
      subst h_eq
      exact hmem hu₁
    rw [h_sum_zero, zero_div]
    positivity

/- ### 5. Unnormalized Indicator Sifting (`indSet` and `siftedAPFunc`) -/

/-- The unnormalized `{0, 1}`-valued indicator of `A : Finset G`. -/
def indSet (A : Finset G) (x : G) : ℝ :=
  if x ∈ A then 1 else 0

omit [AddCommGroup G] [Fintype G] in
lemma indSet_nonneg (A : Finset G) (x : G) : 0 ≤ indSet A x := by
  unfold indSet
  split_ifs <;> norm_num

omit [AddCommGroup G] [Fintype G] in
lemma indSet_le_one (A : Finset G) (x : G) : indSet A x ≤ 1 := by
  unfold indSet
  split_ifs <;> norm_num

omit [AddCommGroup G] in
lemma indSet_eq_dens_mul_muSet (A : Finset G) (x : G) :
    indSet A x = ((A.card : ℝ) / (Fintype.card G : ℝ)) * muSet A x := by
  obtain rfl | hA := A.eq_empty_or_nonempty
  · simp [indSet, muSet]
  have hA_pos : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast hA.card_pos
  have hG_pos : (0 : ℝ) < (Fintype.card G : ℝ) := by
    have : Nonempty G := ⟨hA.choose⟩
    positivity
  unfold indSet muSet
  split_ifs with hx
  · field_simp [hA_pos.ne', hG_pos.ne']
  · ring

omit [AddCommGroup G] in
lemma expect_indSet_mul_pow_two_mul_le (A : Finset G) (F : G → ℝ) {m : ℕ} (hm : 1 ≤ m) :
    (𝔼 x : G, indSet A x * F x) ^ (2 * m) ≤
      ((A.card : ℝ) / (Fintype.card G : ℝ)) ^ (2 * m - 1) * 𝔼 x : G, (F x) ^ (2 * m) := by
  obtain rfl | hA := A.eq_empty_or_nonempty
  · have h_zero : (𝔼 x : G, indSet (∅ : Finset G) x * F x) = 0 := by
      simp [indSet]
    rw [h_zero, zero_pow (by omega)]
    simp [zero_pow (by omega : 2 * m - 1 ≠ 0)]
  have h_eq : (𝔼 x : G, indSet A x * F x) =
      ((A.card : ℝ) / (Fintype.card G : ℝ)) * 𝔼 x : G, muSet A x * F x := by
    simp_rw [indSet_eq_dens_mul_muSet, mul_assoc, ← smul_eq_mul, Finset.smul_expect]
  rw [h_eq, mul_pow]
  have h_split : ((A.card : ℝ) / (Fintype.card G : ℝ)) ^ (2 * m) =
      ((A.card : ℝ) / (Fintype.card G : ℝ)) ^ (2 * m - 1) *
        ((A.card : ℝ) / (Fintype.card G : ℝ)) := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  rw [h_split, mul_assoc]
  gcongr
  exact dens_mul_expect_muSet_pow_le A F m

/-- **Exact Unnormalized Sifting Identity (`prod_indSet_eq_indSet_siftedFinset`):**
For any `A : Finset G` (even `A = ∅`) and any shift tuple `t : Fin s → G`,
`∏ i : Fin s, indSet A (y + t i) = indSet (siftedFinset A t) y` identically with scalar factor 1. -/
theorem prod_indSet_eq_indSet_siftedFinset (A : Finset G) {s : ℕ}
    (t : Fin s → G) (y : G) :
    (∏ i : Fin s, indSet A (y + t i)) = indSet (siftedFinset A t) y := by
  by_cases hy : ∀ i : Fin s, y + t i ∈ A
  · have hy_mem : y ∈ siftedFinset A t := mem_siftedFinset.mpr hy
    simp only [indSet, if_pos hy_mem]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    simp [hy i]
  · have hy_notMem : y ∉ siftedFinset A t := by simpa [mem_siftedFinset] using hy
    push Not at hy
    rcases hy with ⟨i₀, hi₀⟩
    simp only [indSet, if_neg hy_notMem]
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])

/-- A semi-sifted progression tuple of length `j + 1`, where positions `0 ≤ r < j` are
unnormalized set indicators `indSet (A r)` and position `r = j` is an arbitrary function `f`. -/
def siftedAPFunc (j : ℕ) (A : ℕ → Finset G) (f : G → ℝ) (r : ℕ) : G → ℝ :=
  if r < j then indSet (A r) else f

/-- **One-Step `siftedAPFunc` Progression Sifting Reduction (`siftedAPFunc_step_reduction`):**
For `1 ≤ j` and `1 ≤ m`, sifting `siftedAPFunc j A f` across `V₁` and `V₂` reduces the progression
length from `j + 1` to `j` while transforming the set indicators `A (r' + 1)` into
`siftedFinset (A (r' + 1)) (fun i ↦ (r' + 1) • t i)` and `f` into
`fun z ↦ ∏ i : Fin (2 * m), f (z + j • t i)`. -/
theorem siftedAPFunc_step_reduction {j : ℕ} (hj : 1 ≤ j) {V₁ V₂ : Finset G}
    (hV₁ : V₁.Nonempty) (hV₂ : V₂.Nonempty)
    (A : ℕ → Finset G) (f : G → ℝ) {m : ℕ} (hm : 1 ≤ m) :
    ∃ t ∈ Fintype.piFinset (fun _ : Fin (2 * m) ↦ V₂),
      (𝔼 u₂ ∈ V₂, lambdaAP (j + 1) V₁ (fun r z ↦ siftedAPFunc j A f r (z + r • u₂))) ^ (2 * m) ≤
        (((A 0).card : ℝ) / (Fintype.card G : ℝ)) ^ (2 * m - 1) *
          lambdaAP j V₁ (siftedAPFunc (j - 1)
            (fun r' ↦ siftedFinset (A (r' + 1)) (fun i : Fin (2 * m) ↦ (r' + 1) • t i))
            (fun z ↦ ∏ i : Fin (2 * m), f (z + j • t i))) := by
  let F := siftedAPFunc j A f
  have h_lhs :
      (𝔼 u₂ ∈ V₂, lambdaAP (j + 1) V₁ (fun r z ↦ F r (z + r • u₂))) =
        𝔼 x : G, indSet (A 0) x *
          (𝔼 u₁ ∈ V₁, 𝔼 u₂ ∈ V₂, ∏ r ∈ Finset.Ico 1 (j + 1), F r (x + r • (u₁ + u₂))) := by
    have h_u2 : ∀ u₂ ∈ V₂,
        lambdaAP (j + 1) V₁ (fun r z ↦ F r (z + r • u₂)) =
          𝔼 x : G, indSet (A 0) x *
            𝔼 u₁ ∈ V₁, ∏ r ∈ Finset.Ico 1 (j + 1), F r (x + r • (u₁ + u₂)) := by
      intro u₂ _
      rw [lambdaAP_eq_expect_mul_dualAP (by omega)]
      refine Finset.expect_congr rfl fun x _ ↦ ?_
      congr 1
      · have hj0 : 0 < j := hj
        simp [F, siftedAPFunc, hj0]
      · unfold dualAP
        refine Finset.expect_congr rfl fun u₁ _ ↦ ?_
        refine Finset.prod_congr rfl fun r _ ↦ ?_
        dsimp
        rw [nsmul_add, add_assoc]
    rw [Finset.expect_congr rfl h_u2, Finset.expect_comm]
    refine Finset.expect_congr rfl fun x _ ↦ ?_
    simp_rw [← smul_eq_mul, ← Finset.smul_expect]
    congr 1
    rw [Finset.expect_comm]
  have h_step :
      (𝔼 u₂ ∈ V₂, lambdaAP (j + 1) V₁ (fun r z ↦ F r (z + r • u₂))) ^ (2 * m) ≤
        (((A 0).card : ℝ) / (Fintype.card G : ℝ)) ^ (2 * m - 1) *
          𝔼 t ∈ Fintype.piFinset (fun _ : Fin (2 * m) ↦ V₂),
            lambdaAP j V₁ (fun r' z ↦ ∏ i : Fin (2 * m), F (r' + 1) (z + (r' + 1) • t i)) := by
    rw [h_lhs, ← expect_dualAP_pow_two_mul_shift_eq]
    refine (expect_indSet_mul_pow_two_mul_le (A 0) _ hm).trans ?_
    gcongr with x _
    exact expect_pow_two_mul_le hV₁
      (fun u₁ ↦ 𝔼 u₂ ∈ V₂, ∏ r ∈ Finset.Ico 1 (j + 1), F r (x + r • (u₁ + u₂))) m
  have h_congr : ∀ t : Fin (2 * m) → G,
      lambdaAP j V₁ (fun r' z ↦ ∏ i : Fin (2 * m), F (r' + 1) (z + (r' + 1) • t i)) =
        lambdaAP j V₁ (siftedAPFunc (j - 1)
          (fun r' ↦ siftedFinset (A (r' + 1)) (fun i : Fin (2 * m) ↦ (r' + 1) • t i))
          (fun z ↦ ∏ i : Fin (2 * m), f (z + j • t i))) := by
    intro t
    unfold lambdaAP
    refine Finset.expect_congr rfl fun x _ ↦ ?_
    refine Finset.expect_congr rfl fun u₁ _ ↦ ?_
    refine Finset.prod_congr rfl fun r' hr' ↦ ?_
    have hr'_lt : r' < j := Finset.mem_range.mp hr'
    by_cases h_lt : r' < j - 1
    · have hr1_lt : r' + 1 < j := by omega
      simp only [F, siftedAPFunc, if_pos hr1_lt, if_pos h_lt]
      exact prod_indSet_eq_indSet_siftedFinset (A (r' + 1))
        (fun i ↦ (r' + 1) • t i) (x + r' • u₁)
    · have hr1_eq : r' + 1 = j := by omega
      simp [F, siftedAPFunc, if_neg h_lt, hr1_eq]
  simp_rw [h_congr] at h_step
  let PV₂ := Fintype.piFinset (fun _ : Fin (2 * m) ↦ V₂)
  have hPV₂ : PV₂.Nonempty := Fintype.piFinset_nonempty.mpr fun _ ↦ hV₂
  let c₀ : ℝ := (((A 0).card : ℝ) / (Fintype.card G : ℝ)) ^ (2 * m - 1)
  have h_smul :
      c₀ * (𝔼 t ∈ PV₂,
        lambdaAP j V₁ (siftedAPFunc (j - 1)
          (fun r' ↦ siftedFinset (A (r' + 1)) (fun i : Fin (2 * m) ↦ (r' + 1) • t i))
          (fun z ↦ ∏ i : Fin (2 * m), f (z + j • t i)))) =
        𝔼 t ∈ PV₂, c₀ *
          lambdaAP j V₁ (siftedAPFunc (j - 1)
            (fun r' ↦ siftedFinset (A (r' + 1)) (fun i : Fin (2 * m) ↦ (r' + 1) • t i))
            (fun z ↦ ∏ i : Fin (2 * m), f (z + j • t i))) := by
    simpa [smul_eq_mul] using
      (Finset.smul_expect c₀ PV₂ (fun t ↦
        lambdaAP j V₁ (siftedAPFunc (j - 1)
          (fun r' ↦ siftedFinset (A (r' + 1)) (fun i : Fin (2 * m) ↦ (r' + 1) • t i))
          (fun z ↦ ∏ i : Fin (2 * m), f (z + j • t i)))))
  rw [h_smul] at h_step
  have h_neg := neg_le_neg h_step
  rw [← Finset.expect_neg_distrib] at h_neg
  rcases Finset.exists_le_of_expect_le hPV₂ h_neg with ⟨t, ht, hle⟩
  exact ⟨t, ht, neg_le_neg_iff.mp hle⟩

/-- **Cardinality Monotonicity of Sifted Sets (`card_siftedFinset_le`):**
For any `S : Finset G` and any tuple `t : Fin s → G` with `1 ≤ s`,
`(siftedFinset S t).card ≤ S.card` because `y ↦ y + t ⟨0, hs⟩` injects `siftedFinset S t` into `S`. -/
lemma card_siftedFinset_le (S : Finset G) {s : ℕ} (hs : 1 ≤ s) (t : Fin s → G) :
    (siftedFinset S t).card ≤ S.card := by
  let i₀ : Fin s := ⟨0, hs⟩
  refine Finset.card_le_card_of_injOn (fun y ↦ y + t i₀)
    (fun y hy ↦ (mem_siftedFinset.mp hy) i₀) ?_
  intro y₁ _ y₂ _ h_eq
  exact add_right_cancel h_eq

omit [AddCommGroup G] in
lemma expect_indSet_mul_pow_two_mul_le_of_card_le {A B₀ : Finset G} (hAB : A.card ≤ B₀.card)
    (F : G → ℝ) {m : ℕ} (hm : 1 ≤ m) :
    (𝔼 x : G, indSet A x * F x) ^ (2 * m) ≤
      ((B₀.card : ℝ) / (Fintype.card G : ℝ)) ^ (2 * m - 1) * 𝔼 x : G, (F x) ^ (2 * m) := by
  refine (expect_indSet_mul_pow_two_mul_le A F hm).trans ?_
  have h_nonneg : 0 ≤ 𝔼 x : G, (F x) ^ (2 * m) :=
    expect_nonneg_of_forall fun x _ ↦ Even.pow_nonneg (even_two_mul m) (F x)
  have h_le : ((A.card : ℝ) / (Fintype.card G : ℝ)) ≤ (B₀.card : ℝ) / (Fintype.card G : ℝ) := by
    gcongr
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h_le _) h_nonneg

/-- **`B₀`-Normalized One-Step Sifting Reduction (`siftedAPFunc_step_reduction_rel`):**
If `(A 0).card ≤ B₀.card` and `B₀.Nonempty`, then dividing by
`((B₀.card : ℝ) / (Fintype.card G : ℝ)) ^ (2 * m)` eliminates all density prefactors (constant 1!). -/
theorem siftedAPFunc_step_reduction_rel {j : ℕ} (hj : 1 ≤ j) {B₀ V₁ V₂ : Finset G}
    (hB₀ : B₀.Nonempty) (hV₁ : V₁.Nonempty) (hV₂ : V₂.Nonempty)
    (A : ℕ → Finset G) (hA0 : (A 0).card ≤ B₀.card)
    (f : G → ℝ) {m : ℕ} (hm : 1 ≤ m) :
    ∃ t ∈ Fintype.piFinset (fun _ : Fin (2 * m) ↦ V₂),
      (((Fintype.card G : ℝ) / (B₀.card : ℝ)) *
        𝔼 u₂ ∈ V₂, lambdaAP (j + 1) V₁ (fun r z ↦ siftedAPFunc j A f r (z + r • u₂))) ^ (2 * m) ≤
        ((Fintype.card G : ℝ) / (B₀.card : ℝ)) *
          lambdaAP j V₁ (siftedAPFunc (j - 1)
            (fun r' ↦ siftedFinset (A (r' + 1)) (fun i : Fin (2 * m) ↦ (r' + 1) • t i))
            (fun z ↦ ∏ i : Fin (2 * m), f (z + j • t i))) := by
  let F := siftedAPFunc j A f
  have hB₀_pos : (0 : ℝ) < (B₀.card : ℝ) := by exact_mod_cast hB₀.card_pos
  have hG_pos : (0 : ℝ) < (Fintype.card G : ℝ) := by
    have : Nonempty G := ⟨hB₀.choose⟩
    positivity
  have h_lhs :
      (𝔼 u₂ ∈ V₂, lambdaAP (j + 1) V₁ (fun r z ↦ F r (z + r • u₂))) =
        𝔼 x : G, indSet (A 0) x *
          (𝔼 u₁ ∈ V₁, 𝔼 u₂ ∈ V₂, ∏ r ∈ Finset.Ico 1 (j + 1), F r (x + r • (u₁ + u₂))) := by
    have h_u2 : ∀ u₂ ∈ V₂,
        lambdaAP (j + 1) V₁ (fun r z ↦ F r (z + r • u₂)) =
          𝔼 x : G, indSet (A 0) x *
            𝔼 u₁ ∈ V₁, ∏ r ∈ Finset.Ico 1 (j + 1), F r (x + r • (u₁ + u₂)) := by
      intro u₂ _
      rw [lambdaAP_eq_expect_mul_dualAP (by omega)]
      refine Finset.expect_congr rfl fun x _ ↦ ?_
      congr 1
      · have hj0 : 0 < j := hj
        simp [F, siftedAPFunc, hj0]
      · unfold dualAP
        refine Finset.expect_congr rfl fun u₁ _ ↦ ?_
        refine Finset.prod_congr rfl fun r _ ↦ ?_
        dsimp
        rw [nsmul_add, add_assoc]
    rw [Finset.expect_congr rfl h_u2, Finset.expect_comm]
    refine Finset.expect_congr rfl fun x _ ↦ ?_
    simp_rw [← smul_eq_mul, ← Finset.smul_expect]
    congr 1
    rw [Finset.expect_comm]
  have h_step :
      (𝔼 u₂ ∈ V₂, lambdaAP (j + 1) V₁ (fun r z ↦ F r (z + r • u₂))) ^ (2 * m) ≤
        ((B₀.card : ℝ) / (Fintype.card G : ℝ)) ^ (2 * m - 1) *
          𝔼 t ∈ Fintype.piFinset (fun _ : Fin (2 * m) ↦ V₂),
            lambdaAP j V₁ (fun r' z ↦ ∏ i : Fin (2 * m), F (r' + 1) (z + (r' + 1) • t i)) := by
    rw [h_lhs, ← expect_dualAP_pow_two_mul_shift_eq]
    refine (expect_indSet_mul_pow_two_mul_le_of_card_le hA0 _ hm).trans ?_
    gcongr with x _
    exact expect_pow_two_mul_le hV₁
      (fun u₁ ↦ 𝔼 u₂ ∈ V₂, ∏ r ∈ Finset.Ico 1 (j + 1), F r (x + r • (u₁ + u₂))) m
  have h_congr : ∀ t : Fin (2 * m) → G,
      lambdaAP j V₁ (fun r' z ↦ ∏ i : Fin (2 * m), F (r' + 1) (z + (r' + 1) • t i)) =
        lambdaAP j V₁ (siftedAPFunc (j - 1)
          (fun r' ↦ siftedFinset (A (r' + 1)) (fun i : Fin (2 * m) ↦ (r' + 1) • t i))
          (fun z ↦ ∏ i : Fin (2 * m), f (z + j • t i))) := by
    intro t
    unfold lambdaAP
    refine Finset.expect_congr rfl fun x _ ↦ ?_
    refine Finset.expect_congr rfl fun u₁ _ ↦ ?_
    refine Finset.prod_congr rfl fun r' hr' ↦ ?_
    have hr'_lt : r' < j := Finset.mem_range.mp hr'
    by_cases h_lt : r' < j - 1
    · have hr1_lt : r' + 1 < j := by omega
      simp only [F, siftedAPFunc, if_pos hr1_lt, if_pos h_lt]
      exact prod_indSet_eq_indSet_siftedFinset (A (r' + 1))
        (fun i ↦ (r' + 1) • t i) (x + r' • u₁)
    · have hr1_eq : r' + 1 = j := by omega
      simp [F, siftedAPFunc, if_neg h_lt, hr1_eq]
  simp_rw [h_congr] at h_step
  let PV₂ := Fintype.piFinset (fun _ : Fin (2 * m) ↦ V₂)
  have hPV₂ : PV₂.Nonempty := Fintype.piFinset_nonempty.mpr fun _ ↦ hV₂
  let c₀ : ℝ := ((B₀.card : ℝ) / (Fintype.card G : ℝ)) ^ (2 * m - 1)
  have h_smul :
      c₀ * (𝔼 t ∈ PV₂,
        lambdaAP j V₁ (siftedAPFunc (j - 1)
          (fun r' ↦ siftedFinset (A (r' + 1)) (fun i : Fin (2 * m) ↦ (r' + 1) • t i))
          (fun z ↦ ∏ i : Fin (2 * m), f (z + j • t i)))) =
        𝔼 t ∈ PV₂, c₀ *
          lambdaAP j V₁ (siftedAPFunc (j - 1)
            (fun r' ↦ siftedFinset (A (r' + 1)) (fun i : Fin (2 * m) ↦ (r' + 1) • t i))
            (fun z ↦ ∏ i : Fin (2 * m), f (z + j • t i))) := by
    simpa [smul_eq_mul] using
      (Finset.smul_expect c₀ PV₂ (fun t ↦
        lambdaAP j V₁ (siftedAPFunc (j - 1)
          (fun r' ↦ siftedFinset (A (r' + 1)) (fun i : Fin (2 * m) ↦ (r' + 1) • t i))
          (fun z ↦ ∏ i : Fin (2 * m), f (z + j • t i)))))
  rw [h_smul] at h_step
  have h_neg := neg_le_neg h_step
  rw [← Finset.expect_neg_distrib] at h_neg
  rcases Finset.exists_le_of_expect_le hPV₂ h_neg with ⟨t, ht, hle⟩
  have h_t := neg_le_neg_iff.mp hle
  refine ⟨t, ht, ?_⟩
  rw [mul_pow]
  have h_inv_pow :
      ((Fintype.card G : ℝ) / (B₀.card : ℝ)) ^ (2 * m) *
        (c₀ *
          lambdaAP j V₁ (siftedAPFunc (j - 1)
            (fun r' ↦ siftedFinset (A (r' + 1)) (fun i : Fin (2 * m) ↦ (r' + 1) • t i))
            (fun z ↦ ∏ i : Fin (2 * m), f (z + j • t i)))) =
        ((Fintype.card G : ℝ) / (B₀.card : ℝ)) *
          lambdaAP j V₁ (siftedAPFunc (j - 1)
            (fun r' ↦ siftedFinset (A (r' + 1)) (fun i : Fin (2 * m) ↦ (r' + 1) • t i))
            (fun z ↦ ∏ i : Fin (2 * m), f (z + j • t i))) := by
    dsimp [c₀]
    have h_split :
        ((Fintype.card G : ℝ) / (B₀.card : ℝ)) ^ (2 * m) =
          ((Fintype.card G : ℝ) / (B₀.card : ℝ)) *
            ((Fintype.card G : ℝ) / (B₀.card : ℝ)) ^ (2 * m - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    rw [h_split, mul_assoc, ← mul_assoc (((Fintype.card G : ℝ) / (B₀.card : ℝ)) ^ (2 * m - 1)),
      ← mul_pow, div_mul_div_cancel₀ hB₀_pos.ne', div_self hG_pos.ne', one_pow, one_mul]
  rw [← h_inv_pow]
  exact mul_le_mul_of_nonneg_left h_t (by positivity)

/- ### 6. Regular Bohr-Set Translation Invariance and Single-Scale Sifting Step -/

omit [Fintype G] in
/-- For any `W : Finset G`, `g : G → ℝ`, `x : G`, and `M : ℝ` with `∀ z, |g z| ≤ M`,
`|(∑ w ∈ W, g (w + x)) - (∑ w ∈ W, g w)| ≤ 2 * ((W \ W.image (· + x)).card : ℝ) * M`. -/
lemma abs_sum_add_sub_le_two_mul_card_sdiff (W : Finset G) (g : G → ℝ) (x : G) {M : ℝ}
    (hg : ∀ z : G, |g z| ≤ M) :
    |(∑ w ∈ W, g (w + x)) - (∑ w ∈ W, g w)| ≤
      2 * ((W \ W.image (· + x)).card : ℝ) * M := by
  let W_x := W.image (· + x)
  have h_inj : Set.InjOn (· + x) W := fun a _ b _ hab ↦ add_right_cancel hab
  have h_card_Wx : W_x.card = W.card := Finset.card_image_of_injOn h_inj
  have h_sdiff_eq : (W_x \ W).card = (W \ W_x).card := by
    have h1 := Finset.card_sdiff_add_card_inter W_x W
    have h2 := Finset.card_sdiff_add_card_inter W W_x
    rw [Finset.inter_comm W_x W, h_card_Wx] at h1
    omega
  have h_sum_image : (∑ w ∈ W, g (w + x)) = ∑ y ∈ W_x, g y :=
    (Finset.sum_image fun a _ b _ hab ↦ add_right_cancel hab).symm
  have h_split_W : (∑ w ∈ W, g w) = (∑ w ∈ W \ W_x, g w) + (∑ w ∈ W ∩ W_x, g w) := by
    have h_sub : W ∩ W_x ⊆ W := Finset.inter_subset_left
    have h_sum := (Finset.sum_sdiff h_sub (f := g)).symm
    rwa [Finset.sdiff_inter_self_left] at h_sum
  have h_split_Wx : (∑ y ∈ W_x, g y) = (∑ y ∈ W_x \ W, g y) + (∑ y ∈ W ∩ W_x, g y) := by
    have h_sub : W_x ∩ W ⊆ W_x := Finset.inter_subset_left
    have h_sum := (Finset.sum_sdiff h_sub (f := g)).symm
    rwa [Finset.sdiff_inter_self_left, Finset.inter_comm W_x W] at h_sum
  have h_diff : (∑ w ∈ W, g (w + x)) - (∑ w ∈ W, g w) =
      (∑ y ∈ W_x \ W, g y) - (∑ w ∈ W \ W_x, g w) := by
    rw [h_sum_image, h_split_W, h_split_Wx]
    ring
  have h_bound_W : |∑ w ∈ W \ W_x, g w| ≤ ((W \ W_x).card : ℝ) * M := by
    calc
      |∑ w ∈ W \ W_x, g w|
        ≤ ∑ w ∈ W \ W_x, |g w| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _w ∈ W \ W_x, M := Finset.sum_le_sum fun w _ ↦ hg w
      _ = ((W \ W_x).card : ℝ) * M := by simp
  have h_bound_Wx : |∑ y ∈ W_x \ W, g y| ≤ ((W \ W_x).card : ℝ) * M := by
    calc
      |∑ y ∈ W_x \ W, g y|
        ≤ ∑ y ∈ W_x \ W, |g y| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _y ∈ W_x \ W, M := Finset.sum_le_sum fun y _ ↦ hg y
      _ = ((W_x \ W).card : ℝ) * M := by simp
      _ = ((W \ W_x).card : ℝ) * M := by rw [← Nat.cast_inj.mpr h_sdiff_eq]
  rw [h_diff]
  calc
    |(∑ y ∈ W_x \ W, g y) - (∑ w ∈ W \ W_x, g w)|
      ≤ |∑ y ∈ W_x \ W, g y| + |∑ w ∈ W \ W_x, g w| := abs_sub _ _
    _ ≤ ((W \ W_x).card : ℝ) * M + ((W \ W_x).card : ℝ) * M := add_le_add h_bound_Wx h_bound_W
    _ = 2 * ((W \ W_x).card : ℝ) * M := by ring

/-- **Regular Bohr-Set Expectation Translation Invariance (`abs_expect_bohrSet_add_sub_le`):**
If `W = bohrSet Γ ρ_W` satisfies `(W.card : ℝ) ≤ (1 + ε / 4) * ((bohrSet Γ (ρ_W - δ)).card : ℝ)`
with `0 ≤ δ ≤ ρ_W`, then for every `x ∈ bohrSet Γ δ` and every `g : G → ℝ` bounded by `M`,
`|(𝔼 w ∈ W, g (w + x)) - (𝔼 w ∈ W, g w)| ≤ (ε / 2) * M`. -/
theorem abs_expect_bohrSet_add_sub_le (Γ : Finset (AddChar G ℂ)) {ρ_W δ ε M : ℝ}
    (hδ : 0 ≤ δ) (hδ_le : δ ≤ ρ_W) (hM_nonneg : 0 ≤ M)
    (h_reg : ((bohrSet Γ ρ_W).card : ℝ) ≤ (1 + ε / 4) * ((bohrSet Γ (ρ_W - δ)).card : ℝ))
    (g : G → ℝ) (hg : ∀ z : G, |g z| ≤ M)
    {x : G} (hx : x ∈ bohrSet Γ δ) :
    |(𝔼 w ∈ bohrSet Γ ρ_W, g (w + x)) - (𝔼 w ∈ bohrSet Γ ρ_W, g w)| ≤ (ε / 2) * M := by
  let W := bohrSet Γ ρ_W
  let W_minus := bohrSet Γ (ρ_W - δ)
  have hW_ne : W.Nonempty := bohrSet_nonempty Γ (hδ.trans hδ_le)
  have hW_pos : (0 : ℝ) < (W.card : ℝ) := by exact_mod_cast hW_ne.card_pos
  have h_sub_W : W_minus ⊆ W := bohrSet_mono Γ (by linarith)
  have h_sub_Wx : W_minus ⊆ W.image (· + x) := by
    intro w hw
    rw [Finset.mem_image]
    refine ⟨w - x, ?_, sub_add_cancel w x⟩
    have h_mem := sub_mem_bohrSet hw hx
    have h_eq : (ρ_W - δ) + δ = ρ_W := by ring
    rwa [h_eq] at h_mem
  have h_sdiff_sub : W \ W.image (· + x) ⊆ W \ W_minus :=
    Finset.sdiff_subset_sdiff (Finset.Subset.refl W) h_sub_Wx
  have h_sdiff_card : ((W \ W.image (· + x)).card : ℝ) ≤ (ε / 4) * (W.card : ℝ) := by
    have h_le1 : (W \ W.image (· + x)).card ≤ (W \ W_minus).card :=
      Finset.card_le_card h_sdiff_sub
    have h_add : (W \ W_minus).card + W_minus.card = W.card :=
      Finset.card_sdiff_add_card_eq_card h_sub_W
    have h_add_real : ((W \ W_minus).card : ℝ) + (W_minus.card : ℝ) = (W.card : ℝ) := by
      exact_mod_cast h_add
    have h_le1_real : ((W \ W.image (· + x)).card : ℝ) ≤ ((W \ W_minus).card : ℝ) := by
      exact_mod_cast h_le1
    have h_Wm_le : (W_minus.card : ℝ) ≤ (W.card : ℝ) := by
      exact_mod_cast Finset.card_le_card h_sub_W
    have hε_nonneg : 0 ≤ ε := by
      have hWm_pos : (0 : ℝ) < (W_minus.card : ℝ) := by
        exact_mod_cast (bohrSet_nonempty Γ (by linarith)).card_pos
      nlinarith
    nlinarith
  rw [Finset.expect_eq_sum_div_card, Finset.expect_eq_sum_div_card, ← sub_div,
    abs_div, abs_of_pos hW_pos, div_le_iff₀ hW_pos]
  calc
    |(∑ w ∈ W, g (w + x)) - (∑ w ∈ W, g w)|
      ≤ 2 * ((W \ W.image (· + x)).card : ℝ) * M :=
        abs_sum_add_sub_le_two_mul_card_sdiff W g x hg
    _ ≤ 2 * ((ε / 4) * (W.card : ℝ)) * M := by gcongr
    _ = (ε / 2) * M * (W.card : ℝ) := by ring

omit [Fintype G] in
/-- Pointwise bound on the product `∏ r ∈ Finset.Ico 1 (j + 1), siftedAPFunc j A f r (x + r • u₁)`. -/
lemma abs_prod_Ico_siftedAPFunc_le {j : ℕ} (hj : 1 ≤ j) (A : ℕ → Finset G) (f : G → ℝ) {M : ℝ}
    (hM_nonneg : 0 ≤ M) (hf : ∀ z : G, |f z| ≤ M) (x u₁ : G) :
    |∏ r ∈ Finset.Ico 1 (j + 1), siftedAPFunc j A f r (x + r • u₁)| ≤ M := by
  have h_split : Finset.Ico 1 (j + 1) = insert j (Finset.Ico 1 j) := by
    ext r
    simp only [Finset.mem_Ico, Finset.mem_insert]
    omega
  have hj_notMem : j ∉ Finset.Ico 1 j := by simp
  rw [h_split, Finset.prod_insert hj_notMem, abs_mul]
  have h_j : |siftedAPFunc j A f j (x + j • u₁)| ≤ M := by
    simp [siftedAPFunc, hf (x + j • u₁)]
  have h_rest : |∏ r ∈ Finset.Ico 1 j, siftedAPFunc j A f r (x + r • u₁)| ≤ 1 := by
    rw [Finset.abs_prod]
    refine Finset.prod_le_one (fun r _ ↦ abs_nonneg _) fun r hr ↦ ?_
    have hr_lt : r < j := (Finset.mem_Ico.mp hr).2
    simp only [siftedAPFunc, if_pos hr_lt, abs_of_nonneg (indSet_nonneg _ _)]
    exact indSet_le_one _ _
  calc
    |siftedAPFunc j A f j (x + j • u₁)| *
        |∏ r ∈ Finset.Ico 1 j, siftedAPFunc j A f r (x + r • u₁)|
      ≤ M * 1 := mul_le_mul h_j h_rest (abs_nonneg _) hM_nonneg
    _ = M := mul_one M

/-- On a regular Bohr set `V₁ = bohrSet Γ ρ₁`, averaging the step shift over `u₂ ∈ bohrSet Γ δ`
changes the `B₀`-normalized `lambdaAP (j + 1) V₁ (siftedAPFunc j A f)` by at most `(ε / 2) * M`. -/
theorem abs_expect_lambdaAP_siftedAPFunc_sub_le {j : ℕ} (hj : 1 ≤ j)
    (Γ : Finset (AddChar G ℂ)) {ρ₁ δ ε M : ℝ}
    (hδ : 0 ≤ δ) (hδ_le : δ ≤ ρ₁) (hM_nonneg : 0 ≤ M)
    (h_reg : ((bohrSet Γ ρ₁).card : ℝ) ≤ (1 + ε / 4) * ((bohrSet Γ (ρ₁ - δ)).card : ℝ))
    {B₀ : Finset G} (hB₀ : B₀.Nonempty)
    (A : ℕ → Finset G) (hA0 : (A 0).card ≤ B₀.card)
    (f : G → ℝ) (hf : ∀ z : G, |f z| ≤ M) :
    |((Fintype.card G : ℝ) / (B₀.card : ℝ)) *
        (𝔼 u₂ ∈ bohrSet Γ δ,
          lambdaAP (j + 1) (bohrSet Γ ρ₁) (fun r z ↦ siftedAPFunc j A f r (z + r • u₂))) -
      ((Fintype.card G : ℝ) / (B₀.card : ℝ)) *
        lambdaAP (j + 1) (bohrSet Γ ρ₁) (siftedAPFunc j A f)| ≤ (ε / 2) * M := by
  let V₁ := bohrSet Γ ρ₁
  let V₂ := bohrSet Γ δ
  let F := siftedAPFunc j A f
  have hV₂_ne : V₂.Nonempty := bohrSet_nonempty Γ hδ
  have hB₀_pos : (0 : ℝ) < (B₀.card : ℝ) := by exact_mod_cast hB₀.card_pos
  have hG_pos : (0 : ℝ) < (Fintype.card G : ℝ) := by
    have : Nonempty G := ⟨hB₀.choose⟩
    positivity
  have hε_nonneg : 0 ≤ ε := by
    have hWm_pos : (0 : ℝ) < ((bohrSet Γ (ρ₁ - δ)).card : ℝ) := by
      exact_mod_cast (bohrSet_nonempty Γ (by linarith)).card_pos
    have hW_ge : ((bohrSet Γ (ρ₁ - δ)).card : ℝ) ≤ (V₁.card : ℝ) := by
      exact_mod_cast Finset.card_le_card (bohrSet_mono Γ (by linarith))
    nlinarith
  have h_u2 : ∀ u₂ ∈ V₂,
      |lambdaAP (j + 1) V₁ (fun r z ↦ F r (z + r • u₂)) - lambdaAP (j + 1) V₁ F| ≤
        ((B₀.card : ℝ) / (Fintype.card G : ℝ)) * ((ε / 2) * M) := by
    intro u₂ hu₂
    rw [lambdaAP_eq_expect_mul_dualAP (by omega), lambdaAP_eq_expect_mul_dualAP (by omega),
      ← Finset.expect_sub_distrib]
    have h_pt : ∀ x : G,
        |(fun r z ↦ F r (z + r • u₂)) 0 x * dualAP (j + 1) V₁ (fun r z ↦ F r (z + r • u₂)) x -
            F 0 x * dualAP (j + 1) V₁ F x| ≤
          indSet (A 0) x * ((ε / 2) * M) := by
      intro x
      have hj0 : 0 < j := hj
      have hF0_shift : (fun r z ↦ F r (z + r • u₂)) 0 x = indSet (A 0) x := by
        simp [F, siftedAPFunc, hj0]
      have hF0 : F 0 x = indSet (A 0) x := by
        simp [F, siftedAPFunc, hj0]
      rw [hF0_shift, hF0, ← mul_sub, abs_mul, abs_of_nonneg (indSet_nonneg (A 0) x)]
      refine mul_le_mul_of_nonneg_left ?_ (indSet_nonneg (A 0) x)
      unfold dualAP
      let g_x : G → ℝ := fun u₁ ↦ ∏ r ∈ Finset.Ico 1 (j + 1), F r (x + r • u₁)
      have h_eq_shift :
          (𝔼 d ∈ V₁, ∏ r ∈ Finset.Ico 1 (j + 1), (fun r z ↦ F r (z + r • u₂)) r (x + r • d)) =
            𝔼 d ∈ V₁, g_x (d + u₂) := by
        refine Finset.expect_congr rfl fun d _ ↦ ?_
        refine Finset.prod_congr rfl fun r _ ↦ ?_
        dsimp
        rw [nsmul_add, add_assoc]
      rw [h_eq_shift]
      exact abs_expect_bohrSet_add_sub_le Γ hδ hδ_le hM_nonneg h_reg g_x
        (fun u₁ ↦ abs_prod_Ico_siftedAPFunc_le hj A f hM_nonneg hf x u₁) hu₂
    have h_exp_indSet : (𝔼 x : G, indSet (A 0) x) ≤ (B₀.card : ℝ) / (Fintype.card G : ℝ) := by
      have h_sum_ind : (∑ x : G, indSet (A 0) x) = ((A 0).card : ℝ) := by
        simp [indSet]
      rw [Fintype.expect_eq_sum_div_card, h_sum_ind]
      gcongr
    have h_abs_exp :
        |𝔼 x : G, ((fun r z ↦ F r (z + r • u₂)) 0 x *
            dualAP (j + 1) V₁ (fun r z ↦ F r (z + r • u₂)) x - F 0 x * dualAP (j + 1) V₁ F x)| ≤
          𝔼 x : G, |(fun r z ↦ F r (z + r • u₂)) 0 x *
            dualAP (j + 1) V₁ (fun r z ↦ F r (z + r • u₂)) x - F 0 x * dualAP (j + 1) V₁ F x| := by
      rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card,
        abs_div, abs_of_pos hG_pos]
      exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) hG_pos.le
    calc
      |𝔼 x : G, ((fun r z ↦ F r (z + r • u₂)) 0 x *
          dualAP (j + 1) V₁ (fun r z ↦ F r (z + r • u₂)) x - F 0 x * dualAP (j + 1) V₁ F x)|
        ≤ 𝔼 x : G, |(fun r z ↦ F r (z + r • u₂)) 0 x *
            dualAP (j + 1) V₁ (fun r z ↦ F r (z + r • u₂)) x - F 0 x * dualAP (j + 1) V₁ F x| :=
          h_abs_exp
      _ ≤ 𝔼 x : G, indSet (A 0) x * ((ε / 2) * M) :=
          Finset.expect_le_expect fun x _ ↦ h_pt x
      _ = (𝔼 x : G, indSet (A 0) x) * ((ε / 2) * M) := by
          rw [← Finset.expect_mul]
      _ ≤ ((B₀.card : ℝ) / (Fintype.card G : ℝ)) * ((ε / 2) * M) :=
          mul_le_mul_of_nonneg_right h_exp_indSet (by positivity)
  rw [← mul_sub, abs_mul, abs_of_pos (div_pos hG_pos hB₀_pos)]
  have h_const : lambdaAP (j + 1) V₁ F = 𝔼 _u₂ ∈ V₂, lambdaAP (j + 1) V₁ F :=
    (Finset.expect_const hV₂_ne _).symm
  have h_avg_sub :
      (𝔼 u₂ ∈ V₂, lambdaAP (j + 1) V₁ (fun r z ↦ F r (z + r • u₂))) - lambdaAP (j + 1) V₁ F =
        𝔼 u₂ ∈ V₂, (lambdaAP (j + 1) V₁ (fun r z ↦ F r (z + r • u₂)) - lambdaAP (j + 1) V₁ F) := by
    rw [Finset.expect_sub_distrib, ← h_const]
  rw [h_avg_sub]
  have hV₂_pos : (0 : ℝ) < (V₂.card : ℝ) := by exact_mod_cast hV₂_ne.card_pos
  have h_abs_avg :
      |𝔼 u₂ ∈ V₂, (lambdaAP (j + 1) V₁ (fun r z ↦ F r (z + r • u₂)) - lambdaAP (j + 1) V₁ F)| ≤
        𝔼 u₂ ∈ V₂, |lambdaAP (j + 1) V₁ (fun r z ↦ F r (z + r • u₂)) - lambdaAP (j + 1) V₁ F| := by
    rw [Finset.expect_eq_sum_div_card, Finset.expect_eq_sum_div_card,
      abs_div, abs_of_pos hV₂_pos]
    exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) hV₂_pos.le
  have h_avg_le :
      |𝔼 u₂ ∈ V₂, (lambdaAP (j + 1) V₁ (fun r z ↦ F r (z + r • u₂)) - lambdaAP (j + 1) V₁ F)| ≤
        ((B₀.card : ℝ) / (Fintype.card G : ℝ)) * ((ε / 2) * M) := by
    calc
      |𝔼 u₂ ∈ V₂, (lambdaAP (j + 1) V₁ (fun r z ↦ F r (z + r • u₂)) - lambdaAP (j + 1) V₁ F)|
        ≤ 𝔼 u₂ ∈ V₂, |lambdaAP (j + 1) V₁ (fun r z ↦ F r (z + r • u₂)) - lambdaAP (j + 1) V₁ F| :=
          h_abs_avg
      _ ≤ 𝔼 _u₂ ∈ V₂, ((B₀.card : ℝ) / (Fintype.card G : ℝ)) * ((ε / 2) * M) :=
          Finset.expect_le_expect fun u₂ hu₂ ↦ h_u2 u₂ hu₂
      _ = ((B₀.card : ℝ) / (Fintype.card G : ℝ)) * ((ε / 2) * M) :=
          Finset.expect_const hV₂_ne _
  have h_nonneg : 0 ≤ (Fintype.card G : ℝ) / (B₀.card : ℝ) := div_nonneg hG_pos.le hB₀_pos.le
  calc
    ((Fintype.card G : ℝ) / (B₀.card : ℝ)) *
        |𝔼 u₂ ∈ V₂, (lambdaAP (j + 1) V₁ (fun r z ↦ F r (z + r • u₂)) - lambdaAP (j + 1) V₁ F)|
      ≤ ((Fintype.card G : ℝ) / (B₀.card : ℝ)) *
          (((B₀.card : ℝ) / (Fintype.card G : ℝ)) * ((ε / 2) * M)) :=
        mul_le_mul_of_nonneg_left h_avg_le h_nonneg
    _ = (ε / 2) * M := by
        rw [← mul_assoc, div_mul_div_cancel₀ hB₀_pos.ne', div_self hG_pos.ne', one_mul]

/-- **Single-Scale Regular Bohr-Set Sifting Step (`siftedAPFunc_regular_step`):**
On a regular Bohr set `V₁ = bohrSet Γ ρ₁` with regularity scale `δ`, sifting `siftedAPFunc j A f`
reduces `lambdaAP (j + 1) V₁` to `lambdaAP j V₁` on the *exact same* step set `V₁`! -/
theorem siftedAPFunc_regular_step {j : ℕ} (hj : 1 ≤ j)
    (Γ : Finset (AddChar G ℂ)) {ρ₁ δ ε M : ℝ}
    (hδ : 0 ≤ δ) (hδ_le : δ ≤ ρ₁) (hM_nonneg : 0 ≤ M)
    (h_reg : ((bohrSet Γ ρ₁).card : ℝ) ≤ (1 + ε / 4) * ((bohrSet Γ (ρ₁ - δ)).card : ℝ))
    {B₀ : Finset G} (hB₀ : B₀.Nonempty)
    (A : ℕ → Finset G) (hA0 : (A 0).card ≤ B₀.card)
    (f : G → ℝ) (hf : ∀ z : G, |f z| ≤ M)
    {m : ℕ} (hm : 1 ≤ m) :
    ∃ t ∈ Fintype.piFinset (fun _ : Fin (2 * m) ↦ bohrSet Γ δ),
      (((Fintype.card G : ℝ) / (B₀.card : ℝ)) *
        lambdaAP (j + 1) (bohrSet Γ ρ₁) (siftedAPFunc j A f)) ^ (2 * m) ≤
        (2 : ℝ) ^ (2 * m) *
          (((Fintype.card G : ℝ) / (B₀.card : ℝ)) *
            lambdaAP j (bohrSet Γ ρ₁) (siftedAPFunc (j - 1)
              (fun r' ↦ siftedFinset (A (r' + 1)) (fun i : Fin (2 * m) ↦ (r' + 1) • t i))
              (fun z ↦ ∏ i : Fin (2 * m), f (z + j • t i))) +
            ((ε / 2) * M) ^ (2 * m)) := by
  let V₁ := bohrSet Γ ρ₁
  let V₂ := bohrSet Γ δ
  have hV₁ : V₁.Nonempty := bohrSet_nonempty Γ (hδ.trans hδ_le)
  have hV₂ : V₂.Nonempty := bohrSet_nonempty Γ hδ
  rcases siftedAPFunc_step_reduction_rel hj hB₀ hV₁ hV₂ A hA0 f hm with ⟨t, ht, h_rel⟩
  refine ⟨t, ht, ?_⟩
  let X := ((Fintype.card G : ℝ) / (B₀.card : ℝ)) * lambdaAP (j + 1) V₁ (siftedAPFunc j A f)
  let Y := ((Fintype.card G : ℝ) / (B₀.card : ℝ)) *
    (𝔼 u₂ ∈ V₂, lambdaAP (j + 1) V₁ (fun r z ↦ siftedAPFunc j A f r (z + r • u₂)))
  have h_diff : |Y - X| ≤ (ε / 2) * M :=
    abs_expect_lambdaAP_siftedAPFunc_sub_le hj Γ hδ hδ_le hM_nonneg h_reg hB₀ A hA0 f hf
  have h_pow_diff : (Y - X) ^ (2 * m) ≤ ((ε / 2) * M) ^ (2 * m) := by
    have h_abs_pow : (Y - X) ^ (2 * m) = |Y - X| ^ (2 * m) := by
      rw [pow_mul, pow_mul, ← sq_abs]
    rw [h_abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) h_diff (2 * m)
  have h_X_le : X ^ (2 * m) ≤ (2 : ℝ) ^ (2 * m) * (Y ^ (2 * m) + (Y - X) ^ (2 * m)) := by
    have h1 := sub_pow_two_mul_le Y (Y - X) m
    rwa [sub_sub_cancel] at h1
  calc
    X ^ (2 * m)
      ≤ (2 : ℝ) ^ (2 * m) * (Y ^ (2 * m) + (Y - X) ^ (2 * m)) := h_X_le
    _ ≤ (2 : ℝ) ^ (2 * m) *
          (((Fintype.card G : ℝ) / (B₀.card : ℝ)) *
            lambdaAP j V₁ (siftedAPFunc (j - 1)
              (fun r' ↦ siftedFinset (A (r' + 1)) (fun i : Fin (2 * m) ↦ (r' + 1) • t i))
              (fun z ↦ ∏ i : Fin (2 * m), f (z + j • t i))) +
            ((ε / 2) * M) ^ (2 * m)) := by
        gcongr

/- ### 7. Unnormalized `indSet` Local Bogolyubov and 2-Set Step-Elimination Convolution Identity -/

omit [AddCommGroup G] [DecidableEq G] in
lemma abs_expect_univ_le [Nonempty G] (f : G → ℝ) :
    |𝔼 x : G, f x| ≤ 𝔼 x : G, |f x| := by
  have hG_pos : (0 : ℝ) < (Fintype.card G : ℝ) := by positivity
  rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card,
    abs_div, abs_of_pos hG_pos]
  exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) hG_pos.le

omit [AddCommGroup G] [DecidableEq G] in
lemma coe_dens_eq (A : Finset G) :
    (A.dens : ℝ) = (A.card : ℝ) / (Fintype.card G : ℝ) := by
  push_cast [Finset.dens]
  rfl

omit [DecidableEq G] in
lemma nConv_left_comm (g₁ g₂ f : G → ℝ) (y : G) :
    nConv g₁ (nConv g₂ f) y = nConv g₂ (nConv g₁ f) y := by
  dsimp [nConv]
  simp_rw [← smul_eq_mul, Finset.smul_expect, smul_eq_mul]
  rw [Finset.expect_comm]
  refine Finset.expect_congr rfl fun x₁ _ ↦ ?_
  refine Finset.expect_congr rfl fun x₂ _ ↦ ?_
  have h_sub : y - x₁ - x₂ = y - x₂ - x₁ := by abel
  rw [h_sub]
  ring

lemma nConv_indSet_eq_dens_mul_nConv_muSet (A : Finset G) (f : G → ℝ) (y : G) :
    nConv (indSet A) f y = (A.dens : ℝ) * nConv (muSet A) f y := by
  rw [coe_dens_eq]
  dsimp [nConv]
  have h_eq : ∀ x : G, indSet A x * f (y - x) =
      ((A.card : ℝ) / (Fintype.card G : ℝ)) * (muSet A x * f (y - x)) := by
    intro x
    rw [indSet_eq_dens_mul_muSet, mul_assoc]
  simp_rw [h_eq, ← Finset.mul_expect]

omit [DecidableEq G] in
lemma nConv_const_mul_right (g f : G → ℝ) (c : ℝ) (y : G) :
    nConv g (fun x ↦ c * f x) y = c * nConv g f y := by
  dsimp [nConv]
  have h_eq : ∀ x : G, g x * (c * f (y - x)) = c * (g x * f (y - x)) := fun _ ↦ by ring
  simp_rw [h_eq, ← Finset.mul_expect]

/-- **Unnormalized Indicator Local Bogolyubov Smoothing (`inner_product_indSet_local_bogolyubov_rel`):**
Converting `inner_product_local_bogolyubov_rel` from `muSet B₁, muSet B₂` to unnormalized indicators
`indSet B₁, indSet B₂` normalized only by `s` (e.g. `s = B₀.dens`) cancels `(s / B₁.dens) ^ (2 * m)`
against `(B₁.dens / s) ^ (2 * m)` identically! -/
theorem inner_product_indSet_local_bogolyubov_rel
    {X : Finset G} (hX : X.Nonempty) (Γ Λ : Finset (AddChar G ℂ)) {ρ_W δ ε : ℝ}
    (hδ : 0 ≤ δ) (hδ_le : δ ≤ ρ_W) (hε : 0 ≤ ε)
    (h_reg : ((bohrSet Γ ρ_W).card : ℝ) ≤ (1 + ε / 4) * ((bohrSet Γ (ρ_W - δ)).card : ℝ))
    (hΛ : ∀ ψ ∈ largeSpectrum X (1 / 2),
      ∃ ψ₁ ∈ Finset.addSpan Λ, ∃ φ ∈ largeSpectrum (bohrSet Γ ρ_W) (1 / 2), ψ = ψ₁ + φ)
    {B₁ : Finset G} (hB₁ : B₁.Nonempty) (B₂ : Finset G)
    {s : ℝ} (hs₁ : (B₁.dens : ℝ) ≤ s) (hs₂ : (B₂.dens : ℝ) ≤ s)
    {f : G → ℝ} (hf : (𝔼 x : G, (f x) ^ 2) ≤ s)
    {m : ℕ} (hm : 0 < m) (t : ℕ) {B_err : ℝ} (hB_err : 0 ≤ B_err)
    (hF : ∀ z ∈ X, (𝔼 y : G, (nConv (muSet B₁) f (y - z) -
      nConv (muSet B₁) f y) ^ (2 * m)) ≤ s * B_err) :
    ((1 / s ^ 2) *
      (𝔼 y : G, indSet B₂ y *
        (nConv (muSet (bohrSet (Γ ∪ Λ) δ)) (nConv (indSet B₁) f) y -
          nConv (indSet B₁) f y))) ^ (2 * m) ≤
      (4 : ℝ) ^ (2 * m) * (2 * (t : ℝ) ^ (2 * m) * B_err) +
        (2 : ℝ) ^ (2 * m) * ((Λ.card : ℝ) * δ + ε + 2 / (2 : ℝ) ^ t) ^ (2 * m) := by
  let V := bohrSet (Γ ∪ Λ) δ
  have hB₁_pos : (0 : ℝ) < (B₁.dens : ℝ) := by exact_mod_cast hB₁.dens_pos
  have hs_pos : 0 < s := lt_of_lt_of_le hB₁_pos hs₁
  have hB₂_nonneg : (0 : ℝ) ≤ (B₂.dens : ℝ) := by positivity
  let I_mu : ℝ :=
    𝔼 y : G, muSet B₂ y * (nConv (muSet V) (nConv (muSet B₁) f) y - nConv (muSet B₁) f y)
  have h_ind_eq :
      (𝔼 y : G, indSet B₂ y *
        (nConv (muSet V) (nConv (indSet B₁) f) y - nConv (indSet B₁) f y)) =
        (B₂.dens : ℝ) * (B₁.dens : ℝ) * I_mu := by
    have h_inner : ∀ y : G,
        indSet B₂ y * (nConv (muSet V) (nConv (indSet B₁) f) y - nConv (indSet B₁) f y) =
          ((B₂.dens : ℝ) * (B₁.dens : ℝ)) *
            (muSet B₂ y * (nConv (muSet V) (nConv (muSet B₁) f) y - nConv (muSet B₁) f y)) := by
      intro y
      have h1 : nConv (indSet B₁) f = fun x ↦ (B₁.dens : ℝ) * nConv (muSet B₁) f x := by
        ext x
        exact nConv_indSet_eq_dens_mul_nConv_muSet B₁ f x
      rw [h1, nConv_const_mul_right]
      have h2 : indSet B₂ y = (B₂.dens : ℝ) * muSet B₂ y := by
        rw [coe_dens_eq, indSet_eq_dens_mul_muSet]
      rw [h2]
      ring
    simp_rw [h_inner, ← Finset.mul_expect]
    rfl
  have h_lhs_eq :
      ((1 / s ^ 2) *
        (𝔼 y : G, indSet B₂ y *
          (nConv (muSet V) (nConv (indSet B₁) f) y - nConv (indSet B₁) f y))) ^ (2 * m) =
        ((B₂.dens : ℝ) / s) ^ (2 * m - 1) * ((B₁.dens : ℝ) / s) ^ (2 * m) *
          ((1 / s) * ((B₂.dens : ℝ) * I_mu ^ (2 * m))) := by
    rw [h_ind_eq]
    have h_base : (1 / s ^ 2) * ((B₂.dens : ℝ) * (B₁.dens : ℝ) * I_mu) =
        ((B₂.dens : ℝ) / s) * ((B₁.dens : ℝ) / s) * I_mu := by ring
    rw [h_base, mul_pow, mul_pow]
    have h_pow_B₂ : ((B₂.dens : ℝ) / s) ^ (2 * m) =
        ((B₂.dens : ℝ) / s) ^ (2 * m - 1) * ((B₂.dens : ℝ) / s) := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    rw [h_pow_B₂]
    ring
  rw [h_lhs_eq]
  have h_bog := inner_product_local_bogolyubov_rel
    hX Γ Λ hδ hδ_le hε h_reg hΛ hB₁ B₂ hs₁ hf hm t hF
  have h_r1_le : ((B₂.dens : ℝ) / s) ^ (2 * m - 1) ≤ 1 :=
    pow_le_one₀ (div_nonneg hB₂_nonneg hs_pos.le) ((div_le_one hs_pos).mpr hs₂)
  have h_r2_le : ((B₁.dens : ℝ) / s) ^ (2 * m) ≤ 1 :=
    pow_le_one₀ (div_nonneg hB₁_pos.le hs_pos.le) ((div_le_one hs_pos).mpr hs₁)
  have h_r3_le : ((B₂.dens : ℝ) / s) ^ (2 * m) ≤ 1 :=
    pow_le_one₀ (div_nonneg hB₂_nonneg hs_pos.le) ((div_le_one hs_pos).mpr hs₂)
  let E₀ : ℝ := (Λ.card : ℝ) * δ + ε + 2 / (2 : ℝ) ^ t
  have hE₀_nonneg : 0 ≤ E₀ := by
    dsimp [E₀]
    positivity
  have h_cancel :
      ((B₁.dens : ℝ) / s) ^ (2 * m) * (E₀ * (s / (B₁.dens : ℝ))) ^ (2 * m) =
        E₀ ^ (2 * m) := by
    rw [← mul_pow]
    congr 1
    field_simp [hB₁_pos.ne', hs_pos.ne']
  have h_combine_B₂ :
      ((B₂.dens : ℝ) / s) ^ (2 * m - 1) * ((B₂.dens : ℝ) / s) =
        ((B₂.dens : ℝ) / s) ^ (2 * m) := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  calc
    ((B₂.dens : ℝ) / s) ^ (2 * m - 1) * ((B₁.dens : ℝ) / s) ^ (2 * m) *
        ((1 / s) * ((B₂.dens : ℝ) * I_mu ^ (2 * m)))
      ≤ ((B₂.dens : ℝ) / s) ^ (2 * m - 1) * ((B₁.dens : ℝ) / s) ^ (2 * m) *
          ((1 / s) * ((4 : ℝ) ^ (2 * m) * (2 * (t : ℝ) ^ (2 * m) * (s * B_err)) +
            (B₂.dens : ℝ) * (2 : ℝ) ^ (2 * m) * (E₀ * (s / (B₁.dens : ℝ))) ^ (2 * m))) := by
        gcongr
    _ = (((B₂.dens : ℝ) / s) ^ (2 * m - 1) * ((B₁.dens : ℝ) / s) ^ (2 * m)) *
          ((4 : ℝ) ^ (2 * m) * (2 * (t : ℝ) ^ (2 * m) * B_err)) +
        (((B₂.dens : ℝ) / s) ^ (2 * m - 1) * ((B₂.dens : ℝ) / s)) *
          (2 : ℝ) ^ (2 * m) *
          (((B₁.dens : ℝ) / s) ^ (2 * m) * (E₀ * (s / (B₁.dens : ℝ))) ^ (2 * m)) := by
        field_simp [hs_pos.ne']
    _ = (((B₂.dens : ℝ) / s) ^ (2 * m - 1) * ((B₁.dens : ℝ) / s) ^ (2 * m)) *
          ((4 : ℝ) ^ (2 * m) * (2 * (t : ℝ) ^ (2 * m) * B_err)) +
        ((B₂.dens : ℝ) / s) ^ (2 * m) * (2 : ℝ) ^ (2 * m) * E₀ ^ (2 * m) := by
        rw [h_combine_B₂, h_cancel]
    _ ≤ (1 * 1) * ((4 : ℝ) ^ (2 * m) * (2 * (t : ℝ) ^ (2 * m) * B_err)) +
        1 * (2 : ℝ) ^ (2 * m) * E₀ ^ (2 * m) := by
        gcongr
    _ = (4 : ℝ) ^ (2 * m) * (2 * (t : ℝ) ^ (2 * m) * B_err) +
        (2 : ℝ) ^ (2 * m) * E₀ ^ (2 * m) := by ring

/-- When `B₁` has small density `B₁.dens ≤ θ * s` (including `B₁ = ∅`), the unnormalized inner product
is trivially bounded by `2 * θ * M` for any nonempty `V`. -/
lemma abs_inner_product_indSet_le_of_dens_le
    {V B₁ B₂ : Finset G} (hV : V.Nonempty)
    {s θ M : ℝ} (hs : 0 < s) (hθ : 0 ≤ θ) (hM : 0 ≤ M)
    (hB₁ : (B₁.dens : ℝ) ≤ θ * s) (hB₂ : (B₂.dens : ℝ) ≤ s)
    {f : G → ℝ} (hf : ∀ x : G, |f x| ≤ M) :
    |(1 / s ^ 2) *
      (𝔼 y : G, indSet B₂ y *
        (nConv (muSet V) (nConv (indSet B₁) f) y -
          nConv (indSet B₁) f y))| ≤ 2 * θ * M := by
  have : Nonempty G := ⟨hV.choose⟩
  have h_expect_ind : ∀ A : Finset G, (𝔼 x : G, indSet A x) = (A.dens : ℝ) := by
    intro A
    rw [coe_dens_eq]
    simp [indSet, Fintype.expect_eq_sum_div_card]
  have h_nConv_B₁ : ∀ y : G, |nConv (indSet B₁) f y| ≤ θ * s * M := by
    intro y
    calc
      |nConv (indSet B₁) f y|
        ≤ 𝔼 x : G, |indSet B₁ x * f (y - x)| :=
          abs_expect_univ_le _
      _ ≤ 𝔼 x : G, indSet B₁ x * M := by
          refine Finset.expect_le_expect fun x _ ↦ ?_
          rw [abs_mul, abs_of_nonneg (indSet_nonneg B₁ x)]
          exact mul_le_mul_of_nonneg_left (hf (y - x)) (indSet_nonneg B₁ x)
      _ = (𝔼 x : G, indSet B₁ x) * M := by rw [← Finset.expect_mul]
      _ = (B₁.dens : ℝ) * M := by rw [h_expect_ind B₁]
      _ ≤ (θ * s) * M := mul_le_mul_of_nonneg_right hB₁ hM
  have h_nConv_V : ∀ y : G, |nConv (muSet V) (nConv (indSet B₁) f) y| ≤ θ * s * M := by
    intro y
    calc
      |nConv (muSet V) (nConv (indSet B₁) f) y|
        ≤ 𝔼 x : G, |muSet V x * nConv (indSet B₁) f (y - x)| :=
          abs_expect_univ_le _
      _ ≤ 𝔼 x : G, muSet V x * (θ * s * M) := by
          refine Finset.expect_le_expect fun x _ ↦ ?_
          rw [abs_mul, abs_of_nonneg (muSet_nonneg V x)]
          exact mul_le_mul_of_nonneg_left (h_nConv_B₁ (y - x)) (muSet_nonneg V x)
      _ = (𝔼 x : G, muSet V x) * (θ * s * M) := by rw [← Finset.expect_mul]
      _ = θ * s * M := by rw [expect_muSet hV, one_mul]
  have h_diff : ∀ y : G,
      |nConv (muSet V) (nConv (indSet B₁) f) y - nConv (indSet B₁) f y| ≤ 2 * (θ * s * M) := by
    intro y
    have h1 := abs_sub (nConv (muSet V) (nConv (indSet B₁) f) y) (nConv (indSet B₁) f y)
    linarith [h_nConv_V y, h_nConv_B₁ y]
  have h_exp :
      |𝔼 y : G, indSet B₂ y *
        (nConv (muSet V) (nConv (indSet B₁) f) y - nConv (indSet B₁) f y)| ≤
        s ^ 2 * (2 * θ * M) := by
    calc
      |𝔼 y : G, indSet B₂ y *
          (nConv (muSet V) (nConv (indSet B₁) f) y - nConv (indSet B₁) f y)|
        ≤ 𝔼 y : G, |indSet B₂ y *
            (nConv (muSet V) (nConv (indSet B₁) f) y - nConv (indSet B₁) f y)| :=
          abs_expect_univ_le _
      _ ≤ 𝔼 y : G, indSet B₂ y * (2 * (θ * s * M)) := by
          refine Finset.expect_le_expect fun y _ ↦ ?_
          rw [abs_mul, abs_of_nonneg (indSet_nonneg B₂ y)]
          exact mul_le_mul_of_nonneg_left (h_diff y) (indSet_nonneg B₂ y)
      _ = (𝔼 y : G, indSet B₂ y) * (2 * (θ * s * M)) := by rw [← Finset.expect_mul]
      _ = (B₂.dens : ℝ) * (2 * (θ * s * M)) := by rw [h_expect_ind B₂]
      _ ≤ s * (2 * (θ * s * M)) := by gcongr
      _ = s ^ 2 * (2 * θ * M) := by ring
  rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / s ^ 2)]
  calc
    (1 / s ^ 2) *
        |𝔼 y : G, indSet B₂ y *
          (nConv (muSet V) (nConv (indSet B₁) f) y - nConv (indSet B₁) f y)|
      ≤ (1 / s ^ 2) * (s ^ 2 * (2 * θ * M)) := by gcongr
    _ = 2 * θ * M := by field_simp [hs.ne']

lemma sum_norm_fourierCoeff_nConv_le_of_expect_sq_le
    [Nonempty G] {g f : G → ℝ} {s : ℝ}
    (hg : (𝔼 x : G, (g x) ^ 2) ≤ s) (hf : (𝔼 x : G, (f x) ^ 2) ≤ s) :
    (∑ ψ : AddChar G ℂ, ‖fourierCoeff (nConv g f) ψ‖) ≤ s := by
  have h_amgm : ∀ ψ : AddChar G ℂ,
      ‖fourierCoeff (nConv g f) ψ‖ ≤
        (‖fourierCoeff g ψ‖ ^ 2 + ‖fourierCoeff f ψ‖ ^ 2) / 2 := by
    intro ψ
    rw [fourierCoeff_nConv, norm_mul]
    linarith [sq_nonneg (‖fourierCoeff g ψ‖ - ‖fourierCoeff f ψ‖)]
  calc
    (∑ ψ : AddChar G ℂ, ‖fourierCoeff (nConv g f) ψ‖)
      ≤ ∑ ψ : AddChar G ℂ, (‖fourierCoeff g ψ‖ ^ 2 + ‖fourierCoeff f ψ‖ ^ 2) / 2 :=
        Finset.sum_le_sum fun ψ _ ↦ h_amgm ψ
    _ = ((∑ ψ : AddChar G ℂ, ‖fourierCoeff g ψ‖ ^ 2) +
          (∑ ψ : AddChar G ℂ, ‖fourierCoeff f ψ‖ ^ 2)) / 2 := by
        rw [← Finset.sum_div, Finset.sum_add_distrib]
    _ = ((𝔼 x : G, (g x) ^ 2) + (𝔼 x : G, (f x) ^ 2)) / 2 := by
        rw [sum_norm_fourierCoeff_sq g, sum_norm_fourierCoeff_sq f]
    _ ≤ (s + s) / 2 := by linarith
    _ = s := by ring

lemma abs_expect_indSet_mul_bohrSet_iterConv_sub_le
    [Nonempty G] (X : Finset G) (Γ Λ : Finset (AddChar G ℂ)) {ρ_W δ ε : ℝ}
    (hδ : 0 ≤ δ) (hδ_le : δ ≤ ρ_W) (hε : 0 ≤ ε)
    (h_reg : ((bohrSet Γ ρ_W).card : ℝ) ≤ (1 + ε / 4) * ((bohrSet Γ (ρ_W - δ)).card : ℝ))
    (hΛ : ∀ ψ ∈ largeSpectrum X (1 / 2),
      ∃ ψ₁ ∈ Finset.addSpan Λ, ∃ φ ∈ largeSpectrum (bohrSet Γ ρ_W) (1 / 2), ψ = ψ₁ + φ)
    (B₁ B₂ : Finset G) {s : ℝ} (hs₂ : (B₂.dens : ℝ) ≤ s)
    {f : G → ℝ} (hf : (𝔼 x : G, (f x) ^ 2) ≤ s) (t : ℕ) :
    |𝔼 y : G, indSet B₂ y *
      (nConv (muSet (bohrSet (Γ ∪ Λ) δ)) (iterConv (muSet X) t (nConv (muSet B₁) f)) y -
        iterConv (muSet X) t (nConv (muSet B₁) f) y)| ≤
      ((Λ.card : ℝ) * δ + ε + 2 / (2 : ℝ) ^ t) * s := by
  let V := bohrSet (Γ ∪ Λ) δ
  let F := nConv (muSet B₁) f
  let F_t := iterConv (muSet X) t F
  let D_mid : G → ℝ := nConv (muSet V) F_t - F_t
  let g₂ : G → ℝ := fun y ↦ indSet B₂ (-y)
  have hg₂_sq : (𝔼 y : G, (g₂ y) ^ 2) ≤ s := by
    have h_neg := expect_neg_univ (fun y : G ↦ (indSet B₂ y) ^ 2)
    have h_sq : ∀ y : G, (indSet B₂ y) ^ 2 = indSet B₂ y := by
      intro y
      unfold indSet
      split_ifs <;> ring
    have h_dens : (𝔼 y : G, indSet B₂ y) = (B₂.dens : ℝ) := by
      rw [coe_dens_eq]
      simp [indSet, Fintype.expect_eq_sum_div_card]
    dsimp [g₂]
    rw [h_neg]
    simp_rw [h_sq]
    linarith
  have h_eq_nConv : (𝔼 y : G, indSet B₂ y * D_mid y) = nConv g₂ D_mid 0 := by
    rw [← expect_neg_univ (fun y : G ↦ indSet B₂ y * D_mid y)]
    dsimp [g₂, nConv]
    refine Finset.expect_congr rfl fun y _ ↦ ?_
    rw [zero_sub]
  change |𝔼 y : G, indSet B₂ y * D_mid y| ≤ _
  rw [h_eq_nConv]
  have h_inv := sum_fourierCoeff_mul_apply (nConv g₂ D_mid) 0
  have h_norm :
      |nConv g₂ D_mid 0| =
        ‖∑ ψ : AddChar G ℂ, fourierCoeff (nConv g₂ D_mid) ψ * ψ 0‖ := by
    rw [h_inv, Complex.norm_real, Real.norm_eq_abs]
  rw [h_norm]
  let E₀ : ℝ := (Λ.card : ℝ) * δ + ε + 2 / (2 : ℝ) ^ t
  have hE₀_nonneg : 0 ≤ E₀ := by
    dsimp [E₀]
    positivity
  have h_term : ∀ ψ : AddChar G ℂ,
      ‖fourierCoeff (nConv g₂ D_mid) ψ * ψ 0‖ ≤ E₀ * ‖fourierCoeff (nConv g₂ f) ψ‖ := by
    intro ψ
    have h_fc :
        fourierCoeff (nConv g₂ D_mid) ψ =
          (fourierCoeff (muSet V) ψ - 1) * (fourierCoeff (muSet X) ψ) ^ t *
            fourierCoeff (muSet B₁) ψ * fourierCoeff (nConv g₂ f) ψ := by
      dsimp [D_mid, F_t, F]
      rw [fourierCoeff_nConv, fourierCoeff_sub, fourierCoeff_nConv, fourierCoeff_iterConv,
        fourierCoeff_nConv, fourierCoeff_nConv]
      ring
    rw [h_fc, norm_mul, norm_mul, norm_mul, norm_mul, ψ.norm_apply, mul_one, norm_pow, norm_sub_rev]
    have h_mult := norm_pow_mul_one_sub_fourierCoeff_bohrSet_rel_le X Γ Λ hδ hδ_le hε h_reg hΛ t ψ
    have h_B₁ := norm_fourierCoeff_muSet_le_one B₁ ψ
    have h_rearrange :
        ‖1 - fourierCoeff (muSet V) ψ‖ * ‖fourierCoeff (muSet X) ψ‖ ^ t *
            ‖fourierCoeff (muSet B₁) ψ‖ * ‖fourierCoeff (nConv g₂ f) ψ‖ =
          ((‖fourierCoeff (muSet X) ψ‖ ^ t * ‖1 - fourierCoeff (muSet V) ψ‖) *
            ‖fourierCoeff (muSet B₁) ψ‖) * ‖fourierCoeff (nConv g₂ f) ψ‖ := by ring
    rw [h_rearrange]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    calc
      (‖fourierCoeff (muSet X) ψ‖ ^ t * ‖1 - fourierCoeff (muSet V) ψ‖) *
          ‖fourierCoeff (muSet B₁) ψ‖
        ≤ E₀ * 1 := mul_le_mul h_mult h_B₁ (norm_nonneg _) hE₀_nonneg
      _ = E₀ := mul_one E₀
  calc
    ‖∑ ψ : AddChar G ℂ, fourierCoeff (nConv g₂ D_mid) ψ * ψ 0‖
      ≤ ∑ ψ : AddChar G ℂ, ‖fourierCoeff (nConv g₂ D_mid) ψ * ψ 0‖ := norm_sum_le _ _
    _ ≤ ∑ ψ : AddChar G ℂ, E₀ * ‖fourierCoeff (nConv g₂ f) ψ‖ :=
        Finset.sum_le_sum fun ψ _ ↦ h_term ψ
    _ = E₀ * ∑ ψ : AddChar G ℂ, ‖fourierCoeff (nConv g₂ f) ψ‖ := by rw [← Finset.mul_sum]
    _ ≤ E₀ * s :=
        mul_le_mul_of_nonneg_left
          (sum_norm_fourierCoeff_nConv_le_of_expect_sq_le hg₂_sq hf) hE₀_nonneg

/-- **Scale-Free `muSet B₁` / `indSet B₂` Local Bogolyubov Theorem:**
By bounding `‖fourierCoeff (muSet B₁) ψ‖ ≤ 1` in `L^∞` and applying Cauchy-Schwarz + Parseval to
`indSet B₂ (-·)` and `f` (both of which have `L^2` norm squared at most `s`), `B₁.dens` disappears
from BOTH the LHS (where `muSet B₁` is a probability measure) and the RHS! -/
theorem inner_product_indSet_muSet_local_bogolyubov_rel
    {X : Finset G} (hX : X.Nonempty) (Γ Λ : Finset (AddChar G ℂ)) {ρ_W δ ε : ℝ}
    (hδ : 0 ≤ δ) (hδ_le : δ ≤ ρ_W) (hε : 0 ≤ ε)
    (h_reg : ((bohrSet Γ ρ_W).card : ℝ) ≤ (1 + ε / 4) * ((bohrSet Γ (ρ_W - δ)).card : ℝ))
    (hΛ : ∀ ψ ∈ largeSpectrum X (1 / 2),
      ∃ ψ₁ ∈ Finset.addSpan Λ, ∃ φ ∈ largeSpectrum (bohrSet Γ ρ_W) (1 / 2), ψ = ψ₁ + φ)
    (B₁ B₂ : Finset G)
    {s : ℝ} (hs_pos : 0 < s) (hs₂ : (B₂.dens : ℝ) ≤ s)
    {f : G → ℝ} (hf : (𝔼 x : G, (f x) ^ 2) ≤ s)
    {m : ℕ} (hm : 0 < m) (t : ℕ) {B_err : ℝ}
    (hF : ∀ z ∈ X, (𝔼 y : G, (nConv (muSet B₁) f (y - z) -
      nConv (muSet B₁) f y) ^ (2 * m)) ≤ s * B_err) :
    ((1 / s) *
      (𝔼 y : G, indSet B₂ y *
        (nConv (muSet (bohrSet (Γ ∪ Λ) δ)) (nConv (muSet B₁) f) y -
          nConv (muSet B₁) f y))) ^ (2 * m) ≤
      (4 : ℝ) ^ (2 * m) * (2 * (t : ℝ) ^ (2 * m) * B_err) +
        (2 : ℝ) ^ (2 * m) * ((Λ.card : ℝ) * δ + ε + 2 / (2 : ℝ) ^ t) ^ (2 * m) := by
  have : Nonempty G := ⟨hX.choose⟩
  let V := bohrSet (Γ ∪ Λ) δ
  let F := nConv (muSet B₁) f
  let F_t := iterConv (muSet X) t F
  let E₀ : ℝ := (Λ.card : ℝ) * δ + ε + 2 / (2 : ℝ) ^ t
  let D_tail : G → ℝ := fun y ↦ nConv (muSet V) (F - F_t) y + (F_t y - F y)
  let D_mid : G → ℝ := fun y ↦ nConv (muSet V) F_t y - F_t y
  have hB_err_nonneg : 0 ≤ B_err := by
    rcases hX with ⟨z₀, hz₀⟩
    have h_nonneg : 0 ≤ 𝔼 y : G, (nConv (muSet B₁) f (y - z₀) - nConv (muSet B₁) f y) ^ (2 * m) :=
      Finset.expect_nonneg fun y _ ↦ Even.pow_nonneg (even_two_mul m) _
    have h_le := h_nonneg.trans (hF z₀ hz₀)
    exact nonneg_of_mul_nonneg_right h_le hs_pos
  have h_decomp :
      (1 / s) * (𝔼 y : G, indSet B₂ y * (nConv (muSet V) F y - F y)) =
        (1 / s) * (𝔼 y : G, indSet B₂ y * D_tail y) +
          (1 / s) * (𝔼 y : G, indSet B₂ y * D_mid y) := by
    rw [← mul_add, ← Finset.expect_add_distrib]
    congr 1
    refine Finset.expect_congr rfl fun y _ ↦ ?_
    have h_sub : nConv (muSet V) F y - nConv (muSet V) F_t y = nConv (muSet V) (F - F_t) y :=
      (nConv_sub (muSet V) F F_t y).symm
    dsimp [D_tail, D_mid]
    rw [← h_sub]
    ring
  have h_iter := expect_iterConv_muSet_sub_pow_two_mul_le hX F hm t hF
  have h_contr :
      (𝔼 y : G, (nConv (muSet V) (F - F_t) y) ^ (2 * m)) ≤
        (t : ℝ) ^ (2 * m) * (s * B_err) := by
    have h_sym : ∀ y : G, (F y - F_t y) ^ (2 * m) = (F_t y - F y) ^ (2 * m) := by
      intro y
      have : F y - F_t y = -(F_t y - F y) := by ring
      rw [this, Even.neg_pow (even_two_mul m)]
    calc
      (𝔼 y : G, (nConv (muSet V) (F - F_t) y) ^ (2 * m))
        ≤ 𝔼 y : G, ((F - F_t) y) ^ (2 * m) :=
          expect_nConv_muSet_pow_two_mul_le V (F - F_t) m
      _ = 𝔼 y : G, (F_t y - F y) ^ (2 * m) :=
          Finset.expect_congr rfl fun y _ ↦ h_sym y
      _ ≤ (t : ℝ) ^ (2 * m) * (s * B_err) := h_iter
  have h_D_tail_exp :
      (𝔼 y : G, (D_tail y) ^ (2 * m)) ≤
        (2 : ℝ) ^ (2 * m) * (2 * (t : ℝ) ^ (2 * m) * (s * B_err)) := by
    calc
      (𝔼 y : G, (D_tail y) ^ (2 * m))
        ≤ 𝔼 y : G, (2 : ℝ) ^ (2 * m) *
            ((nConv (muSet V) (F - F_t) y) ^ (2 * m) + (F_t y - F y) ^ (2 * m)) :=
          Finset.expect_le_expect fun y _ ↦
            add_pow_two_mul_le (nConv (muSet V) (F - F_t) y) (F_t y - F y) m
      _ = (2 : ℝ) ^ (2 * m) *
            ((𝔼 y : G, (nConv (muSet V) (F - F_t) y) ^ (2 * m)) +
              (𝔼 y : G, (F_t y - F y) ^ (2 * m))) := by
          rw [← Finset.mul_expect, Finset.expect_add_distrib]
      _ ≤ (2 : ℝ) ^ (2 * m) *
            ((t : ℝ) ^ (2 * m) * (s * B_err) + (t : ℝ) ^ (2 * m) * (s * B_err)) := by
          gcongr
      _ = (2 : ℝ) ^ (2 * m) * (2 * (t : ℝ) ^ (2 * m) * (s * B_err)) := by ring
  have h_tail_pow :
      ((1 / s) * (𝔼 y : G, indSet B₂ y * D_tail y)) ^ (2 * m) ≤
        (2 : ℝ) ^ (2 * m) * (2 * (t : ℝ) ^ (2 * m) * B_err) := by
    have h_ind := expect_indSet_mul_pow_two_mul_le B₂ D_tail hm
    rw [ ← coe_dens_eq] at h_ind
    have h_B₂_nonneg : 0 ≤ (B₂.dens : ℝ) := by positivity
    have h_r_le : ((B₂.dens : ℝ) / s) ^ (2 * m - 1) ≤ 1 :=
      pow_le_one₀ (div_nonneg h_B₂_nonneg hs_pos.le) ((div_le_one hs_pos).mpr hs₂)
    rw [mul_pow]
    calc
      (1 / s) ^ (2 * m) * (𝔼 y : G, indSet B₂ y * D_tail y) ^ (2 * m)
        ≤ (1 / s) ^ (2 * m) *
            ((B₂.dens : ℝ) ^ (2 * m - 1) *
              ((2 : ℝ) ^ (2 * m) * (2 * (t : ℝ) ^ (2 * m) * (s * B_err)))) := by
          gcongr
          exact h_ind.trans (mul_le_mul_of_nonneg_left h_D_tail_exp (by positivity))
      _ = ((B₂.dens : ℝ) / s) ^ (2 * m - 1) *
            ((2 : ℝ) ^ (2 * m) * (2 * (t : ℝ) ^ (2 * m) * B_err)) := by
          have h_pow_s : s ^ (2 * m) = s ^ (2 * m - 1) * s := by
            rw [← pow_succ, Nat.sub_add_cancel (by omega)]
          rw [one_div_pow, div_pow, h_pow_s]
          field_simp [hs_pos.ne']
      _ ≤ 1 * ((2 : ℝ) ^ (2 * m) * (2 * (t : ℝ) ^ (2 * m) * B_err)) :=
          mul_le_mul_of_nonneg_right h_r_le (by positivity)
      _ = (2 : ℝ) ^ (2 * m) * (2 * (t : ℝ) ^ (2 * m) * B_err) := one_mul _
  have h_mid_abs : |(1 / s) * (𝔼 y : G, indSet B₂ y * D_mid y)| ≤ E₀ := by
    rw [abs_mul, abs_of_pos (one_div_pos.mpr hs_pos)]
    have h_mid := abs_expect_indSet_mul_bohrSet_iterConv_sub_le
      X Γ Λ hδ hδ_le hε h_reg hΛ B₁ B₂ hs₂ hf t
    calc
      (1 / s) * |𝔼 y : G, indSet B₂ y * D_mid y|
        ≤ (1 / s) * (E₀ * s) := mul_le_mul_of_nonneg_left h_mid (by positivity)
      _ = E₀ := by field_simp [hs_pos.ne']
  have h_mid_pow : ((1 / s) * (𝔼 y : G, indSet B₂ y * D_mid y)) ^ (2 * m) ≤ E₀ ^ (2 * m) := by
    have h_eq : ((1 / s) * (𝔼 y : G, indSet B₂ y * D_mid y)) ^ (2 * m) =
        |(1 / s) * (𝔼 y : G, indSet B₂ y * D_mid y)| ^ (2 * m) := by
      rw [pow_mul, pow_mul, ← sq_abs]
    rw [h_eq]
    exact pow_le_pow_left₀ (abs_nonneg _) h_mid_abs (2 * m)
  rw [h_decomp]
  calc
    ((1 / s) * (𝔼 y : G, indSet B₂ y * D_tail y) +
        (1 / s) * (𝔼 y : G, indSet B₂ y * D_mid y)) ^ (2 * m)
      ≤ (2 : ℝ) ^ (2 * m) *
          (((1 / s) * (𝔼 y : G, indSet B₂ y * D_tail y)) ^ (2 * m) +
            ((1 / s) * (𝔼 y : G, indSet B₂ y * D_mid y)) ^ (2 * m)) :=
        add_pow_two_mul_le _ _ m
    _ ≤ (2 : ℝ) ^ (2 * m) *
          ((2 : ℝ) ^ (2 * m) * (2 * (t : ℝ) ^ (2 * m) * B_err) + E₀ ^ (2 * m)) := by
        gcongr
    _ = (4 : ℝ) ^ (2 * m) * (2 * (t : ℝ) ^ (2 * m) * B_err) +
          (2 : ℝ) ^ (2 * m) * E₀ ^ (2 * m) := by
        have h4 : (2 : ℝ) ^ (2 * m) * (2 : ℝ) ^ (2 * m) = (4 : ℝ) ^ (2 * m) := by
          rw [← mul_pow]
          norm_num
        rw [mul_add, ← mul_assoc ((2 : ℝ) ^ (2 * m)), h4]

/-- **Two-Scale Unnormalized Indicator Local Bogolyubov Theorem:**
For ANY two scales `s₁ > 0` (with `B₁.dens ≤ s₁`) and `s > 0` (with `B₂.dens ≤ s` and `𝔼 f^2 ≤ s`),
normalizing `indSet B₁` by `s₁` and `indSet B₂` by `s` gives the exact same bound independent of `s₁` and `s`! -/
theorem inner_product_indSet_two_scale_local_bogolyubov_rel
    {X : Finset G} (hX : X.Nonempty) (Γ Λ : Finset (AddChar G ℂ)) {ρ_W δ ε : ℝ}
    (hδ : 0 ≤ δ) (hδ_le : δ ≤ ρ_W) (hε : 0 ≤ ε)
    (h_reg : ((bohrSet Γ ρ_W).card : ℝ) ≤ (1 + ε / 4) * ((bohrSet Γ (ρ_W - δ)).card : ℝ))
    (hΛ : ∀ ψ ∈ largeSpectrum X (1 / 2),
      ∃ ψ₁ ∈ Finset.addSpan Λ, ∃ φ ∈ largeSpectrum (bohrSet Γ ρ_W) (1 / 2), ψ = ψ₁ + φ)
    (B₁ B₂ : Finset G)
    {s₁ s : ℝ} (hs₁_pos : 0 < s₁) (hs_pos : 0 < s)
    (hs₁ : (B₁.dens : ℝ) ≤ s₁) (hs₂ : (B₂.dens : ℝ) ≤ s)
    {f : G → ℝ} (hf : (𝔼 x : G, (f x) ^ 2) ≤ s)
    {m : ℕ} (hm : 0 < m) (t : ℕ) {B_err : ℝ}
    (hF : ∀ z ∈ X, (𝔼 y : G, (nConv (muSet B₁) f (y - z) -
      nConv (muSet B₁) f y) ^ (2 * m)) ≤ s * B_err) :
    ((1 / (s₁ * s)) *
      (𝔼 y : G, indSet B₂ y *
        (nConv (muSet (bohrSet (Γ ∪ Λ) δ)) (nConv (indSet B₁) f) y -
          nConv (indSet B₁) f y))) ^ (2 * m) ≤
      (4 : ℝ) ^ (2 * m) * (2 * (t : ℝ) ^ (2 * m) * B_err) +
        (2 : ℝ) ^ (2 * m) * ((Λ.card : ℝ) * δ + ε + 2 / (2 : ℝ) ^ t) ^ (2 * m) := by
  let V := bohrSet (Γ ∪ Λ) δ
  have h_eq :
      (1 / (s₁ * s)) *
        (𝔼 y : G, indSet B₂ y *
          (nConv (muSet V) (nConv (indSet B₁) f) y - nConv (indSet B₁) f y)) =
        ((B₁.dens : ℝ) / s₁) *
          ((1 / s) *
            (𝔼 y : G, indSet B₂ y *
              (nConv (muSet V) (nConv (muSet B₁) f) y - nConv (muSet B₁) f y))) := by
    have h_inner : ∀ y : G,
        indSet B₂ y * (nConv (muSet V) (nConv (indSet B₁) f) y - nConv (indSet B₁) f y) =
          (B₁.dens : ℝ) *
            (indSet B₂ y * (nConv (muSet V) (nConv (muSet B₁) f) y - nConv (muSet B₁) f y)) := by
      intro y
      have h1 : nConv (indSet B₁) f = fun x ↦ (B₁.dens : ℝ) * nConv (muSet B₁) f x := by
        ext x
        exact nConv_indSet_eq_dens_mul_nConv_muSet B₁ f x
      rw [h1, nConv_const_mul_right]
      ring
    simp_rw [h_inner, ← Finset.mul_expect]
    ring
  rw [h_eq, mul_pow]
  have hB₁_nonneg : 0 ≤ (B₁.dens : ℝ) := by positivity
  have h_r1_le : ((B₁.dens : ℝ) / s₁) ^ (2 * m) ≤ 1 :=
    pow_le_one₀ (div_nonneg hB₁_nonneg hs₁_pos.le) ((div_le_one hs₁_pos).mpr hs₁)
  have h_bog := inner_product_indSet_muSet_local_bogolyubov_rel
    hX Γ Λ hδ hδ_le hε h_reg hΛ B₁ B₂ hs_pos hs₂ hf hm t hF
  calc
    ((B₁.dens : ℝ) / s₁) ^ (2 * m) *
        ((1 / s) *
          (𝔼 y : G, indSet B₂ y *
            (nConv (muSet V) (nConv (muSet B₁) f) y - nConv (muSet B₁) f y))) ^ (2 * m)
      ≤ 1 * ((4 : ℝ) ^ (2 * m) * (2 * (t : ℝ) ^ (2 * m) * B_err) +
          (2 : ℝ) ^ (2 * m) * ((Λ.card : ℝ) * δ + ε + 2 / (2 : ℝ) ^ t) ^ (2 * m)) :=
        mul_le_mul h_r1_le h_bog (Even.pow_nonneg (even_two_mul m) _) zero_le_one
    _ = (4 : ℝ) ^ (2 * m) * (2 * (t : ℝ) ^ (2 * m) * B_err) +
          (2 : ℝ) ^ (2 * m) * ((Λ.card : ℝ) * δ + ε + 2 / (2 : ℝ) ^ t) ^ (2 * m) := one_mul _

/-- **2-Set Step-Elimination Convolution Identity (`lambdaAP_three_siftedAPFunc_eq`):**
When `A 0 ⊆ bohrSet Γ (ρ₁ / 2)` and `A 1 ⊆ bohrSet Γ (ρ₁ / 2)`, every pair `(x, x + d) ∈ A 0 × A 1`
automatically has `d = (x + d) - x ∈ bohrSet Γ ρ₁`. Thus the step restriction `d ∈ bohrSet Γ ρ₁`
in `lambdaAP 3 (bohrSet Γ ρ₁) (siftedAPFunc 2 A h)` drops out identically, reducing the 3-AP
functional to an ordinary 2-fold convolution `nConv (indSet (A 0)) h (2 • x₁)`! -/
theorem lambdaAP_three_siftedAPFunc_eq
    (Γ : Finset (AddChar G ℂ)) {ρ₁ : ℝ} (hρ₁ : 0 ≤ ρ₁)
    (A : ℕ → Finset G) (hA0 : A 0 ⊆ bohrSet Γ (ρ₁ / 2)) (hA1 : A 1 ⊆ bohrSet Γ (ρ₁ / 2))
    (h : G → ℝ) :
    lambdaAP 3 (bohrSet Γ ρ₁) (siftedAPFunc 2 A h) =
      ((Fintype.card G : ℝ) / ((bohrSet Γ ρ₁).card : ℝ)) *
        𝔼 x₁ : G, indSet (A 1) x₁ * nConv (indSet (A 0)) h ((2 : ℕ) • x₁) := by
  let V₁ := bohrSet Γ ρ₁
  have hV₁ : V₁.Nonempty := bohrSet_nonempty Γ hρ₁
  have : Nonempty G := ⟨hV₁.choose⟩
  have hV₁_pos : (0 : ℝ) < (V₁.card : ℝ) := by exact_mod_cast hV₁.card_pos
  have hG_pos : (0 : ℝ) < (Fintype.card G : ℝ) := by positivity
  have h_prod : ∀ x d : G,
      (∏ r ∈ Finset.range 3, siftedAPFunc 2 A h r (x + r • d)) =
        indSet (A 0) x * indSet (A 1) (x + d) * h (x + (2 : ℕ) • d) := by
    intro x d
    rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_one]
    simp [siftedAPFunc]
  have h_sum_eq : ∀ x : G,
      (∑ d ∈ V₁, indSet (A 0) x * indSet (A 1) (x + d) * h (x + (2 : ℕ) • d)) =
        ∑ d : G, indSet (A 0) x * indSet (A 1) (x + d) * h (x + (2 : ℕ) • d) := by
    intro x
    refine Finset.sum_subset (Finset.subset_univ V₁) fun d _ hd_notMem ↦ ?_
    by_cases hx0 : x ∈ A 0
    · by_cases hx1 : x + d ∈ A 1
      · exfalso
        have h_sub := sub_mem_bohrSet (hA1 hx1) (hA0 hx0)
        have h_d : (x + d) - x = d := by abel
        have h_rad : ρ₁ / 2 + ρ₁ / 2 = ρ₁ := by ring
        rw [h_d, h_rad] at h_sub
        exact hd_notMem h_sub
      · simp [indSet, if_neg hx1]
    · simp [indSet, if_neg hx0]
  have h_expect_V₁ : ∀ x : G,
      (𝔼 d ∈ V₁, ∏ r ∈ Finset.range 3, siftedAPFunc 2 A h r (x + r • d)) =
        ((Fintype.card G : ℝ) / (V₁.card : ℝ)) *
          𝔼 d : G, (indSet (A 0) x * indSet (A 1) (x + d) * h (x + (2 : ℕ) • d)) := by
    intro x
    simp_rw [h_prod x, Finset.expect_eq_sum_div_card, h_sum_eq x, Fintype.card]
    field_simp [hV₁_pos.ne', hG_pos.ne']
  have h_shift : ∀ x : G,
      (𝔼 d : G, (indSet (A 0) x * indSet (A 1) (x + d) * h (x + (2 : ℕ) • d))) =
        𝔼 x₁ : G, (indSet (A 0) x * indSet (A 1) x₁ * h ((2 : ℕ) • x₁ - x)) := by
    intro x
    rw [← expect_add_left
      (fun d : G ↦ indSet (A 0) x * indSet (A 1) (x + d) * h (x + (2 : ℕ) • d)) (-x)]
    refine Finset.expect_congr rfl fun x₁ _ ↦ ?_
    have h1 : x + (-x + x₁) = x₁ := by abel
    have h2 : x + (2 : ℕ) • (-x + x₁) = (2 : ℕ) • x₁ - x := by
      rw [two_nsmul, two_nsmul]
      abel
    rw [h1, h2]
  unfold lambdaAP
  change (𝔼 x : G, 𝔼 d ∈ V₁, ∏ r ∈ Finset.range 3, siftedAPFunc 2 A h r (x + r • d)) = _
  simp_rw [h_expect_V₁, h_shift]
  rw [← Finset.mul_expect]
  congr 1
  rw [Finset.expect_comm]
  refine Finset.expect_congr rfl fun x₁ _ ↦ ?_
  dsimp [nConv]
  rw [Finset.mul_expect]
  refine Finset.expect_congr rfl fun x _ ↦ ?_
  ring

/-- When `x ↦ 2 • x` is injective on `G`, `lambdaAP_three_siftedAPFunc_eq` rewrites directly as an
inner product `<indSet ((A 1).image (2 • ·)), nConv (indSet (A 0)) h>`. -/
theorem lambdaAP_three_siftedAPFunc_eq_expect_nConv
    (Γ : Finset (AddChar G ℂ)) {ρ₁ : ℝ} (hρ₁ : 0 ≤ ρ₁)
    (h_inj : Function.Injective (fun x : G ↦ (2 : ℕ) • x))
    (A : ℕ → Finset G) (hA0 : A 0 ⊆ bohrSet Γ (ρ₁ / 2)) (hA1 : A 1 ⊆ bohrSet Γ (ρ₁ / 2))
    (h : G → ℝ) :
    lambdaAP 3 (bohrSet Γ ρ₁) (siftedAPFunc 2 A h) =
      ((Fintype.card G : ℝ) / ((bohrSet Γ ρ₁).card : ℝ)) *
        𝔼 y : G, indSet ((A 1).image (fun x : G ↦ (2 : ℕ) • x)) y *
          nConv (indSet (A 0)) h y := by
  rw [lambdaAP_three_siftedAPFunc_eq Γ hρ₁ A hA0 hA1 h]
  congr 1
  let e : G ≃ G := Equiv.ofBijective (fun x : G ↦ (2 : ℕ) • x)
    (Finite.injective_iff_bijective.mp h_inj)
  refine Fintype.expect_equiv e
    (fun x₁ : G ↦ indSet (A 1) x₁ * nConv (indSet (A 0)) h ((2 : ℕ) • x₁))
    (fun y : G ↦ indSet ((A 1).image (fun x : G ↦ (2 : ℕ) • x)) y * nConv (indSet (A 0)) h y)
    fun x₁ ↦ ?_
  have h_iff : (∃ x ∈ A 1, (2 : ℕ) • x = (2 : ℕ) • x₁) ↔ x₁ ∈ A 1 := by
    constructor
    · rintro ⟨x, hx, h_eq⟩
      rwa [← h_inj h_eq]
    · intro hx₁
      exact ⟨x₁, hx₁, rfl⟩
  have h_ind : indSet ((A 1).image (fun x : G ↦ (2 : ℕ) • x)) ((2 : ℕ) • x₁) = indSet (A 1) x₁ := by
    simp only [indSet, Finset.mem_image, h_iff]
  dsimp [e]
  rw [h_ind]

/-- **3-AP Smoothing Difference Identity (`lambdaAP_three_siftedAPFunc_sub_eq`):**
Under the hypotheses of `lambdaAP_three_siftedAPFunc_eq_expect_nConv`, the difference between
`lambdaAP 3` evaluated at `nConv (muSet V) f` and at `f` equals the exact inner product bounded
by `inner_product_indSet_local_bogolyubov_rel` and `abs_inner_product_indSet_le_of_dens_le`. -/
theorem lambdaAP_three_siftedAPFunc_sub_eq
    (Γ : Finset (AddChar G ℂ)) {ρ₁ : ℝ} (hρ₁ : 0 ≤ ρ₁)
    (h_inj : Function.Injective (fun x : G ↦ (2 : ℕ) • x))
    (A : ℕ → Finset G) (hA0 : A 0 ⊆ bohrSet Γ (ρ₁ / 2)) (hA1 : A 1 ⊆ bohrSet Γ (ρ₁ / 2))
    (V : Finset G) (f : G → ℝ) :
    lambdaAP 3 (bohrSet Γ ρ₁) (siftedAPFunc 2 A (nConv (muSet V) f)) -
        lambdaAP 3 (bohrSet Γ ρ₁) (siftedAPFunc 2 A f) =
      ((Fintype.card G : ℝ) / ((bohrSet Γ ρ₁).card : ℝ)) *
        𝔼 y : G, indSet ((A 1).image (fun x : G ↦ (2 : ℕ) • x)) y *
          (nConv (muSet V) (nConv (indSet (A 0)) f) y - nConv (indSet (A 0)) f y) := by
  rw [lambdaAP_three_siftedAPFunc_eq_expect_nConv Γ hρ₁ h_inj A hA0 hA1 (nConv (muSet V) f),
    lambdaAP_three_siftedAPFunc_eq_expect_nConv Γ hρ₁ h_inj A hA0 hA1 f,
    ← mul_sub, ← Finset.expect_sub_distrib]
  congr 1
  refine Finset.expect_congr rfl fun y _ ↦ ?_
  rw [← mul_sub, nConv_left_comm (indSet (A 0)) (muSet V) f y]

/- ### 8. Local Smoothed Positivity on Bohr Sets -/

/-- For any `S_deep ⊆ S` with `S_deep ⊆ bohrSet Γ ρ_deep` and any shift `w ∈ bohrSet Γ ρ_w`
with `ρ_deep + ρ_w ≤ ρ_int`, the translate `S_deep.image (· + w)` is contained in `bohrSet Γ ρ_int`,
and consequently `(S_deep.card : ℝ) ≤ ∑ x ∈ bohrSet Γ ρ_int, indSet S (x - w)`. -/
lemma card_le_sum_bohrSet_indSet_sub (Γ : Finset (AddChar G ℂ)) {ρ_deep ρ_w ρ_int : ℝ}
    (h_rad : ρ_deep + ρ_w ≤ ρ_int) {S_deep S : Finset G}
    (hS_sub : S_deep ⊆ S) (hS_bohr : S_deep ⊆ bohrSet Γ ρ_deep)
    {w : G} (hw : w ∈ bohrSet Γ ρ_w) :
    (S_deep.card : ℝ) ≤ ∑ x ∈ bohrSet Γ ρ_int, indSet S (x - w) := by
  let T := S_deep.image (· + w)
  have h_inj : Set.InjOn (· + w) S_deep := fun a _ b _ hab ↦ add_right_cancel hab
  have hT_card : T.card = S_deep.card := Finset.card_image_of_injOn h_inj
  have hT_sub : T ⊆ bohrSet Γ ρ_int := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
    exact bohrSet_mono Γ h_rad (add_mem_bohrSet (hS_bohr hy) hw)
  have hT_one : ∀ x ∈ T, (1 : ℝ) ≤ indSet S (x - w) := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
    simp [indSet, hS_sub hy]
  calc
    (S_deep.card : ℝ) = (T.card : ℝ) := by rw [hT_card]
    _ = ∑ _x ∈ T, (1 : ℝ) := by simp
    _ ≤ ∑ x ∈ T, indSet S (x - w) := Finset.sum_le_sum hT_one
    _ ≤ ∑ x ∈ bohrSet Γ ρ_int, indSet S (x - w) :=
        Finset.sum_le_sum_of_subset_of_nonneg hT_sub fun x _ _ ↦ indSet_nonneg S (x - w)

/-- Averaging `card_le_sum_bohrSet_indSet_sub` over `v ∈ V` shows that for any `V ⊆ bohrSet Γ ρ_V`
and `u ∈ bohrSet Γ ρ_u` with `ρ_deep + (ρ_V + ρ_u) ≤ ρ_int`,
`(S_deep.card : ℝ) ≤ ∑ x ∈ bohrSet Γ ρ_int, nConv (muSet V) (indSet S) (x + u)`. -/
theorem card_le_sum_bohrSet_nConv_muSet_indSet (Γ : Finset (AddChar G ℂ))
    {ρ_deep ρ_V ρ_u ρ_int : ℝ} (h_rad : ρ_deep + (ρ_V + ρ_u) ≤ ρ_int)
    {S_deep S V : Finset G} (hV : V.Nonempty)
    (hS_sub : S_deep ⊆ S) (hS_bohr : S_deep ⊆ bohrSet Γ ρ_deep)
    (hV_bohr : V ⊆ bohrSet Γ ρ_V) {u : G} (hu : u ∈ bohrSet Γ ρ_u) :
    (S_deep.card : ℝ) ≤ ∑ x ∈ bohrSet Γ ρ_int, nConv (muSet V) (indSet S) (x + u) := by
  have h_pt : ∀ x : G,
      nConv (muSet V) (indSet S) (x + u) = 𝔼 v ∈ V, indSet S (x - (v - u)) := by
    intro x
    rw [← expect_mem_sub_eq_nConv_muSet]
    refine Finset.expect_congr rfl fun v _ ↦ ?_
    have : x + u - v = x - (v - u) := by abel
    rw [this]
  simp_rw [h_pt]
  rw [← Finset.expect_sum_comm]
  have h_v : ∀ v ∈ V, (S_deep.card : ℝ) ≤ ∑ x ∈ bohrSet Γ ρ_int, indSet S (x - (v - u)) := by
    intro v hv
    have hvu : v - u ∈ bohrSet Γ (ρ_V + ρ_u) := sub_mem_bohrSet (hV_bohr hv) hu
    exact card_le_sum_bohrSet_indSet_sub Γ h_rad hS_sub hS_bohr hvu
  calc
    (S_deep.card : ℝ) = 𝔼 _v ∈ V, (S_deep.card : ℝ) := (Finset.expect_const hV _).symm
    _ ≤ 𝔼 v ∈ V, ∑ x ∈ bohrSet Γ ρ_int, indSet S (x - (v - u)) :=
        Finset.expect_le_expect h_v

omit [Fintype G] [DecidableEq G] in
/-- When `F r` is non-negative for all `r ∈ Finset.Ico 1 (j + 1)`, `dualAP (j + 1) V F x ≥ 0`. -/
lemma dualAP_nonneg (j : ℕ) (V : Finset G) (F : ℕ → G → ℝ)
    (hF : ∀ r ∈ Finset.Ico 1 (j + 1), ∀ z : G, 0 ≤ F r z) (x : G) :
    0 ≤ dualAP (j + 1) V F x := by
  unfold dualAP
  exact Finset.expect_nonneg fun d _ ↦
    Finset.prod_nonneg fun r hr ↦ hF r hr (x + r • d)

/-- When `1 ≤ j`, `F 1 = indSet A₁` with `A₁ ⊆ bohrSet Γ (ρ₀ - ρ₁)`, `V₁ ⊆ bohrSet Γ ρ₁`, and
`0 ≤ F r ≤ 1` for all `r ∈ Finset.Ico 1 (j + 1)`, the dual progression function
`dualAP (j + 1) V₁ F` is pointwise bounded by `indSet (bohrSet Γ ρ₀)` on all of `G` with zero
boundary error. -/
lemma dualAP_le_indSet_bohrSet {j : ℕ} (hj : 1 ≤ j) (Γ : Finset (AddChar G ℂ)) {ρ₀ ρ₁ : ℝ}
    {A₁ V₁ : Finset G} (hA₁ : A₁ ⊆ bohrSet Γ (ρ₀ - ρ₁)) (hV₁ : V₁ ⊆ bohrSet Γ ρ₁)
    (F : ℕ → G → ℝ) (hF1 : F 1 = indSet A₁)
    (hF_nonneg : ∀ r ∈ Finset.Ico 1 (j + 1), ∀ z : G, 0 ≤ F r z)
    (hF_le_one : ∀ r ∈ Finset.Ico 1 (j + 1), ∀ z : G, F r z ≤ 1) (x : G) :
    dualAP (j + 1) V₁ F x ≤ indSet (bohrSet Γ ρ₀) x := by
  by_cases hx : x ∈ bohrSet Γ ρ₀
  · simp only [indSet, if_pos hx]
    unfold dualAP
    by_cases hV₁_ne : V₁.Nonempty
    · calc
        (𝔼 d ∈ V₁, ∏ r ∈ Finset.Ico 1 (j + 1), F r (x + r • d))
          ≤ 𝔼 _d ∈ V₁, (1 : ℝ) := by
            refine Finset.expect_le_expect fun d _ ↦ ?_
            exact Finset.prod_le_one (fun r hr ↦ hF_nonneg r hr _) (fun r hr ↦ hF_le_one r hr _)
        _ = 1 := Finset.expect_const hV₁_ne 1
    · rw [Finset.not_nonempty_iff_eq_empty.mp hV₁_ne]
      simp
  · simp only [indSet, if_neg hx]
    unfold dualAP
    refine le_of_eq (Finset.expect_eq_zero fun d hd ↦ ?_)
    have h1_mem : (1 : ℕ) ∈ Finset.Ico 1 (j + 1) := by
      simp only [Finset.mem_Ico]
      omega
    refine Finset.prod_eq_zero h1_mem ?_
    rw [hF1, one_nsmul]
    have h_notMem : x + d ∉ A₁ := by
      intro hxd
      have h_mem := sub_mem_bohrSet (hA₁ hxd) (hV₁ hd)
      have h_eq1 : (x + d) - d = x := by abel
      have h_eq2 : (ρ₀ - ρ₁) + ρ₁ = ρ₀ := by ring
      rw [h_eq1, h_eq2] at h_mem
      exact hx h_mem
    simp [indSet, if_neg h_notMem]

/-- **One-Line Pointwise Local Positivity Lower Bound (`lambdaAP_succ_slot0_ge`):**
If `g : G → ℝ` satisfies `g x ≤ M` for all `x : G`, and `F : ℕ → G → ℝ` satisfies the support
hypotheses of `dualAP_le_indSet_bohrSet` with `F 0 = g`, then the pointwise inequality
`(M - g x) * dualAP (j + 1) V₁ F x ≤ (M - g x) * indSet (bohrSet Γ ρ₀) x` integrates to
`M * lambdaAP j V₁ (fun r ↦ F (r + 1)) - (M * (bohrSet Γ ρ₀).dens - 𝔼 x : G, g x * indSet (bohrSet Γ ρ₀) x) ≤ lambdaAP (j + 1) V₁ F`. -/
theorem lambdaAP_succ_slot0_ge {j : ℕ} (hj : 1 ≤ j) (Γ : Finset (AddChar G ℂ)) {ρ₀ ρ₁ M : ℝ}
    {A₁ V₁ : Finset G} (hA₁ : A₁ ⊆ bohrSet Γ (ρ₀ - ρ₁)) (hV₁ : V₁ ⊆ bohrSet Γ ρ₁)
    (F : ℕ → G → ℝ) (hF1 : F 1 = indSet A₁)
    (hF_nonneg : ∀ r ∈ Finset.Ico 1 (j + 1), ∀ z : G, 0 ≤ F r z)
    (hF_le_one : ∀ r ∈ Finset.Ico 1 (j + 1), ∀ z : G, F r z ≤ 1)
    (hF0_le : ∀ x : G, F 0 x ≤ M) :
    M * lambdaAP j V₁ (fun r ↦ F (r + 1)) -
        (M * (𝔼 x : G, indSet (bohrSet Γ ρ₀) x) - 𝔼 x : G, F 0 x * indSet (bohrSet Γ ρ₀) x) ≤
      lambdaAP (j + 1) V₁ F := by
  have h_pt : ∀ x : G,
      M * dualAP (j + 1) V₁ F x - F 0 x * dualAP (j + 1) V₁ F x ≤
        M * indSet (bohrSet Γ ρ₀) x - F 0 x * indSet (bohrSet Γ ρ₀) x := by
    intro x
    have h_sub : 0 ≤ M - F 0 x := sub_nonneg.mpr (hF0_le x)
    have h_le := dualAP_le_indSet_bohrSet hj Γ hA₁ hV₁ F hF1 hF_nonneg hF_le_one x
    have h_mul := mul_le_mul_of_nonneg_left h_le h_sub
    linarith
  have h_exp := Finset.expect_le_expect (s := Finset.univ) fun x _ ↦ h_pt x
  rw [Finset.expect_sub_distrib, Finset.expect_sub_distrib, ← Finset.mul_expect,
    ← Finset.mul_expect, expect_dualAP_eq_lambdaAP j V₁ F,
    ← lambdaAP_eq_expect_mul_dualAP (by omega)] at h_exp
  linarith

omit [Fintype G] in
/-- Pointwise product of `indSet B z` and `indSet S (z - v)` equals `indSet (B ∩ S.image (· + v)) z`. -/
lemma indSet_mul_indSet_sub_eq (B S : Finset G) (v z : G) :
    indSet B z * indSet S (z - v) = indSet (B ∩ S.image (· + v)) z := by
  have h_mem_image : z ∈ S.image (· + v) ↔ z - v ∈ S := by
    rw [Finset.mem_image]
    constructor
    · rintro ⟨y, hy, rfl⟩
      rwa [add_sub_cancel_right]
    · intro hzv
      exact ⟨z - v, hzv, sub_add_cancel z v⟩
  unfold indSet
  simp only [Finset.mem_inter, h_mem_image]
  by_cases hzB : z ∈ B <;> by_cases hzv : z - v ∈ S <;> simp [hzB, hzv]

/-- Pointwise expectation decomposition of `indSet B z * nConv (muSet V) (indSet S) z` into pure
set indicators `indSet (B ∩ S.image (· + v)) z` averaged over `v ∈ V`. -/
lemma indSet_mul_nConv_muSet_indSet_eq_expect (B S V : Finset G) (z : G) :
    indSet B z * nConv (muSet V) (indSet S) z =
      𝔼 v ∈ V, indSet (B ∩ S.image (· + v)) z := by
  rw [← expect_mem_sub_eq_nConv_muSet, Finset.mul_expect]
  refine Finset.expect_congr rfl fun v _ ↦ ?_
  exact indSet_mul_indSet_sub_eq B S v z

omit [Fintype G] in
/-- The cardinality of `B ∩ S.image (· + v)` is at most `S.card`. -/
lemma card_inter_image_add_le (B S : Finset G) (v : G) :
    (B ∩ S.image (· + v)).card ≤ S.card := by
  calc
    (B ∩ S.image (· + v)).card
      ≤ (S.image (· + v)).card := Finset.card_le_card Finset.inter_subset_right
    _ = S.card := Finset.card_image_of_injective S (add_left_injective v)

/-- **Asymmetric Two-Scale Relative Croot-Sisask Shift-Set Lemma (`croot_sisask_shift_set_bohrSet_asymm`):**
Given `Γ : Finset (AddChar G ℂ)`, `0 ≤ ρ₁`, `0 ≤ ρ₂`, and a nonempty subset `B ⊆ bohrSet Γ (ρ₂ - ρ₁)`,
for any `ψ : G → ℝ` and `m, ℓ ≥ 1`, there exists a shift set `X ⊆ bohrSet Γ (2 * ρ₁)` with `0 ∈ X`
and `(bohrSet Γ ρ₁).card * B.card ^ ℓ ≤ 2 * (bohrSet Γ ρ₂).card ^ ℓ * X.card` such that for all `z ∈ X`:
`𝔼 y : G, (nConv (muSet B) ψ (y - z) - nConv (muSet B) ψ y) ^ (2 * m) ≤
  8 * ((4 * m : ℝ) ^ 2 / ℓ) ^ m * (𝔼 x : G, (ψ x) ^ (2 * m))`.
When `ρ₂` is a regular radius at scale `ρ₁` and `B` has relative density `α` in `bohrSet Γ ρ₂`,
the ratio `(bohrSet Γ ρ₂).card / B.card ≤ 2 / α` is completely independent of the dimension `Γ.card`! -/
theorem croot_sisask_shift_set_bohrSet_asymm
    (Γ : Finset (AddChar G ℂ)) {ρ₁ ρ₂ : ℝ} (hρ₁ : 0 ≤ ρ₁) (hρ₂ : 0 ≤ ρ₂)
    {B : Finset G} (hB : B.Nonempty) (hB_sub : B ⊆ bohrSet Γ (ρ₂ - ρ₁))
    (ψ : G → ℝ) {m ℓ : ℕ} (hm : 0 < m) (hℓ : 0 < ℓ) :
    ∃ X ⊆ bohrSet Γ (2 * ρ₁), 0 ∈ X ∧
      (bohrSet Γ ρ₁).card * B.card ^ ℓ ≤ 2 * (bohrSet Γ ρ₂).card ^ ℓ * X.card ∧
      ∀ z ∈ X,
        (𝔼 y : G, (nConv (muSet B) ψ (y - z) - nConv (muSet B) ψ y) ^ (2 * m)) ≤
          8 * ((4 * m : ℝ) ^ 2 / (ℓ : ℝ)) ^ m * (𝔼 x : G, (ψ x) ^ (2 * m)) := by
  let W₁ : Finset G := bohrSet Γ ρ₁
  let W₂ : Finset G := bohrSet Γ ρ₂
  have hW₁_ne : W₁.Nonempty := bohrSet_nonempty Γ hρ₁
  have hW₂_ne : W₂.Nonempty := bohrSet_nonempty Γ hρ₂
  let PB : Finset (Fin ℓ → G) := Fintype.piFinset (fun _ : Fin ℓ ↦ B)
  have hPB_card : PB.card = B.card ^ ℓ := by simp [PB]
  have hPB_nonempty : PB.Nonempty := (Fintype.piFinset_nonempty).mpr (fun _ ↦ hB)
  let F : G → ℝ := nConv (muSet B) ψ
  let Φ : (Fin ℓ → G) → ℝ := fun b ↦
    𝔼 x : G, ((𝔼 j : Fin ℓ, ψ (x - b j)) - F x) ^ (2 * m)
  let M : ℝ := 2 * ((2 * m : ℝ) ^ 2 / (ℓ : ℝ)) ^ m * (𝔼 x : G, (ψ x) ^ (2 * m))
  have hM_nonneg : 0 ≤ M := by
    dsimp [M]
    have hψ_nonneg : 0 ≤ 𝔼 x : G, (ψ x) ^ (2 * m) :=
      Finset.expect_nonneg fun x _ ↦ Even.pow_nonneg (even_two_mul m) (ψ x)
    positivity
  have hΦ_nonneg : ∀ b : Fin ℓ → G, 0 ≤ Φ b :=
    fun b ↦ Finset.expect_nonneg fun x _ ↦ Even.pow_nonneg (even_two_mul m) _
  have h_avg : (𝔼 b ∈ PB, Φ b) ≤ M := croot_sisask_L2m_general hB ψ hm hℓ
  let S : Finset (Fin ℓ → G) := PB.filter (fun b ↦ Φ b ≤ 2 * M)
  have hS_card : B.card ^ ℓ ≤ 2 * S.card := by
    rw [← hPB_card]
    by_contra! h_lt
    have h_sdiff_card : PB.card < 2 * (PB \ S).card := by
      have h_sub : S ⊆ PB := Finset.filter_subset _ PB
      have h_add : (PB \ S).card + S.card = PB.card := Finset.card_sdiff_add_card_eq_card h_sub
      omega
    have h_sdiff_nonempty : (PB \ S).Nonempty := Finset.card_pos.mp (by omega)
    have h_gt : ∀ b ∈ PB \ S, 2 * M < Φ b := by
      intro b hb
      rw [Finset.mem_sdiff, Finset.mem_filter] at hb
      have hnot : ¬ Φ b ≤ 2 * M := fun h ↦ hb.2 ⟨hb.1, h⟩
      linarith
    have h_sum_lt : ((PB \ S).card : ℝ) * (2 * M) < ∑ b ∈ PB, Φ b := by
      calc
        ((PB \ S).card : ℝ) * (2 * M)
          = ∑ _b ∈ PB \ S, (2 * M) := by simp
        _ < ∑ b ∈ PB \ S, Φ b := Finset.sum_lt_sum_of_nonempty h_sdiff_nonempty h_gt
        _ ≤ ∑ b ∈ PB, Φ b :=
            Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun b _ _ ↦ hΦ_nonneg b)
    have h_sum_le : ∑ b ∈ PB, Φ b ≤ (PB.card : ℝ) * M := by
      have hPB_pos : (0 : ℝ) < (PB.card : ℝ) := by exact_mod_cast hPB_nonempty.card_pos
      rw [Finset.expect_eq_sum_div_card, div_le_iff₀ hPB_pos] at h_avg
      linarith
    have h_card_real : (PB.card : ℝ) ≤ 2 * ((PB \ S).card : ℝ) := by exact_mod_cast h_sdiff_card.le
    nlinarith
  let PW₂ : Finset (Fin ℓ → G) := Fintype.piFinset (fun _ : Fin ℓ ↦ W₂)
  have hPW₂_card : PW₂.card = W₂.card ^ ℓ := by simp [PW₂]
  have hPW₂_nonempty : PW₂.Nonempty := (Fintype.piFinset_nonempty).mpr (fun _ ↦ hW₂_ne)
  let Δ : G → (Fin ℓ → G) := fun x _ ↦ x
  let X' : (Fin ℓ → G) → Finset G :=
    fun a ↦ W₁.filter (fun x : G ↦ a - Δ x ∈ S)
  have h_sum_X' : (∑ a ∈ PW₂, (X' a).card) = W₁.card * S.card := by
    simp only [X', Finset.card_filter]
    rw [Finset.sum_comm]
    have h_inner : ∀ x ∈ W₁, (∑ a ∈ PW₂, if a - Δ x ∈ S then 1 else 0) = S.card := by
      intro x hx
      rw [← Finset.card_filter]
      have h_eq_img : PW₂.filter (fun a ↦ a - Δ x ∈ S) = S.image (· + Δ x) := by
        ext a
        rw [Finset.mem_filter, Finset.mem_image]
        constructor
        · rintro ⟨_, haS⟩
          exact ⟨a - Δ x, haS, sub_add_cancel a (Δ x)⟩
        · rintro ⟨b, hbS, rfl⟩
          refine ⟨?_, by simpa using hbS⟩
          rw [Fintype.mem_piFinset]
          intro j
          have hb_PB : b ∈ PB := (Finset.mem_filter.mp hbS).1
          have hbj_B : b j ∈ B := (Fintype.mem_piFinset.mp hb_PB) j
          have hbj_bohr : b j ∈ bohrSet Γ (ρ₂ - ρ₁) := hB_sub hbj_B
          have h_add := add_mem_bohrSet hbj_bohr hx
          have h_rad : (ρ₂ - ρ₁) + ρ₁ = ρ₂ := by ring
          rwa [h_rad] at h_add
      rw [h_eq_img]
      exact Finset.card_image_of_injective S (add_left_injective (Δ x))
    rw [Finset.sum_congr rfl h_inner, Finset.sum_const, smul_eq_mul]
  have h_le_sum : ∑ _a ∈ PW₂, W₁.card * S.card ≤
      ∑ a ∈ PW₂, W₂.card ^ ℓ * (X' a).card := by
    rw [Finset.sum_const, hPW₂_card, smul_eq_mul, ← Finset.mul_sum, h_sum_X']
  obtain ⟨a₀, _, ha₀⟩ := Finset.exists_le_of_sum_le hPW₂_nonempty h_le_sum
  have hX'_card : W₁.card * B.card ^ ℓ ≤ 2 * W₂.card ^ ℓ * (X' a₀).card := by
    calc
      W₁.card * B.card ^ ℓ
        ≤ W₁.card * (2 * S.card) := Nat.mul_le_mul_left _ hS_card
      _ = 2 * (W₁.card * S.card) := by ring
      _ ≤ 2 * (W₂.card ^ ℓ * (X' a₀).card) := Nat.mul_le_mul_left 2 ha₀
      _ = 2 * W₂.card ^ ℓ * (X' a₀).card := by ring
  have hX'_nonempty : (X' a₀).Nonempty := by
    rw [← Finset.card_pos]
    have hB_pos : 0 < B.card ^ ℓ := Nat.pow_pos hB.card_pos
    have h_lhs_pos : 0 < W₁.card * B.card ^ ℓ := Nat.mul_pos hW₁_ne.card_pos hB_pos
    have h_rhs_pos : 0 < 2 * W₂.card ^ ℓ * (X' a₀).card :=
      lt_of_lt_of_le h_lhs_pos hX'_card
    exact Nat.pos_of_mul_pos_left h_rhs_pos
  rcases hX'_nonempty with ⟨x₀, hx₀⟩
  have hx₀_W₁ : x₀ ∈ W₁ := (Finset.mem_filter.mp hx₀).1
  let X : Finset G := (X' a₀).image (fun x ↦ x - x₀)
  have hX_card : X.card = (X' a₀).card :=
    Finset.card_image_of_injective _ sub_left_injective
  have hX_sub : X ⊆ bohrSet Γ (2 * ρ₁) := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨x, hx, rfl⟩
    have hx_W₁ : x ∈ W₁ := (Finset.mem_filter.mp hx).1
    have h_sub := sub_mem_bohrSet hx_W₁ hx₀_W₁
    have h_rad : ρ₁ + ρ₁ = 2 * ρ₁ := by ring
    rwa [h_rad] at h_sub
  refine ⟨X, hX_sub, ?_, ?_, ?_⟩
  · rw [Finset.mem_image]
    exact ⟨x₀, hx₀, sub_self x₀⟩
  · rwa [hX_card]
  · intro z hz
    rcases Finset.mem_image.mp hz with ⟨x, hx, rfl⟩
    let b : Fin ℓ → G := a₀ - Δ x
    let b₀ : Fin ℓ → G := a₀ - Δ x₀
    have hb : Φ b ≤ 2 * M := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).2).2
    have hb₀ : Φ b₀ ≤ 2 * M := (Finset.mem_filter.mp (Finset.mem_filter.mp hx₀).2).2
    have h_emp_eq : ∀ y : G,
        (𝔼 j : Fin ℓ, ψ ((y - (x - x₀)) - b j)) = 𝔼 j : Fin ℓ, ψ (y - b₀ j) := by
      intro y
      refine Finset.expect_congr rfl fun j _ ↦ ?_
      dsimp [b, b₀, Δ]
      congr 1
      abel
    have h_diff : ∀ y : G,
        F (y - (x - x₀)) - F y =
          ((𝔼 j : Fin ℓ, ψ (y - b₀ j)) - F y) -
            ((𝔼 j : Fin ℓ, ψ ((y - (x - x₀)) - b j)) - F (y - (x - x₀))) := by
      intro y
      rw [h_emp_eq y]
      ring
    calc
      (𝔼 y : G, (F (y - (x - x₀)) - F y) ^ (2 * m))
        ≤ 𝔼 y : G, (2 : ℝ) ^ (2 * m) *
            (((𝔼 j : Fin ℓ, ψ (y - b₀ j)) - F y) ^ (2 * m) +
              ((𝔼 j : Fin ℓ, ψ ((y - (x - x₀)) - b j)) - F (y - (x - x₀))) ^ (2 * m)) := by
          refine Finset.expect_le_expect fun y _ ↦ ?_
          rw [h_diff y]
          exact sub_pow_two_mul_le _ _ m
      _ = (2 : ℝ) ^ (2 * m) *
            (Φ b₀ + 𝔼 y : G,
              ((𝔼 j : Fin ℓ, ψ ((y - (x - x₀)) - b j)) - F (y - (x - x₀))) ^ (2 * m)) := by
          rw [← Finset.mul_expect, Finset.expect_add_distrib]
      _ = (2 : ℝ) ^ (2 * m) * (Φ b₀ + Φ b) := by
          congr 2
          exact expect_sub_right
            (fun y ↦ ((𝔼 j : Fin ℓ, ψ (y - b j)) - F y) ^ (2 * m)) (x - x₀)
      _ ≤ (2 : ℝ) ^ (2 * m) * (2 * M + 2 * M) := by gcongr
      _ = 8 * ((4 * m : ℝ) ^ 2 / (ℓ : ℝ)) ^ m * (𝔼 x : G, (ψ x) ^ (2 * m)) := by
          dsimp [M]
          have h_four : (2 : ℝ) ^ (2 * m) = ((2 : ℝ) ^ 2) ^ m := pow_mul 2 2 m
          have h_mul : ((2 : ℝ) ^ 2) ^ m * ((2 * m : ℝ) ^ 2 / (ℓ : ℝ)) ^ m =
              ((4 * m : ℝ) ^ 2 / (ℓ : ℝ)) ^ m := by
            rw [← mul_pow]
            congr 1
            ring
          rw [h_four]
          linear_combination 8 * (𝔼 x : G, (ψ x) ^ (2 * m)) * h_mul

end Erdos3
