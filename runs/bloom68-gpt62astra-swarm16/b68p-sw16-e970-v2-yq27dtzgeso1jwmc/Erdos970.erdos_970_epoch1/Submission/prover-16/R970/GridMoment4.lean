import Submission.R970.GridIndep4
import Submission.R970.GridPattern4

/-!
# A high moment bound for averages on grids sampled with replacement

The statistic samples `n` values on each axis, then averages over all Cartesian
combinations of the samples. Two random replicas can share arbitrarily many
sample slots: the expansion below keeps these coincidences exact.
-/

namespace Erdos970.Grid4

open Finset Function
open scoped BigOperators

private theorem prod_means {ι β : Type*} [Fintype ι] [Fintype β] [DecidableEq ι]
    (f : ι → β → ℂ) : (∏ l, 𝔼 b, f l b) = 𝔼 I : ι → β, ∏ l, f l (I l) := by
  simp_rw [Fintype.expect_eq_sum_div_card]
  rw [prod_div_distrib, Fintype.prod_sum, prod_const, card_univ, Fintype.card_fun, Nat.cast_pow]

private theorem star_mean {β : Type*} [Fintype β] (g : β → ℂ) :
    (𝔼 b, star (g b)) = star (𝔼 b, g b) := by
  simp [Fintype.expect_eq_sum_div_card, star_div₀, star_sum]

private theorem normPow_eq (z : ℂ) (j : ℕ) : (↑(‖z‖ ^ (j+j)) : ℂ) = z^j * (star z)^j := by
  rw [← mul_pow, show z * star z = (‖z‖ ^ 2 : ℝ) from (Complex.mul_conj z).trans
    (congrArg _ (Complex.normSq_eq_norm_sq z)), ← Complex.ofReal_pow, ← pow_mul, two_mul]

variable {α : Type*} {X : α → Type*} [Fintype α] [DecidableEq α]
    [∀ a, Fintype (X a)] [∀ a, Nonempty (X a)]

/-- Average on the whole Cartesian product of one list of draws per axis. -/
noncomputable def gridAverage {n : ℕ} (f : ((a : α) → X a) → ℂ)
    (x : (a : α) → Fin n → X a) : ℂ := 𝔼 i : α → Fin n, f (fun a ↦ x a (i a))

private def copy {β : Type*} (f : β → ℂ) (j : ℕ) : Fin (j+j) → β → ℂ :=
  Fin.addCases (fun _ ↦ f) (fun _ y ↦ star (f y))

private theorem copy_cases {β : Type*} (f : β → ℂ) (j : ℕ) (l : Fin (j+j)) :
    copy f j l = f ∨ copy f j l = fun y ↦ star (f y) := by
  induction l using Fin.addCases with
  | left l => exact Or.inl (Fin.addCases_left l)
  | right l => exact Or.inr (Fin.addCases_right l)

omit [∀ a, Fintype (X a)] [∀ a, Nonempty (X a)] in
private theorem grid_expand {j n : ℕ} (f : ((a : α) → X a) → ℂ)
    (x : (a : α) → Fin n → X a) :
    (↑(‖gridAverage f x‖ ^ (j+j)) : ℂ) = 𝔼 I : α → Fin (j+j) → Fin n,
      ∏ l, copy f j l (fun a ↦ x a (I a l)) := by
  calc
    _ = ∏ l : Fin (j+j), 𝔼 i : α → Fin n, copy f j l (fun a ↦ x a (i a)) := by
      rw [normPow_eq, Fin.prod_univ_add]
      simp only [copy, Fin.addCases_left, Fin.addCases_right, Fin.prod_const, star_mean, gridAverage]
    _ = 𝔼 I : Fin (j+j) → α → Fin n, ∏ l, copy f j l (fun a ↦ x a (I l a)) :=
      prod_means (ι := Fin (j+j)) (β := α → Fin n) (fun l i ↦ copy f j l (fun a ↦ x a (i a)))
    _ = _ := Fintype.expect_equiv (Equiv.piComm fun (_ : Fin (j+j)) (_ : α) ↦ Fin n) _ _
      (fun _ ↦ rfl)

private theorem copy_cond {j n : ℕ} (I : α → Fin (j+j) → Fin n) {η : ℝ}
    (hη : 0 ≤ η) (hη₁ : η ≤ 1) (f : ((a : α) → X a) → ℂ) (hf : ∀ y, ‖f y‖ ≤ 1)
    (hp : ∀ a b, a ≠ b → ∀ y : (c : α) → X c,
      ‖𝔼 u : X a, 𝔼 v : X b, f (update (update y a u) b v)‖ ≤ η) :
    ‖𝔼 x : (a : α) → Fin n → X a, ∏ l, copy f j l (fun a ↦ x a (I a l))‖ ≤
      η^j + (if (goodReplicas I).card < j then 1 else 0) := by
  have hc := grid_indep_bound I (copy f j) hη (fun l y ↦ by
    rcases copy_cases f j l with h | h <;> simpa only [h, norm_star] using hf y)
    (fun l a b hne y ↦ by
      rcases copy_cases f j l with h | h <;> simpa only [h, star_mean, norm_star] using hp a b hne y)
    (goodReplicas I) (fun l hl ↦ good_iff_exists.mp (mem_goodReplicas.mp hl))
  split_ifs with h
  · exact hc.trans ((pow_le_one₀ hη hη₁).trans (le_add_of_nonneg_left (pow_nonneg hη j)))
  · rw [add_zero]; exact hc.trans (pow_le_pow_of_le_one hη hη₁ (le_of_not_gt h))

/-- Exact bad-table probability version, leaving the elementary counting bound separate. -/
theorem gridMoment_le {n : ℕ} (hn : 0 < n) (j : ℕ) (f : ((a : α) → X a) → ℂ)
    (hf : ∀ y, ‖f y‖ ≤ 1) {η : ℝ} (hη : 0 ≤ η) (hη₁ : η ≤ 1)
    (hp : ∀ a b, a ≠ b → ∀ y : (c : α) → X c,
      ‖𝔼 u : X a, 𝔼 v : X b, f (update (update y a u) b v)‖ ≤ η) :
    (𝔼 x : (a : α) → Fin n → X a, ‖gridAverage f x‖^(j+j)) ≤ η^j + badProbability α j n := by
  have : NeZero n := ⟨hn.ne'⟩
  let M := 𝔼 x : (a : α) → Fin n → X a, ‖gridAverage f x‖^(j+j)
  have hM : 0 ≤ M := by
    apply expect_nonneg; intros; positivity
  have hcast : (M : ℂ) = 𝔼 I : α → Fin (j+j) → Fin n, 𝔼 x : (a : α) → Fin n → X a,
      ∏ l, copy f j l (fun a ↦ x a (I a l)) := by
    rw [← expect_comm]
    calc
      _ = 𝔼 x : (a : α) → Fin n → X a, (↑(‖gridAverage f x‖^(j+j)) : ℂ) := by
        simp only [M, Fintype.expect_eq_sum_div_card, Complex.ofReal_div, Complex.ofReal_sum,
          Complex.ofReal_natCast]
      _ = _ := expect_congr rfl fun _ _ ↦ grid_expand ..
  calc
    M = ‖(M:ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hM]
    _ ≤ 𝔼 I : α → Fin (j+j) → Fin n,
        ‖𝔼 x : (a : α) → Fin n → X a, ∏ l, copy f j l (fun a ↦ x a (I a l))‖ :=
      hcast ▸ RCLike.norm_expect_le (K := ℂ)
    _ ≤ 𝔼 I : α → Fin (j+j) → Fin n, (η^j + if (goodReplicas I).card < j then 1 else 0) :=
      expect_le_expect fun I _ ↦ copy_cond I hη hη₁ f hf hp
    _ = _ := by
      rw [expect_add_distrib, Fintype.expect_const, badProbability_eq_indicatorSum, Fintype.expect_eq_sum_div_card,
        card_tables, Nat.cast_pow]

/-- Sampling each axis with replacement preserves the unconditional product mean. -/
theorem mean_gridAverage {n : ℕ} (hn : 0 < n) (g : ((a : α) → X a) → ℂ) :
    (𝔼 x : (a : α) → Fin n → X a, gridAverage g x) = 𝔼 y, g y := by
  have : NeZero n := ⟨hn.ne'⟩
  simp_rw [gridAverage, expect_comm (univ : Finset ((a : α) → Fin n → X a))]
  refine (expect_congr rfl fun i _ ↦ ?_).trans (Fintype.expect_const _)
  let A := (a : α) → Fin n → X a
  let B := (a : α) → X a
  let swap : A × B → A × B := fun p ↦ (fun a ↦ update (p.1 a) (i a) (p.2 a),
    fun a ↦ p.1 a (i a))
  have hswap : Involutive swap := by rintro ⟨x,y⟩; simp [swap]
  have h := Fintype.expect_bijective swap hswap.bijective
    (fun p ↦ g (fun a ↦ p.1 a (i a))) (fun p ↦ g p.2) (fun _ ↦ rfl)
  have eqn (F : A × B → ℂ) : (𝔼 p, F p) = 𝔼 x, 𝔼 y, F (x,y) := expect_product univ univ F
  rw [eqn,eqn] at h
  simpa only [Fintype.expect_const] using h

/-- Simultaneously approximate zero for a family of two-axis-mixing tests, while
retaining a specified bias in an arbitrary additional bounded observable. -/
theorem exists_grid {Γ : Type*} [Fintype Γ] {n : ℕ} (hn : 0 < n) (j : ℕ)
    (f : Γ → ((a : α) → X a) → ℂ) (g : ((a : α) → X a) → ℂ)
    (hf : ∀ t y, ‖f t y‖ ≤ 1) (hg : ∀ y, ‖g y‖ ≤ 1)
    {η δ τ : ℝ} (hη : 0 ≤ η) (hη₁ : η ≤ 1) (hδ : 0 < δ) (hτ : 0 ≤ τ)
    (hp : ∀ t a b, a ≠ b → ∀ y : (c : α) → X c,
      ‖𝔼 u : X a, 𝔼 v : X b, f t (update (update y a u) b v)‖ ≤ η)
    (hs : τ + Fintype.card Γ * (η^j + badProbability α j n) / δ^(j+j) < ‖𝔼 y, g y‖) :
    ∃ x : (a : α) → Fin n → X a,
      (∀ t, ‖gridAverage (f t) x‖ ≤ δ) ∧ τ ≤ ‖gridAverage g x‖ := by
  classical
  have : NeZero n := ⟨hn.ne'⟩
  let W := fun (x : (a : α) → Fin n → X a) ↦ ∑ t, ‖gridAverage (f t) x‖^(j+j)
  have hW : (𝔼 x, W x) ≤ Fintype.card Γ * (η^j + badProbability α j n) := by
    simp only [W, expect_sum_comm]
    simpa only [sum_const, card_univ, nsmul_eq_mul] using
      sum_le_sum (s := (univ : Finset Γ)) (fun t _ ↦ gridMoment_le hn j (f t) (hf t) hη hη₁ (hp t))
  by_contra hno
  push Not at hno
  have point (x : (a : α) → Fin n → X a) : ‖gridAverage g x‖ ≤ τ + W x / δ^(j+j) := by
    by_cases h : ∀ t, ‖gridAverage (f t) x‖ ≤ δ
    · exact (hno x h).le.trans (le_add_of_nonneg_right (by dsimp [W]; positivity))
    · push Not at h
      obtain ⟨t,ht⟩ := h
      have ht' : ‖gridAverage (f t) x‖^(j+j) ≤ W x :=
        single_le_sum (f := fun t ↦ ‖gridAverage (f t) x‖^(j+j)) (fun _ _ ↦ by positivity) (mem_univ t)
      have hW' : 1 ≤ W x / δ^(j+j) := (one_le_div₀ (pow_pos hδ _)).mpr
        ((pow_le_pow_left₀ hδ.le ht.le _).trans ht')
      exact ((RCLike.norm_expect_le (K := ℂ)).trans (expect_le univ_nonempty fun _ _ ↦ hg _)).trans
        (hW'.trans (le_add_of_nonneg_left hτ))
  apply hs.not_ge
  rw [← mean_gridAverage hn]
  calc
    _ ≤ _ := (RCLike.norm_expect_le (K := ℂ)).trans (expect_le_expect fun x _ ↦ point x)
    _ = τ + (𝔼 x, W x) / δ^(j+j) := by rw [expect_add_distrib, Fintype.expect_const, ← expect_div]
    _ ≤ _ := add_le_add_right (div_le_div_of_nonneg_right hW (pow_nonneg hδ.le _)) _

end Erdos970.Grid4
