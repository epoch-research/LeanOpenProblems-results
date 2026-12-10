import Submission.FiniteMarginalLaw
import Mathlib.Algebra.BigOperators.Fin

/-!
# Finite kernels: the shared scalar/matrix interface

The only probability structure is `FiniteLaw.Distribution`. A kernel is a
function to that structure. `joint` retains the past, `bind` forgets it,
and `historyLaw` retains the entire sequence of actual choices. No hypothesis
asserts a tower, conditional expectation, MGF, or tail conclusion.

The normalization of a kernel at an unreachable history is harmless: support
lemmas below ensure that it has no effect on the joint law. Conditional laws
at positive histories are proved in `StarWindowFiniteKernelProbability`.
-/

set_option linter.unusedSectionVars false
open scoped BigOperators Classical
noncomputable section

namespace StarWindowFiniteKernel

open FiniteLaw

variable {Ω Ξ H : Type*} [Fintype Ω] [Fintype Ξ] [Fintype H]

lemma nonneg_mul_pos_iff {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 < a * b ↔ 0 < a ∧ 0 < b :=
  ⟨fun h => ⟨pos_of_mul_pos_left h hb, pos_of_mul_pos_right h ha⟩,
    fun h => mul_pos h.1 h.2⟩

lemma distribution_ext {μ ν : Distribution Ω} (h : ∀ x, μ.weight x = ν.weight x) : μ = ν := by
  cases μ
  cases ν
  congr
  exact funext h

lemma expect_const (μ : Distribution Ω) (c : ℝ) : μ.expectation (fun _ => c) = c := by
  simp only [Distribution.expectation, ← Finset.sum_mul, μ.total, one_mul]

lemma expect_add (μ : Distribution Ω) (f g : Ω → ℝ) :
    μ.expectation (fun x => f x + g x) = μ.expectation f + μ.expectation g := by
  simp only [Distribution.expectation, mul_add, Finset.sum_add_distrib]

lemma expect_mul (μ : Distribution Ω) (c : ℝ) (f : Ω → ℝ) :
    μ.expectation (fun x => c * f x) = c * μ.expectation f := by
  simp only [Distribution.expectation, mul_left_comm (μ.weight _) c, Finset.mul_sum]

lemma expect_sum {ι : Type*} (μ : Distribution Ω) (s : Finset ι) (f : ι → Ω → ℝ) :
    μ.expectation (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, μ.expectation (f i) := by
  simp only [Distribution.expectation, Finset.mul_sum]
  exact Finset.sum_comm

lemma expect_mono_support (μ : Distribution Ω) {f g : Ω → ℝ}
    (h : ∀ x, 0 < μ.weight x → f x ≤ g x) : μ.expectation f ≤ μ.expectation g := by
  apply Finset.sum_le_sum
  intro x _
  by_cases hx : 0 < μ.weight x
  · exact mul_le_mul_of_nonneg_left (h x hx) (μ.nonneg x)
  · have hz : μ.weight x = 0 := le_antisymm (le_of_not_gt hx) (μ.nonneg x)
    simp [hz]

lemma expect_mono (μ : Distribution Ω) {f g : Ω → ℝ} (h : ∀ x, f x ≤ g x) :
    μ.expectation f ≤ μ.expectation g := expect_mono_support μ fun x _ => h x

lemma expect_congr_support (μ : Distribution Ω) {f g : Ω → ℝ}
    (h : ∀ x, 0 < μ.weight x → f x = g x) : μ.expectation f = μ.expectation g :=
  le_antisymm (expect_mono_support μ fun x hx => (h x hx).le)
    (expect_mono_support μ fun x hx => (h x hx).ge)

lemma expect_nonneg_support (μ : Distribution Ω) {f : Ω → ℝ}
    (h : ∀ x, 0 < μ.weight x → 0 ≤ f x) : 0 ≤ μ.expectation f := by
  simpa only [expect_const] using expect_mono_support μ h

lemma expect_pointMass (x : Ω) (f : Ω → ℝ) :
    (Distribution.pointMass x).expectation f = f x := by
  simp [Distribution.expectation, Distribution.pointMass]

/-- Composition of finite kernels, without retaining the intermediate state. -/
def bind (μ : Distribution Ω) (K : Ω → Distribution Ξ) : Distribution Ξ where
  weight y := ∑ x, μ.weight x * (K x).weight y
  nonneg y := Finset.sum_nonneg fun x _ => mul_nonneg (μ.nonneg x) ((K x).nonneg y)
  total := by
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, Distribution.total, mul_one]

lemma expectation_bind (μ : Distribution Ω) (K : Ω → Distribution Ξ) (f : Ξ → ℝ) :
    (bind μ K).expectation f = μ.expectation (fun x => (K x).expectation f) := by
  simp only [Distribution.expectation, bind, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum, mul_assoc]

lemma bind_pos_iff (μ : Distribution Ω) (K : Ω → Distribution Ξ) (y : Ξ) :
    0 < (bind μ K).weight y ↔ ∃ x, 0 < μ.weight x ∧ 0 < (K x).weight y := by
  change 0 < (∑ x, μ.weight x * (K x).weight y) ↔ _
  rw [Finset.sum_pos_iff_of_nonneg (fun x _ => mul_nonneg (μ.nonneg x) ((K x).nonneg y))]
  simp only [Finset.mem_univ, true_and, nonneg_mul_pos_iff (μ.nonneg _) ((K _).nonneg _)]

lemma bind_assoc {Z : Type*} [Fintype Z] (μ : Distribution Ω)
    (K : Ω → Distribution Ξ) (L : Ξ → Distribution Z) :
    bind (bind μ K) L = bind μ (fun x => bind (K x) L) := by
  apply distribution_ext
  intro z
  simp only [bind, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum, mul_assoc]

/-- The joint law of an actual past and a next draw from its own kernel. -/
def joint (μ : Distribution H) (K : H → Distribution Ω) : Distribution (H × Ω) where
  weight p := μ.weight p.1 * (K p.1).weight p.2
  nonneg p := mul_nonneg (μ.nonneg p.1) ((K p.1).nonneg p.2)
  total := by
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum, Distribution.total, mul_one]

lemma joint_pos_iff (μ : Distribution H) (K : H → Distribution Ω) (h : H) (x : Ω) :
    0 < (joint μ K).weight (h, x) ↔ 0 < μ.weight h ∧ 0 < (K h).weight x :=
  nonneg_mul_pos_iff (μ.nonneg h) ((K h).nonneg x)

/-- The exact finite expectation tower, including unreachable pasts. -/
lemma expectation_joint (μ : Distribution H) (K : H → Distribution Ω) (f : H × Ω → ℝ) :
    (joint μ K).expectation f =
      μ.expectation (fun h => (K h).expectation (fun x => f (h, x))) := by
  simp only [Distribution.expectation, joint, Fintype.sum_prod_type,
    Finset.mul_sum, mul_assoc]

/-- Independent product of two laws. -/
def product (μ : Distribution H) (ν : Distribution Ω) : Distribution (H × Ω) :=
  joint μ (fun _ => ν)

lemma expectation_product_mul (μ : Distribution H) (ν : Distribution Ω)
    (f : H → ℝ) (g : Ω → ℝ) :
    (product μ ν).expectation (fun p => f p.1 * g p.2) =
      μ.expectation f * ν.expectation g := by
  rw [product, expectation_joint]
  simp only [expect_mul]
  simp only [Distribution.expectation, ← mul_assoc, ← Finset.sum_mul]

/-- State laws for a time-indexed kernel. States may themselves encode histories. -/
def stateLaw (μ : Distribution Ω) (K : ℕ → Ω → Distribution Ω) : ℕ → Distribution Ω
  | 0 => μ
  | n + 1 => bind (stateLaw μ K n) (K n)

lemma stateLaw_expectation_succ (μ : Distribution Ω) (K : ℕ → Ω → Distribution Ω)
    (n : ℕ) (f : Ω → ℝ) :
    (stateLaw μ K (n + 1)).expectation f =
      (stateLaw μ K n).expectation (fun x => (K n x).expectation f) :=
  expectation_bind _ _ _

/-- Finite complete histories over a fixed alphabet. -/
abbrev History (Ω : Type*) (n : ℕ) := Fin n → Ω

/-- The constructed history law; there is no conditioning on a future success event. -/
def historyLaw (K : (n : ℕ) → History Ω n → Distribution Ω) :
    (n : ℕ) → Distribution (History Ω n)
  | 0 => Distribution.pointMass Fin.elim0
  | n + 1 => (joint (historyLaw K n) (K n)).map (fun p => Fin.snoc p.1 p.2)

lemma historyLaw_expectation_succ (K : (n : ℕ) → History Ω n → Distribution Ω)
    (n : ℕ) (f : History Ω (n + 1) → ℝ) :
    (historyLaw K (n + 1)).expectation f =
      (historyLaw K n).expectation (fun h => (K n h).expectation (fun x => f (Fin.snoc h x))) := by
  rw [historyLaw, Distribution.expectation_map, expectation_joint]

lemma snoc_injective (n : ℕ) :
    Function.Injective (fun p : History Ω n × Ω => (Fin.snoc p.1 p.2 : History Ω (n + 1))) := by
  intro p q hpq
  have h₁ := congrArg Fin.init hpq
  have h₂ := congrFun hpq (Fin.last n)
  simp only [Fin.init_snoc] at h₁
  simp only [Fin.snoc_last] at h₂
  exact Prod.ext h₁ h₂

lemma historyLaw_weight_snoc (K : (n : ℕ) → History Ω n → Distribution Ω)
    (n : ℕ) (h : History Ω n) (x : Ω) :
    (historyLaw K (n + 1)).weight (Fin.snoc h x) =
      (historyLaw K n).weight h * (K n h).weight x := by
  rw [historyLaw]
  simp only [Distribution.map]
  simp [joint, Fintype.sum_prod_type, ite_and]

lemma historyLaw_pos_snoc_iff (K : (n : ℕ) → History Ω n → Distribution Ω)
    (n : ℕ) (h : History Ω n) (x : Ω) :
    0 < (historyLaw K (n + 1)).weight (Fin.snoc h x) ↔
      0 < (historyLaw K n).weight h ∧ 0 < (K n h).weight x := by
  rw [historyLaw_weight_snoc]
  exact nonneg_mul_pos_iff ((historyLaw K n).nonneg h) ((K n h).nonneg x)

lemma bind_pointMass_left (x : Ω) (K : Ω → Distribution Ξ) :
    bind (Distribution.pointMass x) K = K x := by
  apply distribution_ext
  intro y
  simp [bind, Distribution.pointMass, ite_mul]

lemma bind_pointMass_right (μ : Distribution Ω) : bind μ Distribution.pointMass = μ := by
  apply distribution_ext
  intro x
  simp [bind, Distribution.pointMass, mul_ite, eq_comm]

end StarWindowFiniteKernel
