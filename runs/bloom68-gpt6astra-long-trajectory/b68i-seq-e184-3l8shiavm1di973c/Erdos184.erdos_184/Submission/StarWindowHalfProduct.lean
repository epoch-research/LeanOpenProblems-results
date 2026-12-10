import Submission.StarWindowBernoulli

/-!
# Exact finite product pushforwards for reservoir sampling

These are identities of explicit probability vectors, including zero-mass
assignments. In particular restricting a new original-label puncture to a
fixed current subtype gives its genuine independent Bernoulli law.
-/

set_option linter.unusedSectionVars false
open scoped BigOperators Classical
noncomputable section
namespace StarWindowHalf
open FiniteLaw StarWindowFiniteKernel StarWindowBernoulli
variable {ι Ω Ξ Z : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype Ω] [Fintype Ξ] [Fintype Z]

lemma prob_map (μ : Distribution Ω) (f : Ω → Ξ) (P : Ξ → Prop) :
    (μ.map f).prob P = μ.prob (fun x => P (f x)) := by
  simp_rw [Distribution.prob_eq_expectation]
  exact Distribution.expectation_map μ f _

lemma ext_expectation {μ ν : Distribution Ω}
    (h : ∀ f : Ω → ℝ, μ.expectation f = ν.expectation f) : μ = ν := by
  apply distribution_ext
  intro x
  simpa only [← Distribution.prob_eq_expectation, prob_singleton] using
    h (fun y => if y = x then 1 else 0)

lemma map_comp (μ : Distribution Ω) (f : Ω → Ξ) (g : Ξ → Z) :
    (μ.map f).map g = μ.map (fun x => g (f x)) := by
  apply ext_expectation
  intro a
  simp only [Distribution.expectation_map]

lemma indicator_forall (P : ι → Prop) :
    (if ∀ i, P i then (1 : ℝ) else 0) = ∏ i, if P i then 1 else 0 := by
  by_cases h : ∀ i, P i
  · simp [h]
  · obtain ⟨i, hi⟩ := not_forall.mp h
    rw [if_neg h]
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)).symm

/-- Independent coordinate maps preserve the exact product law. -/
theorem pi_map (μ : ι → Distribution Ω) (f : ι → Ω → Ξ) :
    (piLaw μ).map (fun x i => f i (x i)) = piLaw (fun i => (μ i).map (f i)) := by
  apply distribution_ext
  intro z
  change (piLaw μ).prob (fun x => (fun i => f i (x i)) = z) =
    ∏ i, ((μ i).map (f i)).weight (z i)
  rw [Distribution.prob_eq_expectation]
  simp_rw [funext_iff, indicator_forall]
  rw [expectation_pi_prod μ (fun i a => if f i a = z i then (1 : ℝ) else 0)]
  simp only [Distribution.expectation, Distribution.map, mul_ite, mul_one, mul_zero]

/-- Two independent complete source assignments may be combined coordinatewise.
This is a sum/product identity, not an independence assumption. -/
theorem pi_bind_map (μ : ι → Distribution Ω) (ν : ι → Distribution Ξ)
    (f : ι → Ω → Ξ → Z) :
    bind (piLaw μ) (fun x => (piLaw ν).map (fun y i => f i (x i) (y i))) =
      piLaw (fun i => bind (μ i) (fun a => (ν i).map (f i a))) := by
  apply distribution_ext
  intro z
  rw [← prob_singleton, prob_bind]
  simp_rw [prob_map, Distribution.prob_eq_expectation, funext_iff, indicator_forall]
  have hi (x : ι → Ω) := expectation_pi_prod ν
    (fun i b => if f i (x i) b = z i then (1 : ℝ) else 0)
  simp_rw [hi]
  rw [expectation_pi_prod μ (fun i a => (ν i).expectation
    (fun b => if f i a b = z i then (1 : ℝ) else 0))]
  simp only [piLaw, StarWindowFiniteKernel.bind, Distribution.map, Distribution.expectation,
    mul_ite, mul_one, mul_zero]

/-- The product marginal on an arbitrary fixed subtype, with no conditioning. -/
theorem pi_restrict [Inhabited Ω] (μ : ι → Distribution Ω) (p : ι → Prop)
    [DecidablePred p] [Fintype (Subtype p)] :
    (piLaw μ).map (fun x (i : Subtype p) => x i) = piLaw (fun i : Subtype p => μ i) := by
  apply distribution_ext
  intro z
  let z' : ι → Ω := fun i => if hi : p i then z ⟨i, hi⟩ else default
  have he (x : ι → Ω) : (fun i : Subtype p => x i) = z ↔ ∀ i, p i → x i = z' i := by
    constructor
    · intro h i hi
      simpa only [z', dif_pos hi] using congrFun h ⟨i, hi⟩
    · intro h
      funext i
      simpa only [z', dif_pos i.property] using h i i.property
  change (piLaw μ).prob (fun x => (fun i : Subtype p => x i) = z) = _
  rw [Distribution.prob_eq_expectation]
  simp_rw [he]
  have hind : (fun x : ι → Ω => if ∀ i, p i → x i = z' i then (1 : ℝ) else 0) =
      (fun x => ∏ i, if p i → x i = z' i then (1 : ℝ) else 0) := by
    funext x
    convert indicator_forall (fun i : ι => p i → x i = z' i) using 1
    · by_cases h : ∀ i, p i → x i = z' i <;> simp [h]
    · apply Finset.prod_congr rfl
      intro i _
      by_cases h : p i → x i = z' i <;> simp [h]
  rw [hind]
  have hf (i : ι) (a : Ω) :
      (if p i → a = z' i then (1 : ℝ) else 0) =
        if p i then (if a = z' i then 1 else 0) else 1 := by
    by_cases hi : p i <;> simp [hi]
  simp_rw [hf]
  rw [expectation_pi_prod μ (fun i a => if p i then (if a = z' i then (1 : ℝ) else 0) else 1)]
  simp only [expect_ite_const, expect_const, ← Distribution.prob_eq_expectation, prob_singleton]
  rw [← Finset.prod_filter, Finset.prod_subtype (p := p) _ (by simp)]
  change (∏ i : Subtype p, (μ i).weight (z' i)) = ∏ i : Subtype p, (μ i).weight (z i)
  apply Finset.prod_congr rfl
  intro i _
  simp [z', i.property]

lemma bernoulli_not {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (bernoulli p hp0 hp1).map Bool.not =
      bernoulli (1 - p) (sub_nonneg.mpr hp1) (by linarith) := by
  apply distribution_ext
  intro b
  cases b <;> simp [Distribution.map, bernoulli]

lemma bernoulli_thin {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    bind (bernoulli p hp0 hp1) (fun a =>
      (bernoulli q hq0 hq1).map (fun b => a && !b)) =
    bernoulli (p * (1 - q)) (mul_nonneg hp0 (sub_nonneg.mpr hq1))
      (by nlinarith) := by
  apply distribution_ext
  intro b
  cases b <;> simp [StarWindowFiniteKernel.bind, Distribution.map, bernoulli] <;> ring

end StarWindowHalf
