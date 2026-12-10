import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Tactic

/-!
# Splitting the four-label entropy deficit of a finite event law

All entropies use the natural logarithm. No positivity of individual atoms or
surjectivity of label maps is required. The law conditional on a null class is
chosen to be the parent law; it always has coefficient zero in an average.
-/

namespace Erdos101.EntropySplit

noncomputable section
open Finset
open scoped Classical BigOperators

/-- A finite probability distribution, with real (not necessarily rational) masses. -/
structure Law (α : Type*) [Fintype α] where
  mass : α → ℝ
  nonneg : ∀ a, 0 ≤ mass a
  total : ∑ a, mass a = 1

namespace Law
variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]

instance : CoeFun (Law α) (fun _ => α → ℝ) := ⟨Law.mass⟩

@[simp] theorem sum_mass (p : Law α) : ∑ a, p a = 1 := p.total

/-- Expectation of a real-valued test. -/
def expect (p : Law α) (g : α → ℝ) : ℝ := ∑ a, p a * g a

theorem expect_add (p : Law α) (f g : α → ℝ) :
    p.expect (fun a => f a + g a) = p.expect f + p.expect g := by
  simp only [expect, mul_add, sum_add_distrib]

theorem expect_sub (p : Law α) (f g : α → ℝ) :
    p.expect (fun a => f a - g a) = p.expect f - p.expect g := by
  simp only [expect, mul_sub, sum_sub_distrib]

theorem expect_neg (p : Law α) (f : α → ℝ) :
    p.expect (fun a => -f a) = -p.expect f := by
  simp only [expect, mul_neg, sum_neg_distrib]

theorem expect_div (p : Law α) (f : α → ℝ) (k : ℝ) :
    p.expect (fun a => f a / k) = p.expect f / k := by
  simp only [expect, ← mul_div_assoc, sum_div]

theorem expect_indicator (p : Law α) (a : α) :
    p.expect (fun b => if b = a then 1 else 0) = p a := by
  simp [expect, mul_ite]

/-- Pushforward (the marginal law of a label). -/
def map (p : Law α) (X : α → β) : Law β where
  mass b := ∑ a, if X a = b then p a else 0
  nonneg b := sum_nonneg fun a _ => ite_nonneg (p.nonneg a) le_rfl
  total := by rw [sum_comm]; simp

theorem map_apply (p : Law α) (X : α → β) (b : β) :
    p.map X b = ∑ a, if X a = b then p a else 0 := rfl

theorem mass_le_map (p : Law α) (X : α → β) (a : α) : p a ≤ p.map X (X a) := by
  simpa [map_apply] using
    (single_le_sum (f := fun z => if X z = X a then p z else 0)
      (fun z _ => ite_nonneg (p.nonneg z) le_rfl) (mem_univ a))

theorem expect_map (p : Law α) (X : α → β) (g : β → ℝ) :
    (p.map X).expect g = p.expect (fun a => g (X a)) := by
  simp only [expect, map_apply, sum_mul, ite_mul, zero_mul]
  rw [sum_comm]; simp

/-- Shannon entropy in nats; `Real.negMulLog 0 = 0`. -/
def entropy (p : Law α) : ℝ := ∑ a, Real.negMulLog (p a)

/-- Entropy of a label under the event law. -/
def H (p : Law α) (X : α → β) : ℝ := (p.map X).entropy

theorem entropy_eq_neg_expect_log (p : Law α) :
    p.entropy = -p.expect (fun a => Real.log (p a)) := by
  simp [entropy, expect, Real.negMulLog_eq_neg]

theorem H_eq_neg_expect_log (p : Law α) (X : α → β) :
    p.H X = -p.expect (fun a => Real.log (p.map X (X a))) := by
  rw [H, entropy_eq_neg_expect_log, expect_map]

/-- Entropy depends only on the partition into label fibers. -/
theorem H_congr_fibers (p : Law α) {X : α → β} {Y : α → γ}
    (h : ∀ a b, X a = X b ↔ Y a = Y b) : p.H X = p.H Y := by
  simp only [H_eq_neg_expect_log, map_apply, h]

theorem H_of_injective (p : Law α) {X : α → β} (hX : Function.Injective X) :
    p.H X = p.entropy := by
  simp [H_eq_neg_expect_log, entropy_eq_neg_expect_log, map_apply, hX.eq_iff]

@[simp] theorem H_id (p : Law α) : p.H id = p.entropy := p.H_of_injective Function.injective_id

/-- The normalized restriction to `J = j`. On a null class, return `p`. -/
def cond (p : Law α) (J : α → β) (j : β) : Law α :=
  if h : p.map J j = 0 then p else
    { mass := fun a => (if J a = j then p a else 0) / p.map J j
      nonneg := fun a => div_nonneg (ite_nonneg (p.nonneg a) le_rfl)
        ((p.map J).nonneg j)
      total := by rw [← sum_div, ← map_apply, div_self h] }

theorem cond_of_zero (p : Law α) (J : α → β) {j : β} (h : p.map J j = 0) :
    p.cond J j = p := by simp [cond, h]

theorem cond_apply_of_ne_zero (p : Law α) (J : α → β) {j : β} (h : p.map J j ≠ 0) (a : α) :
    p.cond J j a = (if J a = j then p a else 0) / p.map J j := by
  simp [cond, h]

theorem weight_mul_cond (p : Law α) (J : α → β) (j : β) (a : α) :
    p.map J j * p.cond J j a = if J a = j then p a else 0 := by
  by_cases h : p.map J j = 0
  · rw [h, zero_mul]
    split
    · next ha => exact le_antisymm (p.nonneg a) (by simpa [ha, h] using p.mass_le_map J a)
    · rfl
  · rw [p.cond_apply_of_ne_zero J h a]; field_simp

/-- Finite law of total expectation. -/
theorem expect_cond (p : Law α) (J : α → β) (g : α → ℝ) :
    (p.map J).expect (fun j => (p.cond J j).expect g) = p.expect g := by
  simp only [expect, mul_sum, ← mul_assoc, weight_mul_cond, ite_mul, zero_mul]
  rw [sum_comm]; simp

theorem expect_map_cond (p : Law α) (J : α → β) (X : α → γ) (g : γ → ℝ) :
    (p.map J).expect (fun j => ((p.cond J j).map X).expect g) = (p.map X).expect g := by
  simp only [expect_map (p.cond J _) X, expect_cond, expect_map p X]

theorem mix_map_cond (p : Law α) (J : α → β) (X : α → γ) (x : γ) :
    (p.map J).expect (fun j => (p.cond J j).map X x) = p.map X x := by
  simpa only [expect_indicator] using p.expect_map_cond J X (fun y => if y = x then 1 else 0)

/-- The joint law is class mass times the conditional marginal. -/
theorem weight_mul_map_cond (p : Law α) (J : α → β) (X : α → γ) (j : β) (x : γ) :
    p.map J j * (p.cond J j).map X x = p.map (fun a => (J a, X a)) (j, x) := by
  rw [map_apply (p.cond J j) X x, map_apply p (fun a => (J a, X a)) (j, x), mul_sum]
  apply sum_congr rfl; intro a _
  rw [mul_ite, mul_zero, weight_mul_cond]
  by_cases hx : X a = x <;> simp [hx]

/-- Chain rule with actual normalized conditional laws, including null classes. -/
theorem H_pair (p : Law α) (J : α → β) (X : α → γ) :
    p.H (fun a => (J a, X a)) = p.H J + (p.map J).expect (fun j => (p.cond J j).H X) := by
  have row (j : β) : (∑ x, Real.negMulLog (p.map (fun a => (J a, X a)) (j,x))) =
      Real.negMulLog (p.map J j) + p.map J j * (p.cond J j).H X := by
    simp only [← weight_mul_map_cond, Real.negMulLog_mul, sum_add_distrib, ← sum_mul,
      sum_mass, one_mul, ← mul_sum, H, entropy]
  change (∑ z : β × γ, Real.negMulLog (p.map (fun a => (J a, X a)) z)) = _
  rw [Fintype.sum_prod_type]; simp only [row, sum_add_distrib]; rfl

/-- Mutual information `I(X;J)`, expressed as the drop in the entropy of `X`. -/
def I (p : Law α) (X : α → γ) (J : α → β) : ℝ :=
  p.H X - (p.map J).expect (fun j => (p.cond J j).H X)

theorem I_eq_entropies (p : Law α) (X : α → γ) (J : α → β) :
    p.I X J = p.H X + p.H J - p.H (fun a => (J a, X a)) := by
  rw [I, H_pair]; ring

/-- `X` determines `J`: one can read the component from `X` alone. -/
def Determines (X : α → γ) (J : α → β) : Prop := ∀ a b, X a = X b → J a = J b

omit [Fintype α] [Fintype β] [Fintype γ] in
theorem Determines.of_factor {X : α → γ} {J : α → β} (read : γ → β)
    (h : ∀ a, J a = read (X a)) : Determines X J :=
  fun a b e => (h a).trans ((congrArg read e).trans (h b).symm)

theorem I_of_determines (p : Law α) {X : α → γ} {J : α → β} (h : Determines X J) :
    p.I X J = p.H J := by
  have e : p.H (fun a => (J a, X a)) = p.H X :=
    p.H_congr_fibers (fun a b => ⟨fun he => congrArg Prod.snd he,
      fun he => Prod.ext (h a b he) he⟩)
  rw [I_eq_entropies, e]; ring

/-- Real-valued finite relative entropy. KL inequalities for this expression require
that `q` cover the support of `p`, as Lean totalizes `Real.log 0`. -/
def kl (p q : Law α) : ℝ := -p.entropy - p.expect (fun a => Real.log (q a))

theorem kl_eq_sum (p q : Law α) :
    p.kl q = ∑ a, p a * (Real.log (p a) - Real.log (q a)) := by
  simp only [kl, entropy_eq_neg_expect_log, neg_neg, expect, mul_sub, sum_sub_distrib]

theorem I_eq_expect_kl (p : Law α) (X : α → γ) (J : α → β) :
    p.I X J = (p.map J).expect (fun j => ((p.cond J j).map X).kl (p.map X)) := by
  simp only [I, kl, expect_sub, expect_neg, expect_map_cond, H, entropy_eq_neg_expect_log]
  ring

theorem map_cond_support (p : Law α) (J : α → β) (X : α → γ) (j : β) (x : γ)
    (hx : 0 < (p.cond J j).map X x) : 0 < p.map X x := by
  by_cases h : p.map J j = 0
  · simpa only [cond_of_zero p J h] using hx
  · have hw := lt_of_le_of_ne ((p.map J).nonneg j) (Ne.symm h)
    calc
      0 < p.map J j * (p.cond J j).map X x := mul_pos hw hx
      _ ≤ (p.map J).expect (fun k => (p.cond J k).map X x) :=
        single_le_sum (fun k _ => mul_nonneg ((p.map J).nonneg k) (((p.cond J k).map X).nonneg x))
          (mem_univ j)
      _ = p.map X x := p.mix_map_cond J X x

/-- The scalar log inequality behind the squared Hellinger lower bound for KL. -/
private theorem hellinger_atom {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (h : 0 < s → 0 < t) :
    (Real.sqrt s - Real.sqrt t)^2 ≤ s * (Real.log s - Real.log t) - s + t := by
  rcases hs.eq_or_lt with hs0 | hspos
  · subst s; simp [Real.sq_sqrt ht]
  have hs' := Real.sqrt_pos.2 hspos
  have ht' := Real.sqrt_pos.2 (h hspos)
  have hlog := Real.log_le_sub_one_of_pos (div_pos ht' hs')
  rw [Real.log_div ht'.ne' hs'.ne', Real.log_sqrt ht, Real.log_sqrt hs] at hlog
  have hr : s * (Real.sqrt t / Real.sqrt s) = Real.sqrt s * Real.sqrt t := calc
    _ = (Real.sqrt s)^2 * (Real.sqrt t / Real.sqrt s) := by rw [Real.sq_sqrt hs]
    _ = _ := by field_simp
  have hmul := mul_le_mul_of_nonneg_left hlog hs
  rw [mul_sub s _ 1, hr, mul_one] at hmul
  nlinarith only [hmul, Real.sq_sqrt hs, Real.sq_sqrt ht]

/-- Finite KL dominates the (unnormalized) squared Hellinger distance. -/
theorem hellingerSq_le_kl (p q : Law α) (hsupp : ∀ a, 0 < p a → 0 < q a) :
    ∑ a, (Real.sqrt (p a) - Real.sqrt (q a))^2 ≤ p.kl q := calc
  _ ≤ ∑ a, (p a * (Real.log (p a) - Real.log (q a)) - p a + q a) :=
    sum_le_sum fun a _ => hellinger_atom (p.nonneg a) (q.nonneg a) (hsupp a)
  _ = _ := by simp only [sum_add_distrib, sum_sub_distrib, sum_mass, sub_add_cancel, kl_eq_sum]

theorem kl_nonneg (p q : Law α) (hsupp : ∀ a, 0 < p a → 0 < q a) : 0 ≤ p.kl q :=
  (sum_nonneg fun _ _ => sq_nonneg _).trans (p.hellingerSq_le_kl q hsupp)

theorem I_nonneg (p : Law α) (X : α → γ) (J : α → β) : 0 ≤ p.I X J := by
  rw [I_eq_expect_kl]
  exact sum_nonneg fun j _ => mul_nonneg ((p.map J).nonneg j)
    (((p.cond J j).map X).kl_nonneg (p.map X) (p.map_cond_support J X j))

/-- Subadditivity of finite Shannon entropy. -/
theorem H_pair_le (p : Law α) (J : α → β) (X : α → γ) :
    p.H (fun a => (J a, X a)) ≤ p.H J + p.H X := by
  linarith only [p.I_eq_entropies X J, p.I_nonneg X J]

/-- A bounded test sees at most the square root of KL. Centering the test at
`1/2` makes the Cauchy–Schwarz estimate independent of the alphabet size. -/
theorem sq_expect_sub_le_kl (p q : Law α) (hsupp : ∀ a, 0 < p a → 0 < q a)
    (r : α → ℝ) (hr : ∀ a, r a ∈ Set.Icc (0 : ℝ) 1) :
    (p.expect r - q.expect r)^2 ≤ p.kl q := by
  let f (a : α) := Real.sqrt (p a) - Real.sqrt (q a)
  let g (a : α) := (Real.sqrt (p a) + Real.sqrt (q a)) * (r a - 1/2)
  have term (a : α) : f a * g a = (p a * r a - q a * r a) - (p a - q a)/2 := calc
    _ = ((Real.sqrt (p a))^2 - (Real.sqrt (q a))^2) * (r a - 1/2) := by dsimp [f, g]; ring
    _ = _ := by rw [Real.sq_sqrt (p.nonneg a), Real.sq_sqrt (q.nonneg a)]; ring
  have hdiff : p.expect r - q.expect r = ∑ a, f a * g a := by
    simp only [term, sum_sub_distrib, ← sum_div, sum_mass, sub_self, zero_div, sub_zero, expect]
  have bound (a : α) : (g a)^2 ≤ (p a + q a)/2 := by
    have ht : (r a - 1/2)^2 ≤ (1 : ℝ)/4 := by
      nlinarith only [mul_nonneg (hr a).1 (sub_nonneg.mpr (hr a).2)]
    have hs : (Real.sqrt (p a) + Real.sqrt (q a))^2 ≤ 2 * (p a + q a) := by
      nlinarith only [Real.sq_sqrt (p.nonneg a), Real.sq_sqrt (q.nonneg a), sq_nonneg (f a)]
    dsimp only [g]; rw [mul_pow]
    linarith only [mul_le_mul_of_nonneg_left ht (sq_nonneg (Real.sqrt (p a) + Real.sqrt (q a))), hs]
  have hnorm : ∑ a, (g a)^2 ≤ 1 := calc
    _ ≤ ∑ a, (p a + q a)/2 := sum_le_sum fun a _ => bound a
    _ = _ := by rw [← sum_div, sum_add_distrib, sum_mass, sum_mass]; norm_num
  rw [hdiff]
  calc
    _ ≤ (∑ a, (f a)^2) * ∑ a, (g a)^2 := sum_mul_sq_le_sq_mul_sq univ f g
    _ ≤ (∑ a, (f a)^2) * 1 := mul_le_mul_of_nonneg_left hnorm (sum_nonneg fun _ _ => sq_nonneg _)
    _ = ∑ a, (f a)^2 := mul_one _
    _ ≤ _ := p.hellingerSq_le_kl q hsupp

/-- The expected value of a label test in one component. -/
def condMean (p : Law α) (X : α → γ) (J : α → β) (r : γ → ℝ) (j : β) : ℝ :=
  ((p.cond J j).map X).expect r

theorem condMean_eq (p : Law α) (X : α → γ) (J : α → β) (r : γ → ℝ) (j : β) :
    p.condMean X J r j = (p.cond J j).expect (fun a => r (X a)) :=
  (p.cond J j).expect_map X r

/-- Mutual information dominates the variance, across components, of a bounded test mean. -/
theorem condMean_variance_le_I (p : Law α) (X : α → γ) (J : α → β)
    (r : γ → ℝ) (hr : ∀ x, r x ∈ Set.Icc (0 : ℝ) 1) :
    (p.map J).expect (fun j => (p.condMean X J r j - (p.map X).expect r)^2) ≤ p.I X J := by
  rw [I_eq_expect_kl]
  apply sum_le_sum; intro j _
  exact mul_le_mul_of_nonneg_left
    (((p.cond J j).map X).sq_expect_sub_le_kl (p.map X) (p.map_cond_support J X j) r hr)
    ((p.map J).nonneg j)

private theorem two_terms_le_expect (p : Law α) (g : α → ℝ) (h : ∀ i, 0 ≤ g i)
    {j k : α} (hjk : j ≠ k) : p j * g j + p k * g k ≤ p.expect g := calc
  _ = ∑ i ∈ ({j, k} : Finset α), p i * g i := by simp [hjk]
  _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => mul_nonneg (p.nonneg i) (h i)

/-- Two separated conditional means certify a quantitative information leak. -/
theorem I_ge_of_test_gap (p : Law α) (X : α → γ) (J : α → β)
    (r : γ → ℝ) (hr : ∀ x, r x ∈ Set.Icc (0 : ℝ) 1) {j k : β} {u c : ℝ}
    (hu : 0 ≤ u) (hc : 0 < c) (hj : u ≤ p.map J j) (hk : u ≤ p.map J k)
    (hgap : c ≤ |p.condMean X J r j - p.condMean X J r k|) :
    u * c^2 / 2 ≤ p.I X J := by
  let m := p.condMean X J r
  let μ := (p.map X).expect r
  change c ≤ |m j - m k| at hgap
  have hjk : j ≠ k := by
    rintro rfl; simp only [sub_self, abs_zero] at hgap; exact hc.not_ge hgap
  have hg : c^2 ≤ (m j - m k)^2 := by simpa only [sq_abs] using (sq_le_sq₀ hc.le (abs_nonneg _)).2 hgap
  have hs : c^2 / 2 ≤ (m j - μ)^2 + (m k - μ)^2 := by
    nlinarith only [hg, sq_nonneg (m j + m k - 2*μ)]
  calc
    u * c^2 / 2 = u * (c^2 / 2) := by ring
    _ ≤ u * ((m j - μ)^2 + (m k - μ)^2) := mul_le_mul_of_nonneg_left hs hu
    _ = u * (m j - μ)^2 + u * (m k - μ)^2 := mul_add ..
    _ ≤ p.map J j * (m j - μ)^2 + p.map J k * (m k - μ)^2 :=
      add_le_add (mul_le_mul_of_nonneg_right hj (sq_nonneg _)) (mul_le_mul_of_nonneg_right hk (sq_nonneg _))
    _ ≤ (p.map J).expect (fun i => (m i - μ)^2) :=
      (p.map J).two_terms_le_expect (fun i => (m i - μ)^2) (fun _ => sq_nonneg _) hjk
    _ ≤ _ := p.condMean_variance_le_I X J r hr

section FourLabels
variable {A₁ A₂ A₃ A₄ : Type*} [Fintype A₁] [Fintype A₂] [Fintype A₃] [Fintype A₄]

/-- In a four-label event system each pair of labels identifies the event. -/
structure PairwiseInjective (X₁ : α → A₁) (X₂ : α → A₂) (X₃ : α → A₃) (X₄ : α → A₄) : Prop where
  inj12 : Function.Injective (fun a => (X₁ a, X₂ a))
  inj13 : Function.Injective (fun a => (X₁ a, X₃ a))
  inj14 : Function.Injective (fun a => (X₁ a, X₄ a))
  inj23 : Function.Injective (fun a => (X₂ a, X₃ a))
  inj24 : Function.Injective (fun a => (X₂ a, X₄ a))
  inj34 : Function.Injective (fun a => (X₃ a, X₄ a))

/-- The four-label deficit: half the sum of label entropies minus event entropy. -/
def F (p : Law α) (X₁ : α → A₁) (X₂ : α → A₂) (X₃ : α → A₃) (X₄ : α → A₄) : ℝ :=
  (p.H X₁ + p.H X₂ + p.H X₃ + p.H X₄) / 2 - p.entropy

/-- The drop from the parent deficit to the probability-weighted child deficits. -/
def splitLoss (p : Law α) (J : α → β)
    (X₁ : α → A₁) (X₂ : α → A₂) (X₃ : α → A₃) (X₄ : α → A₄) : ℝ :=
  p.F X₁ X₂ X₃ X₄ - (p.map J).expect (fun j => (p.cond J j).F X₁ X₂ X₃ X₄)

variable {X₁ : α → A₁} {X₂ : α → A₂} {X₃ : α → A₃} {X₄ : α → A₄} {J : α → β}

/-- In fact only two complementary pairs need to identify the event. -/
theorem F_nonneg_of_pairs (p : Law α) (h₁₂ : Function.Injective (fun a => (X₁ a, X₂ a)))
    (h₃₄ : Function.Injective (fun a => (X₃ a, X₄ a))) : 0 ≤ p.F X₁ X₂ X₃ X₄ := by
  have h₁ := p.H_pair_le X₁ X₂
  have h₂ := p.H_pair_le X₃ X₄
  rw [p.H_of_injective h₁₂] at h₁
  rw [p.H_of_injective h₃₄] at h₂
  unfold F; linarith only [h₁, h₂]

theorem F_nonneg (p : Law α) (h : PairwiseInjective X₁ X₂ X₃ X₄) : 0 ≤ p.F X₁ X₂ X₃ X₄ :=
  p.F_nonneg_of_pairs h.inj12 h.inj34

/-- If labels 3 and 4 each identify the component on their own, the entire
loss consists of the two leakages from labels 1 and 2. No injectivity is needed here. -/
theorem splitLoss_eq (p : Law α) (h₃ : Determines X₃ J) (h₄ : Determines X₄ J) :
    p.splitLoss J X₁ X₂ X₃ X₄ = (p.I X₁ J + p.I X₂ J) / 2 := by
  have h₀ := p.I_of_determines (X := id) (J := J) (fun _ _ he => congrArg J he)
  have h₃' := p.I_of_determines h₃
  have h₄' := p.I_of_determines h₄
  simp only [I, H_id] at h₀ h₃' h₄'
  simp only [splitLoss, F, expect_sub, expect_div, expect_add, I]
  linarith only [h₀, h₃', h₄']

theorem splitLoss_nonneg (p : Law α) (h₃ : Determines X₃ J) (h₄ : Determines X₄ J) :
    0 ≤ p.splitLoss J X₁ X₂ X₃ X₄ := by
  rw [p.splitLoss_eq h₃ h₄]; linarith only [p.I_nonneg X₁ J, p.I_nonneg X₂ J]

/-- Quantitative splitting, using a real test with values in `[0,1]`. -/
theorem splitLoss_ge_of_test_gap (p : Law α) (h₃ : Determines X₃ J) (h₄ : Determines X₄ J)
    (r : A₁ → ℝ) (hr : ∀ x, r x ∈ Set.Icc (0 : ℝ) 1) {j k : β} {u c : ℝ}
    (hu : 0 ≤ u) (hc : 0 < c) (hj : u ≤ p.map J j) (hk : u ≤ p.map J k)
    (hgap : c ≤ |p.condMean X₁ J r j - p.condMean X₁ J r k|) :
    u * c^2 / 4 ≤ p.splitLoss J X₁ X₂ X₃ X₄ := by
  rw [p.splitLoss_eq h₃ h₄]
  linarith only [p.I_ge_of_test_gap X₁ J r hr hu hc hj hk hgap, p.I_nonneg X₂ J]

/-- Positive dimension-free bound, with a subtype-valued rank test. -/
theorem splitLoss_quantitative (p : Law α) (h₃ : Determines X₃ J) (h₄ : Determines X₄ J)
    (r : A₁ → Set.Icc (0 : ℝ) 1) {j k : β} {u c : ℝ} (hu : 0 < u) (hc : 0 < c)
    (hj : u ≤ p.map J j) (hk : u ≤ p.map J k)
    (hgap : c ≤ |p.condMean X₁ J (fun x => (r x : ℝ)) j - p.condMean X₁ J (fun x => (r x : ℝ)) k|) :
    0 < u * c^2 / 4 ∧ u * c^2 / 4 ≤ p.splitLoss J X₁ X₂ X₃ X₄ :=
  ⟨by positivity, p.splitLoss_ge_of_test_gap h₃ h₄ _ (fun x => (r x).property) hu.le hc hj hk hgap⟩

end FourLabels

end Law
end
end Erdos101.EntropySplit
