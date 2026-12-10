import Submission.ReservoirFinite

/-!
# Finite uniform colouring and the pairwise-independent second moment

These are finite real sums. The second-moment lemma only assumes independence
within a single pair's disjoint candidate interiors. It assumes no independence
between different endpoint pairs.
-/
noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Erdos571.SplitApex.Rich
open Finset

variable {Ω I V C L : Type*}

def average [Fintype Ω] (f : Ω → ℝ) : ℝ := (∑ x, f x) / Fintype.card Ω

def indicator (p : Prop) : ℝ := if p then 1 else 0

@[simp] theorem indicator_true : indicator True = 1 := by simp [indicator]
@[simp] theorem indicator_false : indicator False = 0 := by simp [indicator]
theorem indicator_nonneg (p : Prop) : 0 ≤ indicator p := by unfold indicator; split_ifs <;> norm_num
theorem indicator_le_one (p : Prop) : indicator p ≤ 1 := by unfold indicator; split_ifs <;> norm_num
@[simp] theorem indicator_mul (p q : Prop) : indicator p * indicator q = indicator (p ∧ q) := by
  by_cases hp : p <;> by_cases hq : q <;> simp [indicator,hp,hq]
@[simp] theorem indicator_sq (p : Prop) : indicator p ^ 2 = indicator p := by
  unfold indicator; split_ifs <;> norm_num

theorem average_mono [Fintype Ω] {f g : Ω → ℝ} (h : ∀ x, f x ≤ g x) :
    average f ≤ average g := by
  exact div_le_div_of_nonneg_right (sum_le_sum (fun x _ => h x)) (Nat.cast_nonneg _)

theorem average_nonneg [Fintype Ω] {f : Ω → ℝ} (h : ∀ x, 0 ≤ f x) :
    0 ≤ average f := div_nonneg (sum_nonneg (fun x _ => h x)) (Nat.cast_nonneg _)

@[simp] theorem average_const [Fintype Ω] [Nonempty Ω] (c : ℝ) :
    average (fun _ : Ω => c) = c := by
  have hn : (Fintype.card Ω : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [average,hn]

@[simp] theorem average_add [Fintype Ω] (f g : Ω → ℝ) :
    average (fun x => f x + g x) = average f + average g := by
  simp [average,sum_add_distrib,add_div]
@[simp] theorem average_sub [Fintype Ω] (f g : Ω → ℝ) :
    average (fun x => f x - g x) = average f - average g := by
  simp [average,sum_sub_distrib,sub_div]
@[simp] theorem average_mul_left [Fintype Ω] (c : ℝ) (f : Ω → ℝ) :
    average (fun x => c * f x) = c * average f := by
  simp [average,←mul_sum,mul_div_assoc]
@[simp] theorem average_mul_right [Fintype Ω] (f : Ω → ℝ) (c : ℝ) :
    average (fun x => f x * c) = average f * c := by
  simp only [mul_comm _ c,average_mul_left]
@[simp] theorem average_sum [Fintype Ω] (s : Finset I) (f : I → Ω → ℝ) :
    average (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, average (f i) := by
  simp only [average]
  rw [sum_comm]
  simp only [sum_div]

theorem exists_ge_average [Fintype Ω] [Nonempty Ω] (f : Ω → ℝ) :
    ∃ x, average f ≤ f x := Reservoir.exists_ge_average f

/-- Arbitrary finite palettes, with every physical coordinate represented once. -/
def colourExtensionEquiv (s : Set V) (c : s → C) :
    {χ : V → C // ∀ v : s, χ v = c v} ≃ ({v : V // v ∉ s} → C) where
  toFun χ v := χ.val v
  invFun f := ⟨fun v => if h : v ∈ s then c ⟨v,h⟩ else f ⟨v,h⟩,fun v => by simp⟩
  left_inv χ := by
    apply Subtype.ext
    funext v
    by_cases h : v ∈ s
    · simpa [h] using (χ.property ⟨v,h⟩).symm
    · simp [h]
  right_inv f := by funext v; simp [v.property]

theorem card_colour_extensions [Fintype V] [Fintype C] (s : Set V) (c : s → C)
    [Fintype {χ : V → C // ∀ v : s, χ v = c v}] :
    Fintype.card {χ : V → C // ∀ v : s, χ v = c v} =
      Fintype.card C ^ (Fintype.card V - Fintype.card s) := by
  rw [Fintype.card_congr (colourExtensionEquiv s c),Fintype.card_fun]
  simp [Fintype.card_subtype_compl]

/-- Exact uniform counting of an injectively prescribed list of colours. -/
theorem average_colour_indicator [Fintype V] [Fintype L] [Fintype C] [Nonempty C]
    (f : L → V) (hf : Function.Injective f) (c : L → C) :
    average (fun χ : V → C => indicator (∀ i, χ (f i) = c i)) =
      (Fintype.card C : ℝ)⁻¹ ^ Fintype.card L := by
  let e : L ≃ Set.range f := Equiv.ofInjective f hf
  let c' : Set.range f → C := fun v => c (e.symm v)
  have hpred (χ : V → C) : (∀ i, χ (f i) = c i) ↔
      ∀ v : Set.range f, χ v = c' v := by
    constructor
    · intro h v
      obtain ⟨i,rfl⟩ := e.surjective v
      simpa [e,c'] using h i
    · intro h i
      simpa [e,c'] using h (e i)
  have hc : ∀ [Fintype (Set.range f)], Fintype.card (Set.range f) = Fintype.card L := by
    intro _; exact (Fintype.card_congr e).symm
  have hle := Fintype.card_le_of_injective f hf
  unfold average indicator
  simp_rw [hpred]
  rw [sum_boole,←Fintype.card_subtype,card_colour_extensions (Set.range f) c',@hc,
    Fintype.card_fun]
  simp only [Nat.cast_pow]
  have hp : (Fintype.card C : ℝ)^Fintype.card V =
      (Fintype.card C : ℝ)^(Fintype.card V-Fintype.card L) *
        (Fintype.card C : ℝ)^Fintype.card L := by
    rw [←pow_add,Nat.sub_add_cancel hle]
  have hC : (Fintype.card C : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [hp]
  field_simp
  rw [←mul_pow]
  simp [hC]

/-- Variance of a sum of pairwise independent Bernoulli tests.
The endpoint-conditioning event is represented by the multiplier `e`.
Its total mass is `a`; all formulas remain unnormalized until the end. -/
theorem bernoulli_variance [Fintype Ω] [Fintype I]
    (e : Ω → Prop) (test : I → Ω → Prop) (a p : ℝ)
    (he : average (fun x => indicator (e x)) = a)
    (hfirst : ∀ i, average (fun x => indicator (e x) * indicator (test i x)) = a*p)
    (hsecond : ∀ i k, i ≠ k →
      average (fun x => indicator (e x) *
        (indicator (test i x)*indicator (test k x))) = a*p^2) :
    average (fun x => indicator (e x) *
      ((∑ i, indicator (test i x)) - Fintype.card I*p)^2) =
      a * (Fintype.card I*p*(1-p)) := by
  let Y (i : I) (x : Ω) := indicator (test i x)-p
  have hdiag (i : I) : average (fun x => indicator (e x)*(Y i x*Y i x)) = a*p*(1-p) := by
    have heq (x : Ω) : indicator (e x)*(Y i x*Y i x) =
        indicator (e x)*indicator (test i x) -
          2*p*(indicator (e x)*indicator (test i x)) +
          p^2*indicator (e x) := by
      dsimp [Y]
      calc
        _ = indicator (e x)*((indicator (test i x))^2 -
          2*p*indicator (test i x)+p^2) := by ring
        _ = _ := by rw [indicator_sq]; ring
    simp_rw [heq]
    rw [average_add,average_sub,average_mul_left,average_mul_left,hfirst,he]
    ring
  have hoff (i k : I) (hik : i ≠ k) :
      average (fun x => indicator (e x)*(Y i x*Y k x)) = 0 := by
    have heq (x : Ω) : indicator (e x)*(Y i x*Y k x) =
        indicator (e x)*(indicator (test i x)*indicator (test k x)) -
          p*(indicator (e x)*indicator (test i x)) -
          p*(indicator (e x)*indicator (test k x)) + p^2*indicator (e x) := by
      dsimp [Y]; ring
    simp_rw [heq]
    rw [average_add,average_sub,average_sub,average_mul_left,average_mul_left,
      average_mul_left,hfirst,hfirst,hsecond _ _ hik,he]
    ring
  have hs (x : Ω) : (∑ i, indicator (test i x))-Fintype.card I*p = ∑ i, Y i x := by
    simp [Y,sum_sub_distrib]
  simp_rw [hs,pow_two,sum_mul,mul_sum]
  rw [average_sum]
  simp_rw [average_sum]
  have hrow (i : I) : (∑ k, average (fun x => indicator (e x)*(Y i x*Y k x))) =
      a*p*(1-p) := by
    rw [sum_eq_single i]
    · exact hdiag i
    · intro k _ hki
      exact hoff i k hki.symm
    · simp
  simp_rw [hrow]
  simp only [sum_const,card_univ,nsmul_eq_mul]
  ring

/-- Finite conditional Chebyshev: if the mean is at least `4Q`, at least
half of the endpoint event has `Q` successful tests. -/
theorem bernoulli_many_successes [Fintype Ω] [Fintype I]
    (e : Ω → Prop) (test : I → Ω → Prop) (a p Q : ℝ)
    (ha : 0 ≤ a) (hp : 0 ≤ p) (hQ : 1 ≤ Q)
    (hmean : 4*Q ≤ Fintype.card I*p)
    (he : average (fun x => indicator (e x)) = a)
    (hfirst : ∀ i, average (fun x => indicator (e x)*indicator (test i x)) = a*p)
    (hsecond : ∀ i k, i ≠ k → average (fun x => indicator (e x)*
        (indicator (test i x)*indicator (test k x))) = a*p^2) :
    a/2 ≤ average (fun x => indicator (e x ∧ Q ≤ ∑ i, indicator (test i x))) := by
  let μ : ℝ := Fintype.card I*p
  let S (x : Ω) : ℝ := ∑ i, indicator (test i x)
  let bad (x : Ω) : Prop := e x ∧ S x < Q
  have hμ : 4*Q ≤ μ := hmean
  have hvar := bernoulli_variance e test a p he hfirst hsecond
  change average (fun x => indicator (e x)*(S x-μ)^2) = a*(μ*(1-p)) at hvar
  have hpoint (x : Ω) : indicator (bad x)*(μ-Q)^2 ≤ indicator (e x)*(S x-μ)^2 := by
    by_cases hb : bad x
    · have hex := hb.1
      have hS := hb.2
      simp only [indicator,if_pos hb,if_pos hex,one_mul]
      nlinarith [sq_nonneg (S x-Q)]
    · simp only [indicator,if_neg hb,zero_mul]
      exact mul_nonneg (indicator_nonneg (e x)) (sq_nonneg _)
  have hbound : average (fun x => indicator (bad x))*(μ-Q)^2 ≤ a*μ := by
    have hh := average_mono hpoint
    rw [average_mul_right,hvar] at hh
    have hμ0 : 0 ≤ μ := by linarith
    exact hh.trans (by nlinarith [mul_nonneg (mul_nonneg ha hμ0) hp])
  have hsq : 2*μ ≤ (μ-Q)^2 := by
    have h1 : μ-Q ≥ 3*μ/4 := by linarith
    have h2 : 4 ≤ μ := by linarith
    nlinarith [sq_nonneg (μ-4),sq_nonneg (μ-Q-3*μ/4)]
  have hb0 := average_nonneg (fun x => indicator_nonneg (bad x))
  have hb : average (fun x => indicator (bad x)) ≤ a/2 := by
    have hm0 : 0 < μ := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hsq hb0]
  have hsplit (x : Ω) : indicator (e x) = indicator (bad x) +
      indicator (e x ∧ Q ≤ S x) := by
    dsimp [bad,indicator]
    split_ifs <;> simp_all <;> linarith
  have htotal : a = average (fun x => indicator (bad x)) +
      average (fun x => indicator (e x ∧ Q ≤ S x)) := by
    rw [←he]
    simp_rw [hsplit]
    rw [average_add]
  change a/2 ≤ average (fun x => indicator (e x ∧ Q ≤ S x))
  linarith

end Erdos571.SplitApex.Rich
