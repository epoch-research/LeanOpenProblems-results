import Submission.BlockEntropyReflection

/-!
# Bounded profiles via conditional Bernoulli marks

The reference is marked by a Bernoulli variable with conditional mean `f`.
The witness puts its mark at success. Its entropy is exactly
`KL(Q || P) - E_Q log f`, so the event entropy inequality proves the profile
inequality. In particular an unmarked tilted law is never treated as being
supported on a probability-one success event.
-/

noncomputable section
open scoped Classical

namespace Erdos571.BlockEntropy
open Finset

variable {A B X : Type*} [Fintype A] [Fintype B] [Fintype X]

namespace Law

/-- An actual conditional Bernoulli mark, not an independence assertion about
any original output coordinates. -/
def mark (p : Law A) (f : A → ℝ) (hf : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1) : Law (A × Bool) where
  mass z := p z.1 * if z.2 then f z.1 else 1 - f z.1
  nonneg z := mul_nonneg (p.nonneg _) (by split_ifs; exact hf _; exact sub_nonneg.mpr (hf1 _))
  total := by
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, Bool.false_eq_true, if_false, if_true]
    convert p.total using 1
    apply Finset.sum_congr rfl
    intro x _
    ring

@[simp] theorem mark_apply (p : Law A) (f : A → ℝ) (hf : ∀ x, 0 ≤ f x)
    (hf1 : ∀ x, f x ≤ 1) (z : A × Bool) :
    p.mark f hf hf1 z = p z.1 * if z.2 then f z.1 else 1 - f z.1 := rfl

/-- The probability of success is the unmarked profile expectation. -/
theorem prob_mark (p : Law A) (f : A → ℝ) (hf : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1) :
    (p.mark f hf hf1).prob (fun z => z.2 = true) = p.expect f := by
  simp [prob, expect, mark, Fintype.sum_prod_type, Fintype.sum_bool]

@[simp] theorem map_mark (p : Law A) (f : A → ℝ) (hf : ∀ x, 0 ≤ f x)
    (hf1 : ∀ x, f x ≤ 1) : (p.mark f hf hf1).map Prod.fst = p := by
  ext x
  simp [map, mark, Fintype.sum_prod_type, Fintype.sum_bool, mul_sub]

/-- Put the auxiliary mark at success. -/
def success (q : Law A) : Law (A × Bool) := q.mark (fun _ => 1) (by simp) (by simp)

@[simp] theorem success_apply_true (q : Law A) (x : A) : q.success (x,true) = q x := by
  simp [success, mark]

@[simp] theorem success_apply_false (q : Law A) (x : A) : q.success (x,false) = 0 := by
  simp [success, mark]

theorem success_supported (q : Law A) (z : A × Bool) (hz : 0 < q.success z) : z.2 = true := by
  rcases z with ⟨x, b⟩
  cases b <;> simp_all

end Law

/-- A reference law, a bounded profile, and an absolutely continuous witness
which only uses positive-profile assignments. The witness is constructed by
`tilted` or `glue`, rather than a postulated upper estimate. -/
structure Profile (A : Type*) [Fintype A] where
  ref : Law A
  wit : Law A
  value : A → ℝ
  nonneg : ∀ x, 0 ≤ value x
  le_one : ∀ x, value x ≤ 1
  ac : Law.AC wit ref
  support : ∀ x, 0 < wit x → 0 < value x

namespace Profile
open Law

/-- Information cost after marking success. -/
def cost (c : Profile A) : ℝ := kl c.wit c.ref - c.wit.expect (fun x => Real.log (c.value x))

/-- The ordinary profile expectation. -/
def mean (c : Profile A) : ℝ := c.ref.expect c.value

theorem success_ac (c : Profile A) : AC c.wit.success (c.ref.mark c.value c.nonneg c.le_one) := by
  rintro ⟨x, b⟩ hx
  cases b with
  | false => exact c.wit.success_apply_false x
  | true =>
    rw [success_apply_true]
    by_contra hn
    have hw : 0 < c.wit x := lt_of_le_of_ne (c.wit.nonneg x) (Ne.symm hn)
    have hp := c.ac.pos hw
    have hf := c.support x hw
    have hz : 0 < c.ref.mark c.value c.nonneg c.le_one (x,true) := by
      simpa [mark] using mul_pos hp hf
    exact (ne_of_gt hz) hx

/-- Exact marked-witness entropy. -/
theorem kl_success (c : Profile A) :
    kl c.wit.success (c.ref.mark c.value c.nonneg c.le_one) = c.cost := by
  unfold cost kl Law.expect
  rw [Fintype.sum_prod_type, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro x _
  simp only [Fintype.sum_bool, success_apply_true, success_apply_false, zero_mul,
    add_zero, zero_add]
  by_cases hw : c.wit x = 0
  · simp [hw]
  · have hpos : 0 < c.wit x := lt_of_le_of_ne (c.wit.nonneg x) (Ne.symm hw)
    have hp := c.ac.pos hpos
    have hf := c.support x hpos
    simp only [mark_apply, if_true, Real.log_mul (ne_of_gt hp) (ne_of_gt hf)]
    ring

/-- Bounded-profile lower bound, proved by a Bernoulli success event. -/
theorem exp_neg_cost_le_mean (c : Profile A) : Real.exp (-c.cost) ≤ c.mean := by
  have h := exp_neg_kl_le_prob c.success_ac (fun z => z.2 = true) c.wit.success_supported
  rwa [c.kl_success, prob_mark] at h

/-- The exact cost of tilting by a bounded profile. -/
def tilted (p : Law A) (f : A → ℝ) (hf : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1)
    (hδ : 0 < p.expect f) : Profile A where
  ref := p
  wit := p.tilt f hf hδ
  value := f
  nonneg := hf
  le_one := hf1
  ac := p.tilt_ac f hf hδ
  support x hx := by
    by_contra hn
    have hz : f x = 0 := le_antisymm (le_of_not_gt hn) (hf x)
    simp [tilt, hz] at hx

theorem cost_tilted (p : Law A) (f : A → ℝ) (hf : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1)
    (hδ : 0 < p.expect f) : (tilted p f hf hf1 hδ).cost = -Real.log (p.expect f) := by
  let c := tilted p f hf hf1 hδ
  calc
    c.cost = c.wit.expect (fun _ => -Real.log (p.expect f)) := by
      unfold cost kl Law.expect
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro x _
      by_cases hx : c.wit x = 0
      · simp [hx]
      · have hpos : 0 < c.wit x := lt_of_le_of_ne (c.wit.nonneg x) (Ne.symm hx)
        have hp := c.ac.pos hpos
        have hfpos := c.support x hpos
        change 0 < p x at hp
        change 0 < f x at hfpos
        have he : Real.log (c.wit x) = Real.log (p x) + Real.log (f x) -
            Real.log (p.expect f) := by
          change Real.log (p x * f x / p.expect f) = _
          rw [Real.log_div (ne_of_gt (mul_pos hp hfpos)) (ne_of_gt hδ),
            Real.log_mul (ne_of_gt hp) (ne_of_gt hfpos)]
        rw [he]
        change c.wit x * (Real.log (p x) + Real.log (f x) - Real.log (p.expect f) -
          Real.log (p x)) - c.wit x * Real.log (f x) = c.wit x * (-Real.log (p.expect f))
        ring
    _ = _ := c.wit.expect_const _

/-- An unmarked piece (for example, a bridge or unused branch). -/
def unmarked (p q : Law A) (h : AC q p) : Profile A where
  ref := p
  wit := q
  value := fun _ => 1
  nonneg := by simp
  le_one := by simp
  ac := h
  support := by simp

@[simp] theorem cost_unmarked (p q : Law A) (h : AC q p) :
    (unmarked p q h).cost = kl q p := by simp [cost, unmarked, Law.expect]

/-- Glue profiles, multiplying their values on the product space. -/
def glue (c : Profile A) (d : Profile B) (f : A → X) (g : B → X)
    (hp : c.ref.map f = d.ref.map g) (hq : c.wit.map f = d.wit.map g) : Profile (A × B) where
  ref := c.ref.glue d.ref f g hp
  wit := c.wit.glue d.wit f g hq
  value z := c.value z.1 * d.value z.2
  nonneg z := mul_nonneg (c.nonneg _) (d.nonneg _)
  le_one z := mul_le_one₀ (c.le_one _) (d.nonneg _) (d.le_one _)
  ac := c.ac.glue d.ac f g hp hq
  support z hz := by
    obtain ⟨hc, hd, _⟩ := (glue_pos_iff c.wit d.wit f g hq z).mp hz
    exact mul_pos (c.support _ hc) (d.support _ hd)

/-- Profile costs add, subtracting the shared marginal information. -/
theorem cost_glue (c : Profile A) (d : Profile B) (f : A → X) (g : B → X)
    (hp : c.ref.map f = d.ref.map g) (hq : c.wit.map f = d.wit.map g) :
    (c.glue d f g hp hq).cost = c.cost + d.cost - kl (c.wit.map f) (c.ref.map f) := by
  have hlog : (c.glue d f g hp hq).wit.expect
      (fun z => Real.log ((c.glue d f g hp hq).value z)) =
        c.wit.expect (fun x => Real.log (c.value x)) + d.wit.expect (fun y => Real.log (d.value y)) := by
    let Q := c.wit.glue d.wit f g hq
    calc
      _ = Q.expect (fun z => Real.log (c.value z.1)) + Q.expect (fun z => Real.log (d.value z.2)) := by
        unfold Law.expect
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro z _
        change Q z * Real.log (c.value z.1 * d.value z.2) = _
        by_cases hz : Q z = 0
        · simp [hz]
        · have hpos : 0 < Q z := lt_of_le_of_ne (Q.nonneg z) (Ne.symm hz)
          obtain ⟨hc, hd, _⟩ := (glue_pos_iff c.wit d.wit f g hq z).mp hpos
          rw [Real.log_mul (ne_of_gt (c.support _ hc)) (ne_of_gt (d.support _ hd))]
          ring
      _ = _ := by
        dsimp only [Q]
        rw [expect_glue_fst c.wit d.wit f g hq (fun x => Real.log (c.value x)),
          expect_glue_snd c.wit d.wit f g hq (fun y => Real.log (d.value y))]
  unfold cost
  rw [hlog]
  change kl (c.wit.glue d.wit f g hq) (c.ref.glue d.ref f g hp) - _ = _
  rw [kl_glue c.ac d.ac]
  ring

theorem power_le_mean (c : Profile A) {δ : ℝ} (hδ : 0 < δ) (m : ℕ)
    (hc : c.cost ≤ -(m : ℝ) * Real.log δ) : δ^m ≤ c.mean := by
  calc
    δ^m = Real.exp ((m : ℝ) * Real.log δ) := by rw [Real.exp_nat_mul, Real.exp_log hδ]
    _ ≤ Real.exp (-c.cost) := Real.exp_le_exp.mpr (by linarith)
    _ ≤ c.mean := c.exp_neg_cost_le_mean

end Profile
end Erdos571.BlockEntropy
