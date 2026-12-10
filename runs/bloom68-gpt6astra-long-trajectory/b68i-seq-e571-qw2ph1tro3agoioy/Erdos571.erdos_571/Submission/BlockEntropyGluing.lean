import Submission.BlockEntropyFinite

/-!
# Conditional gluing of finite laws

`glue` is an actual probability law on a product space: incompatible pairs have
zero mass, compatible pairs have mass `p(x) q(y) / μ(overlap)`. Both marginals,
support preservation, and the exact subtraction of overlap entropy are proved.
Zero-mass overlaps need no arbitrary conditional-law choices.
-/

noncomputable section
open scoped Classical

namespace Erdos571.BlockEntropy.Law
open Finset

variable {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]

/-- Unnormalized expression for the conditional product along an overlap. -/
def glueWeight (p : Law A) (q : Law B) (f : A → C) (g : B → C) (z : A × B) : ℝ :=
  if f z.1 = g z.2 then p z.1 * q z.2 / p.map f (f z.1) else 0

theorem glueWeight_nonneg (p : Law A) (q : Law B) (f : A → C) (g : B → C) (z : A × B) :
    0 ≤ glueWeight p q f g z := by
  unfold glueWeight
  split_ifs
  · exact div_nonneg (mul_nonneg (p.nonneg _) (q.nonneg _)) ((p.map f).nonneg _)
  · rfl

theorem sum_glueWeight_right (p : Law A) (q : Law B) (f : A → C) (g : B → C)
    (h : p.map f = q.map g) (x : A) : ∑ y, glueWeight p q f g (x,y) = p x := by
  calc
    _ = (p x / p.map f (f x)) * ∑ y, if g y = f x then q y else 0 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y _
      by_cases he : f x = g y
      · simp only [glueWeight, if_pos he, if_pos he.symm]
        ring
      · simp [glueWeight, he, Ne.symm he]
    _ = (p x / p.map f (f x)) * p.map f (f x) := by rw [← map_apply, ← h]
    _ = p x := by
      by_cases hx : p x = 0
      · simp [hx]
      · have hm := p.map_pos f (lt_of_le_of_ne (p.nonneg x) (Ne.symm hx))
        exact div_mul_cancel₀ _ (ne_of_gt hm)

theorem sum_glueWeight_left (p : Law A) (q : Law B) (f : A → C) (g : B → C)
    (h : p.map f = q.map g) (y : B) : ∑ x, glueWeight p q f g (x,y) = q y := by
  calc
    _ = (q y / p.map f (g y)) * ∑ x, if f x = g y then p x else 0 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      by_cases he : f x = g y
      · simp only [glueWeight, he, if_true]
        ring
      · simp [glueWeight, he]
    _ = (q y / p.map f (g y)) * p.map f (g y) := rfl
    _ = q y := by
      by_cases hy : q y = 0
      · simp [hy]
      · have hm := q.map_pos g (lt_of_le_of_ne (q.nonneg y) (Ne.symm hy))
        rw [← h] at hm
        exact div_mul_cancel₀ _ (ne_of_gt hm)

/-- Glue two laws with the same overlap marginal. -/
def glue (p : Law A) (q : Law B) (f : A → C) (g : B → C)
    (h : p.map f = q.map g) : Law (A × B) where
  mass := glueWeight p q f g
  nonneg := glueWeight_nonneg p q f g
  total := by
    rw [Fintype.sum_prod_type]
    simp_rw [sum_glueWeight_right p q f g h]
    exact p.total

@[simp] theorem glue_apply (p : Law A) (q : Law B) (f : A → C) (g : B → C)
    (h : p.map f = q.map g) (z : A × B) :
    p.glue q f g h z = if f z.1 = g z.2 then p z.1 * q z.2 / p.map f (f z.1) else 0 := rfl

/-- Arbitrary functions of the left piece retain their original expectation. -/
theorem expect_glue_fst (p : Law A) (q : Law B) (f : A → C) (g : B → C)
    (h : p.map f = q.map g) (k : A → ℝ) :
    (p.glue q f g h).expect (fun z => k z.1) = p.expect k := by
  change (∑ z : A × B, glueWeight p q f g z * k z.1) = _
  rw [Fintype.sum_prod_type]
  simp_rw [← Finset.sum_mul, sum_glueWeight_right p q f g h]
  rfl

/-- Arbitrary functions of the right piece retain their original expectation. -/
theorem expect_glue_snd (p : Law A) (q : Law B) (f : A → C) (g : B → C)
    (h : p.map f = q.map g) (k : B → ℝ) :
    (p.glue q f g h).expect (fun z => k z.2) = q.expect k := by
  change (∑ z : A × B, glueWeight p q f g z * k z.2) = _
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp_rw [← Finset.sum_mul, sum_glueWeight_left p q f g h]
  rfl

@[simp] theorem map_glue_fst (p : Law A) (q : Law B) (f : A → C) (g : B → C)
    (h : p.map f = q.map g) : (p.glue q f g h).map Prod.fst = p := by
  ext x
  have he := expect_glue_fst p q f g h (fun y => if y = x then (1 : ℝ) else 0)
  simpa only [expect, mul_ite, mul_one, mul_zero, map_apply, sum_ite_eq', mem_univ, if_true] using he

@[simp] theorem map_glue_snd (p : Law A) (q : Law B) (f : A → C) (g : B → C)
    (h : p.map f = q.map g) : (p.glue q f g h).map Prod.snd = q := by
  ext x
  have he := expect_glue_snd p q f g h (fun y => if y = x then (1 : ℝ) else 0)
  simpa only [expect, mul_ite, mul_one, mul_zero, map_apply, sum_ite_eq', mem_univ, if_true] using he

/-- The glued support has precisely the compatible positive pairs. -/
theorem glue_pos_iff (p : Law A) (q : Law B) (f : A → C) (g : B → C)
    (h : p.map f = q.map g) (z : A × B) :
    0 < p.glue q f g h z ↔ 0 < p z.1 ∧ 0 < q z.2 ∧ f z.1 = g z.2 := by
  by_cases he : f z.1 = g z.2
  · rw [glue_apply, if_pos he]
    constructor
    · intro hz
      have hp : 0 < p z.1 := by
        by_contra hn
        have hz' : p z.1 = 0 := le_antisymm (le_of_not_gt hn) (p.nonneg _)
        simp [hz'] at hz
      have hq : 0 < q z.2 := by
        by_contra hn
        have hz' : q z.2 = 0 := le_antisymm (le_of_not_gt hn) (q.nonneg _)
        simp [hz'] at hz
      exact ⟨hp, hq, he⟩
    · rintro ⟨hp, hq, _⟩
      exact div_pos (mul_pos hp hq) (p.map_pos f hp)
  · simp [he]

theorem AC.glue {p p' : Law A} {q q' : Law B} (hp : AC p' p) (hq : AC q' q)
    (f : A → C) (g : B → C) (h : p.map f = q.map g) (h' : p'.map f = q'.map g) :
    AC (p'.glue q' f g h') (p.glue q f g h) := by
  intro z hz
  by_contra hn
  have hpos : 0 < p'.glue q' f g h' z :=
    lt_of_le_of_ne ((p'.glue q' f g h').nonneg z) (Ne.symm hn)
  obtain ⟨hp', hq', he⟩ := (glue_pos_iff p' q' f g h' z).mp hpos
  have := (glue_pos_iff p q f g h z).mpr ⟨hp.pos hp', hq.pos hq', he⟩
  rw [hz] at this
  exact lt_irrefl _ this

/-- The exact overlap subtraction formula for relative entropy. -/
theorem kl_glue {p p' : Law A} {q q' : Law B} (hp : AC p' p) (hq : AC q' q)
    (f : A → C) (g : B → C) (h : p.map f = q.map g) (h' : p'.map f = q'.map g) :
    kl (p'.glue q' f g h') (p.glue q f g h) =
      kl p' p + kl q' q - kl (p'.map f) (p.map f) := by
  let Q := p'.glue q' f g h'
  let P := p.glue q f g h
  have hlog (z : A × B) :
      Q z * (Real.log (Q z) - Real.log (P z)) =
        Q z * (Real.log (p' z.1) - Real.log (p z.1)) +
        Q z * (Real.log (q' z.2) - Real.log (q z.2)) -
        Q z * (Real.log (p'.map f (f z.1)) - Real.log (p.map f (f z.1))) := by
    by_cases hz : Q z = 0
    · simp [hz]
    · have hpos : 0 < Q z := lt_of_le_of_ne (Q.nonneg z) (Ne.symm hz)
      obtain ⟨hp', hq', he⟩ := (glue_pos_iff p' q' f g h' z).mp hpos
      have hpp := hp.pos hp'
      have hqp := hq.pos hq'
      have hm' := p'.map_pos f hp'
      have hm := p.map_pos f hpp
      have hQ : Real.log (Q z) = Real.log (p' z.1) + Real.log (q' z.2) -
          Real.log (p'.map f (f z.1)) := by
        rw [glue_apply, if_pos he,
          Real.log_div (ne_of_gt (mul_pos hp' hq')) (ne_of_gt hm'),
          Real.log_mul (ne_of_gt hp') (ne_of_gt hq')]
      have hP : Real.log (P z) = Real.log (p z.1) + Real.log (q z.2) -
          Real.log (p.map f (f z.1)) := by
        rw [glue_apply, if_pos he,
          Real.log_div (ne_of_gt (mul_pos hpp hqp)) (ne_of_gt hm),
          Real.log_mul (ne_of_gt hpp) (ne_of_gt hqp)]
      rw [hQ, hP]
      ring
  calc
    kl Q P = Q.expect (fun z => Real.log (p' z.1) - Real.log (p z.1)) +
        Q.expect (fun z => Real.log (q' z.2) - Real.log (q z.2)) -
        Q.expect (fun z => Real.log (p'.map f (f z.1)) - Real.log (p.map f (f z.1))) := by
      simp only [kl, expect, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun z _ => hlog z)
    _ = _ := by
      dsimp only [Q]
      rw [expect_glue_fst p' q' f g h' (fun x => Real.log (p' x) - Real.log (p x)),
        expect_glue_snd p' q' f g h' (fun y => Real.log (q' y) - Real.log (q y)),
        expect_glue_fst p' q' f g h'
          (fun x => Real.log (p'.map f (f x)) - Real.log (p.map f (f x))),
        ← expect_map p' f (fun z => Real.log (p'.map f z) - Real.log (p.map f z))]
      rfl

end Erdos571.BlockEntropy.Law
