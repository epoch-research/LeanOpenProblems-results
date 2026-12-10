import Submission.E713.PrismAEDefs

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! # Finite uniform counting and asymptotically full events

`num`, `rate`, and `UA` are the definitions from the prism files. Nothing here
requires a choice of enumeration. In particular `rate` on an empty type is
zero, not one. Product lifting and the error bounds work even in this case.

For decompositions use `num_split_fibers`, `rate_total_probability`, or
`rate_prod_eq_expect`. For substitutions start with `UA.comp_equiv`,
`UA.comp_of_fibers`, or `UA.comp_partial_inj`. `UA.fubini_sqrt` bounds both
the size of the exceptional row set and the error on the remaining rows.
-/

open Filter Topology
open scoped BigOperators Classical

namespace Erdos713Partial.Prism

/-! ## Exact finite counts and rates -/

section Counts
variable {X : Type*} {Y : Type*} {p q : X → Prop}

theorem num_congr (h : ∀ x, p x ↔ q x) : num p = num q :=
  Nat.card_congr (Equiv.subtypeEquivRight h)

theorem num_mono [Finite X] (h : ∀ x, p x → q x) : num p ≤ num q :=
  Nat.card_le_card_of_injective (fun x : Subtype p ↦ (⟨x.1, h _ x.2⟩ : Subtype q))
    (fun _ _ e ↦ Subtype.ext (congrArg (fun a : Subtype q ↦ a.val) e))

theorem num_le_card [Finite X] (p : X → Prop) : num p ≤ Nat.card X := Finite.card_subtype_le p

@[simp] theorem num_false : num (fun _ : X ↦ False) = 0 := Nat.card_of_isEmpty
@[simp] theorem num_true : num (fun _ : X ↦ True) = Nat.card X := Nat.card_subtype_true

theorem num_eq_card_filter [Fintype X] (p : X → Prop) [DecidablePred p] :
    num p = (Finset.univ.filter p).card := by
  rw [num, Nat.card_eq_fintype_card, Fintype.card_subtype]

theorem num_eq_sum [Fintype X] (p : X → Prop) [DecidablePred p] :
    num p = ∑ x, if p x then 1 else 0 := by rw [num_eq_card_filter, Finset.card_filter]

theorem num_add_num_not [Finite X] (p : X → Prop) :
    num p + num (fun x ↦ ¬p x) = Nat.card X := by
  let := Fintype.ofFinite X
  rw [num_eq_card_filter p, num_eq_card_filter (fun x ↦ ¬p x), Nat.card_eq_fintype_card, ← Finset.card_univ]
  exact Finset.card_filter_add_card_filter_not p

theorem num_or_add_num_and [Finite X] (p q : X → Prop) :
    num (fun x ↦ p x ∨ q x) + num (fun x ↦ p x ∧ q x) = num p + num q := by
  let := Fintype.ofFinite X
  simp only [num_eq_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ ↦ by by_cases hp : p x <;> by_cases hq : q x <;> simp [*]

theorem num_or_le [Finite X] (p q : X → Prop) : num (fun x ↦ p x ∨ q x) ≤ num p + num q :=
  (Nat.le_add_right ..).trans_eq (num_or_add_num_and p q)

theorem num_comp_equiv (e : X ≃ Y) (p : Y → Prop) : num (fun x ↦ p (e x)) = num p :=
  Nat.card_congr (Equiv.subtypeEquivOfSubtype e)

theorem num_subtype (d p : X → Prop) : num (fun x : Subtype d ↦ p x.val) = num (fun x ↦ d x ∧ p x) :=
  Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter d p)

/-- Count a relation by its rows. -/
theorem num_prod [Fintype X] [Finite Y] (p : X × Y → Prop) :
    num p = ∑ x, num (fun y ↦ p (x,y)) := by
  exact (Nat.card_congr (Equiv.subtypeProdEquivSigmaSubtype (fun x y ↦ p (x,y)))).trans (Nat.card_sigma ..)

theorem num_prod_and (p : X → Prop) (q : Y → Prop) :
    num (fun z : X × Y ↦ p z.1 ∧ q z.2) = num p * num q :=
  (Nat.card_congr Equiv.subtypeProdEquivProd).trans (Nat.card_prod ..)

end Counts

section Rates
variable {X : Type*} {Y : Type*} {p q : X → Prop}

theorem rate_nonneg (p : X → Prop) : 0 ≤ rate p := by unfold rate; positivity

theorem rate_le_one [Finite X] (p : X → Prop) : rate p ≤ 1 := by
  unfold rate
  exact div_le_one_of_le₀ (by exact_mod_cast num_le_card p) (by positivity)

theorem rate_congr (h : ∀ x, p x ↔ q x) : rate p = rate q := by simp only [rate, num_congr h]

theorem rate_mono [Finite X] (h : ∀ x, p x → q x) : rate p ≤ rate q :=
  div_le_div_of_nonneg_right (by exact_mod_cast num_mono h) (Nat.cast_nonneg _)

@[simp] theorem rate_false : rate (fun _ : X ↦ False) = 0 := by simp [rate]
@[simp] theorem rate_true [Nonempty X] [Finite X] : rate (fun _ : X ↦ True) = 1 := by
  simp [rate, (Nat.card_pos (α := X)).ne']

theorem rate_pos_iff [Finite X] : 0 < rate p ↔ ∃ x, p x := by
  constructor
  · intro h
    by_contra! hn
    rw [rate_congr (q := fun _ ↦ False) (fun x ↦ iff_false_intro (hn x)), rate_false] at h
    exact lt_irrefl _ h
  · rintro ⟨x,hx⟩
    have : Nonempty X := ⟨x⟩
    have : Nonempty (Subtype p) := ⟨⟨x,hx⟩⟩
    exact div_pos (by exact_mod_cast (Nat.card_pos (α := Subtype p))) (by exact_mod_cast (Nat.card_pos (α := X)))

theorem rate_eq_zero_iff [Finite X] : rate p = 0 ↔ ∀ x, ¬p x := by
  constructor
  · intro he x hx; exact (rate_pos_iff.2 ⟨x, hx⟩).ne' he
  · intro hn; exact (not_lt.1 (fun h ↦ (rate_pos_iff.1 h).elim hn)).antisymm (rate_nonneg p)

theorem rate_or_add_rate_and [Finite X] (p q : X → Prop) :
    rate (fun x ↦ p x ∨ q x) + rate (fun x ↦ p x ∧ q x) = rate p + rate q := by
  simp only [rate, ← add_div, ← Nat.cast_add, num_or_add_num_and]

theorem rate_or_le [Finite X] (p q : X → Prop) : rate (fun x ↦ p x ∨ q x) ≤ rate p + rate q :=
  (le_add_of_nonneg_right (rate_nonneg _)).trans_eq (rate_or_add_rate_and p q)

theorem rate_not [Finite X] [Nonempty X] (p : X → Prop) : rate (fun x ↦ ¬p x) = 1 - rate p := by
  apply eq_sub_of_add_eq
  rw [add_comm, rate, rate, ← add_div, ← Nat.cast_add, num_add_num_not, div_self]
  exact_mod_cast (Nat.card_pos (α := X)).ne'

/-- The uniform rate is the average of the zero-one indicator. -/
theorem rate_eq_expect [Fintype X] (p : X → Prop) [DecidablePred p] :
    rate p = 𝔼 x, (if p x then (1 : ℝ) else 0) := by
  rw [rate, num_eq_sum p, Nat.card_eq_fintype_card, Fintype.expect_eq_sum_div_card]
  simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

theorem rate_comp_equiv (e : X ≃ Y) (p : Y → Prop) : rate (fun x ↦ p (e x)) = rate p := by
  rw [rate, rate, num_comp_equiv, Nat.card_congr e]

/-- Finite Fubini (average of the row rates, including empty products). -/
theorem rate_prod_eq_expect [Fintype X] [Finite Y] (p : X × Y → Prop) :
    rate p = 𝔼 x, rate (fun y ↦ p (x,y)) := by
  rw [Fintype.expect_eq_sum_div_card, ← Nat.card_eq_fintype_card, rate, num_prod p, Nat.card_prod,
    Nat.cast_mul, Nat.cast_sum]
  simp only [rate, ← Finset.sum_div, div_div, mul_comm]

theorem rate_prod_and (p : X → Prop) (q : Y → Prop) :
    rate (fun z : X × Y ↦ p z.1 ∧ q z.2) = rate p * rate q := by
  simp only [rate, num_prod_and, Nat.card_prod, Nat.cast_mul, div_mul_div_comm]

theorem rate_fst (p : X → Prop) : rate (fun z : X × Y ↦ p z.1) = rate p * rate (fun _ : Y ↦ True) := by
  simpa only [and_true] using rate_prod_and p (fun _ : Y ↦ True)

theorem rate_snd (q : Y → Prop) : rate (fun z : X × Y ↦ q z.2) = rate (fun _ : X ↦ True) * rate q := by
  simpa only [true_and] using rate_prod_and (fun _ : X ↦ True) q

end Rates

section Unions
variable {X : Type*} {T : Type*}

/-- Union bound over any finite family (the family itself need not be disjoint). -/
theorem num_exists_mem_le [Finite X] (s : Finset T) (p : T → X → Prop) :
    num (fun x ↦ ∃ a ∈ s, p a x) ≤ ∑ a ∈ s, num (p a) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.exists_mem_insert, Finset.sum_insert ha]
    exact (num_or_le ..).trans (Nat.add_le_add_left ih _)

theorem rate_exists_mem_le [Finite X] (s : Finset T) (p : T → X → Prop) :
    rate (fun x ↦ ∃ a ∈ s, p a x) ≤ ∑ a ∈ s, rate (p a) := by
  simp only [rate, ← Finset.sum_div, ← Nat.cast_sum]
  exact div_le_div_of_nonneg_right (by exact_mod_cast num_exists_mem_le s p) (by positivity)

theorem rate_and_ge [Finite X] (p q : X → Prop) :
    rate p + rate q - 1 ≤ rate (fun x ↦ p x ∧ q x) := by
  linarith [rate_or_add_rate_and p q, rate_le_one (fun x ↦ p x ∨ q x)]

end Unions

section Marginals
variable {X : Type*} {Y : Type*}

/-- Bare-sum form of finite Fubini, for use with cardinality estimates. -/
theorem rate_prod_eq_sum_div_card [Fintype X] [Finite Y] (r : X × Y → Prop) :
    rate r = (∑ x, rate (fun y ↦ r (x,y))) / (Nat.card X : ℝ) := by
  rw [rate_prod_eq_expect r, Fintype.expect_eq_sum_div_card, Nat.card_eq_fintype_card]

theorem rate_fst_of_nonempty [Finite Y] [Nonempty Y] (p : X → Prop) : rate (fun z : X × Y ↦ p z.1) = rate p := by
  rw [rate_fst, rate_true, mul_one]

theorem rate_snd_of_nonempty [Finite Y] [Nonempty Y] (p : X → Prop) : rate (fun z : Y × X ↦ p z.2) = rate p := by
  rw [rate_snd, rate_true, one_mul]

end Marginals

/-! ## Fiber counts, total probability, and finite transport bounds -/

section Fibers
variable {X : Type*} {Y : Type*}

/-- Disintegrate a finite count over the fibers of an arbitrary map. -/
theorem num_split_fibers [Finite X] [Fintype Y] (f : X → Y) (p : X → Prop) :
    num p = ∑ y, num (fun x ↦ p x ∧ f x = y) := by
  let := Fintype.ofFinite X
  simp only [num_eq_card_filter, ← Finset.filter_filter]
  exact Finset.card_eq_sum_card_fiberwise (fun _ _ ↦ Finset.mem_univ _)

/-- Count a restricted pullback as the sum of its individual good-domain fibers. -/
theorem num_and_preimage_eq_sum [Finite X] [Fintype Y] (f : X → Y) (d : X → Prop)
    (p : Y → Prop) [DecidablePred p] :
    num (fun x ↦ d x ∧ p (f x)) = ∑ y ∈ Finset.univ.filter p, num (fun x ↦ d x ∧ f x = y) := by
  let := Fintype.ofFinite X
  simpa only [num_eq_card_filter, Finset.mem_filter, Finset.mem_univ, true_and, Finset.filter_filter] using
    (Finset.sum_card_fiberwise_eq_card_filter (Finset.univ.filter d) (Finset.univ.filter p) f).symm

theorem num_and_preimage_le [Finite X] [Finite Y] (f : X → Y) (d : X → Prop) (p : Y → Prop)
    {k : ℕ} (hf : ∀ y, p y → num (fun x ↦ d x ∧ f x = y) ≤ k) :
    num (fun x ↦ d x ∧ p (f x)) ≤ k * num p := by
  let := Fintype.ofFinite Y
  rw [num_and_preimage_eq_sum, num_eq_card_filter p]
  exact (Finset.sum_le_sum (fun y hy ↦ hf y (Finset.mem_filter.1 hy).2)).trans_eq (by simp [mul_comm])

theorem num_preimage_le [Finite X] [Finite Y] (f : X → Y) (p : Y → Prop)
    {k : ℕ} (hf : ∀ y, p y → num (fun x ↦ f x = y) ≤ k) : num (fun x ↦ p (f x)) ≤ k * num p := by
  simpa only [true_and] using num_and_preimage_le f (fun _ ↦ True) p (by simpa only [true_and] using hf)

theorem num_and_preimage_le_of_injOn [Finite Y] (f : X → Y) (d : X → Prop) (p : Y → Prop)
    (hf : Set.InjOn f {x | d x}) : num (fun x ↦ d x ∧ p (f x)) ≤ num p :=
  Nat.card_le_card_of_injective (fun x : {x // d x ∧ p (f x)} ↦ (⟨f x.1, x.2.2⟩ : Subtype p))
    (fun a b e ↦ Subtype.ext (hf a.2.1 b.2.1 (congrArg (fun u : Subtype p ↦ u.val) e)))

theorem card_mul_rate [Finite X] (p : X → Prop) : (Nat.card X : ℝ) * rate p = num p := by
  by_cases h : Nat.card X = 0
  · have hp : num p = 0 := Nat.eq_zero_of_le_zero ((num_le_card p).trans_eq h)
    simp [h, hp]
  · have hx : (Nat.card X : ℝ) ≠ 0 := by exact_mod_cast h
    unfold rate; field_simp

/-- Mass of an event on a domain times its conditional rate on that subtype.
An empty conditioning domain contributes zero. -/
theorem rate_and_eq_mul_subtype [Finite X] (d p : X → Prop) :
    rate (fun x ↦ d x ∧ p x) = rate d * rate (fun x : Subtype d ↦ p x.val) := by
  rw [rate, ← num_subtype d p, ← card_mul_rate (fun x : Subtype d ↦ p x.val)]
  change (num d : ℝ) * _ / _ = ((num d : ℝ) / (Nat.card X : ℝ)) * _
  ring

theorem rate_split_fibers [Finite X] [Fintype Y] (f : X → Y) (p : X → Prop) :
    rate p = ∑ y, rate (fun x ↦ p x ∧ f x = y) := by
  rw [rate, num_split_fibers f p, Nat.cast_sum]
  simp only [rate, Finset.sum_div]

/-- Law of total probability for arbitrary finite fibers, not necessarily equisized. -/
theorem rate_total_probability [Finite X] [Fintype Y] (f : X → Y) (p : X → Prop) :
    rate p = ∑ y, rate (fun x ↦ f x = y) * rate (fun x : {x // f x = y} ↦ p x.val) := by
  rw [rate_split_fibers f p]
  exact Finset.sum_congr rfl fun y _ ↦ (rate_congr (fun _ ↦ and_comm)).trans (rate_and_eq_mul_subtype _ _)

/-- Normalize a finite count comparison. The factor is multiplicity times
**target** size divided by **source** size. No lower bound on either size. -/
theorem rate_le_scaled_of_num_le [Finite Y] {p : X → Prop} {q : Y → Prop} {k : ℕ}
    (h : num p ≤ k * num q) : rate p ≤ ((k:ℝ) * Nat.card Y / Nat.card X) * rate q := by
  calc
    rate p ≤ ((k:ℝ) * num q) / (Nat.card X : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity)
    _ = _ := by rw [← card_mul_rate q]; ring

theorem rate_le_of_num_le_mul [Finite Y] {p : X → Prop} {q : Y → Prop} {k : ℕ} {C : ℝ}
    (h : num p ≤ k * num q) (hC : 0 ≤ C) (hs : (k:ℝ) * Nat.card Y ≤ C * Nat.card X) :
    rate p ≤ C * rate q := by
  apply (rate_le_scaled_of_num_le h).trans (mul_le_mul_of_nonneg_right ?_ (rate_nonneg q))
  by_cases hx : Nat.card X = 0
  · simpa [hx] using hC
  · exact (div_le_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero hx)).2 hs

/-- Discarding `none`, the `some` values satisfying `p` have exactly `num p` elements. -/
theorem num_option_some (p : Y → Prop) : num (fun o : Option Y ↦ ∃ y, o = some y ∧ p y) = num p := by
  let g (y : Subtype p) : {o : Option Y // ∃ y, o = some y ∧ p y} := ⟨some y.1, y.1, rfl, y.2⟩
  have hg : Function.Bijective g := by
    constructor
    · intro a b e
      exact Subtype.ext (Option.some.inj (congrArg (fun u ↦ u.val) e))
    · rintro ⟨o, y, rfl, hy⟩; exact ⟨⟨y, hy⟩, rfl⟩
  exact Nat.card_congr (Equiv.ofBijective g hg).symm

theorem num_option_preimage_le [Finite X] [Finite Y] (f : X → Option Y) (p : Y → Prop)
    {k : ℕ} (hf : ∀ y, p y → num (fun x ↦ f x = some y) ≤ k) :
    num (fun x ↦ ∃ y, f x = some y ∧ p y) ≤ k * num p := by
  apply (num_preimage_le f (fun o ↦ ∃ y, o = some y ∧ p y) ?_).trans_eq
  · rw [num_option_some]
  · rintro _ ⟨y,rfl,hy⟩; exact hf y hy

/-- Failure of a partial substitution includes *all* undefined points. -/
theorem num_option_fail_le [Finite X] [Finite Y] (f : X → Option Y) (p : Y → Prop) {k : ℕ}
    (hf : ∀ y, ¬p y → num (fun x ↦ f x = some y) ≤ k) :
    num (fun x ↦ ¬∃ y, f x = some y ∧ p y) ≤ num (fun x ↦ f x = none) + k * num (fun y ↦ ¬p y) := by
  apply (num_mono (q := fun x ↦ f x = none ∨ ∃ y, f x = some y ∧ ¬p y) ?_).trans
    ((num_or_le ..).trans (Nat.add_le_add_left (num_option_preimage_le f _ hf) _))
  intro x h
  cases he : f x with
  | none => exact Or.inl rfl
  | some y => exact Or.inr ⟨y, rfl, fun hy ↦ h ⟨y, he, hy⟩⟩

end Fibers

section MapRates
variable {X : Type*} {Y : Type*}

/-- Sum the restricted fiber rates over the indicated target set. -/
theorem rate_and_preimage_eq_sum [Finite X] [Fintype Y] (f : X → Y) (d : X → Prop)
    (p : Y → Prop) [DecidablePred p] :
    rate (fun x ↦ d x ∧ p (f x)) = ∑ y ∈ Finset.univ.filter p, rate (fun x ↦ d x ∧ f x = y) := by
  rw [rate, num_and_preimage_eq_sum, Nat.cast_sum]; simp only [rate, Finset.sum_div]

/-- It suffices to bound each relevant fiber by `C` times the uniform target
atom. In particular one need not find an integer cap for the fiber counts. -/
theorem rate_and_preimage_le [Finite X] [Finite Y] (f : X → Y) (d : X → Prop) (p : Y → Prop) {C : ℝ}
    (hf : ∀ y, p y → rate (fun x ↦ d x ∧ f x = y) ≤ C / Nat.card Y) :
    rate (fun x ↦ d x ∧ p (f x)) ≤ C * rate p := by
  let := Fintype.ofFinite Y
  rw [rate_and_preimage_eq_sum]
  apply (Finset.sum_le_sum (fun y hy ↦ hf y (Finset.mem_filter.1 hy).2)).trans_eq
  rw [Finset.sum_const, nsmul_eq_mul, ← num_eq_card_filter, rate]; ring

/-- Partial substitution estimate, in rate form, with undefined values
charged at their full source rate (not multiplied by the distortion). -/
theorem rate_option_fail_le [Finite X] [Finite Y] (f : X → Option Y) (p : Y → Prop)
    {k : ℕ} {C : ℝ} (hf : ∀ y, ¬p y → num (fun x ↦ f x = some y) ≤ k)
    (hC : 0 ≤ C) (hs : (k:ℝ) * Nat.card Y ≤ C * Nat.card X) :
    rate (fun x ↦ ¬∃ y, f x = some y ∧ p y) ≤ rate (fun x ↦ f x = none) + C * rate (fun y ↦ ¬p y) := by
  have he (x : X) : (¬∃ y, f x = some y ∧ p y) ↔ f x = none ∨ ∃ y, f x = some y ∧ ¬p y := by
    cases f x <;> simp
  rw [rate_congr he]
  exact (rate_or_le ..).trans (add_le_add_right (rate_le_of_num_le_mul (num_option_preimage_le f _ hf) hC hs) _)

end MapRates

section Conditional
variable {X : Type*} [Finite X]

/-- Removing a small exceptional set changes an upper bound on any event rate
by at most its discarded mass; no nonempty-domain hypothesis is necessary. -/
theorem rate_subtype_le_add (d p : X → Prop) :
    rate (fun x : Subtype d ↦ p x.val) ≤ rate p + rate (fun x ↦ ¬d x) := by
  cases isEmpty_or_nonempty X with
  | inl _ => simp [rate]
  | inr _ =>
    let r := rate (fun x : Subtype d ↦ p x.val)
    have h₀ : rate d * r ≤ rate p := (rate_and_eq_mul_subtype d p).symm.le.trans (rate_mono (fun _ ↦ And.right))
    have h₁ : rate (fun x ↦ ¬d x) * r ≤ rate (fun x ↦ ¬d x) := mul_le_of_le_one_right (rate_nonneg _) (rate_le_one _)
    have he : rate d * r + rate (fun x ↦ ¬d x) * r = r := by rw [rate_not]; ring
    exact he.ge.trans (add_le_add h₀ h₁)

/-- Conditioning on an event of mass at least `c>0` inflates a rate by at most `1/c`. -/
theorem rate_subtype_le_div (d p : X → Prop) {c : ℝ} (hc : 0 < c) (hd : c ≤ rate d) :
    rate (fun x : Subtype d ↦ p x.val) ≤ rate p / c := by
  apply (le_div_iff₀ hc).mpr
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_right hd (rate_nonneg _)).trans <|
    (rate_and_eq_mul_subtype d p).symm.le.trans (rate_mono (fun _ ↦ And.right))

end Conditional

/-! ## Finite Markov, averaging, and second moments -/

section Rows
variable {X : Type*} {Y : Type*}

/-- Count an event on which a nonnegative random variable is at least `t`. -/
theorem mul_rate_le_expect [Fintype X] (p : X → Prop) (f : X → ℝ) {t : ℝ}
    (hf : ∀ x, 0 ≤ f x) (h : ∀ x, p x → t ≤ f x) : t * rate p ≤ 𝔼 x, f x := by
  rw [rate_eq_expect, Finset.mul_expect]
  apply Finset.expect_le_expect
  intro x _
  by_cases hp : p x <;> simp [hp, h, hf]

theorem rate_markov [Fintype X] (f : X → ℝ) (hf : ∀ x, 0 ≤ f x) (t : ℝ) :
    t * rate (fun x ↦ t ≤ f x) ≤ 𝔼 x, f x := mul_rate_le_expect _ f hf (fun _ ↦ id)

/-- Finite row Markov bound; `r` is the event counted (usually a *bad* event). -/
theorem rate_rows_markov [Finite X] [Finite Y] (r : X × Y → Prop) (t : ℝ) :
    t * rate (fun x ↦ t ≤ rate (fun y ↦ r (x,y))) ≤ rate r := by
  let := Fintype.ofFinite X
  rw [rate_prod_eq_expect r]; exact rate_markov _ (fun _ ↦ rate_nonneg _) _

/-- At most a `√(rate r)` fraction of rows have more than a `√(rate r)`
fraction of partners in `r`. The strict exceptional-row test matters at zero. -/
theorem rate_rows_gt_sqrt_le [Finite X] [Finite Y] (r : X × Y → Prop) :
    rate (fun x ↦ Real.sqrt (rate r) < rate (fun y ↦ r (x,y))) ≤ Real.sqrt (rate r) := by
  by_cases h : rate r = 0
  · have hz (x : X) : rate (fun y ↦ r (x,y)) = 0 := rate_eq_zero_iff.2 fun y ↦ rate_eq_zero_iff.1 h (x,y)
    simp [h, hz]
  · have hs := Real.sqrt_pos.2 ((rate_nonneg r).lt_of_ne (Ne.symm h))
    apply (mul_le_mul_iff_right₀ hs).mp
    calc
      _ ≤ Real.sqrt (rate r) * rate (fun x ↦ Real.sqrt (rate r) ≤ rate (fun y ↦ r (x,y))) :=
        mul_le_mul_of_nonneg_left (rate_mono (fun _ ↦ le_of_lt)) hs.le
      _ ≤ rate r := rate_rows_markov r _
      _ = _ := (Real.mul_self_sqrt (rate_nonneg r)).symm

/-- Averaging picks a row no worse than the global event rate. -/
theorem exists_row_rate_le [Finite X] [Finite Y] [Nonempty X] (r : X × Y → Prop) :
    ∃ x, rate (fun y ↦ r (x,y)) ≤ rate r := by
  let := Fintype.ofFinite X
  obtain ⟨x, _, hx⟩ := Finset.exists_le_of_expect_le Finset.univ_nonempty (rate_prod_eq_expect r).symm.le
  exact ⟨x,hx⟩

/-- Converse to row Markov: pay the exceptional-row rate plus the uniform
error on the other rows (no nonemptiness requirement on either factor). -/
theorem rate_prod_le_bad_add [Finite X] [Finite Y] (r : X × Y → Prop) (d : X → Prop)
    {t : ℝ} (ht : 0 ≤ t) (h : ∀ x, d x → rate (fun y ↦ r (x,y)) ≤ t) :
    rate r ≤ rate (fun x ↦ ¬d x) + t := by
  cases isEmpty_or_nonempty X with
  | inl hx => simp [rate, ht]
  | inr hx =>
    let := Fintype.ofFinite X
    rw [rate_prod_eq_expect r, rate_eq_expect, ← Finset.expect_const (Finset.univ_nonempty (α := X)) t,
      ← Finset.expect_add_distrib]
    apply Finset.expect_le_expect
    intro x _
    by_cases hd : d x
    · simpa [hd] using h x hd
    · simpa [hd] using (rate_le_one (fun y ↦ r (x,y))).trans (le_add_of_nonneg_right ht)

/-- Cauchy--Schwarz for normalized sums (valid also for the empty sum). -/
theorem expect_cauchy [Fintype X] (f g : X → ℝ) :
    (𝔼 x, f x * g x)^2 ≤ (𝔼 x, f x^2) * (𝔼 x, g x^2) :=
  Finset.expect_mul_sq_le_sq_mul_sq _ f g

end Rows

section Moments
variable {X : Type*} {Y : Type*}

/-- Ordered collisions are the second moment of the fiber counts. -/
theorem num_collision_eq_sum_sq [Finite X] [Fintype Y] (f : X → Y) :
    num (fun z : X × X ↦ f z.1 = f z.2) = ∑ y, num (fun x ↦ f x = y)^2 := by
  rw [num_split_fibers (fun z : X × X ↦ f z.1)]
  apply Finset.sum_congr rfl
  intro y _
  rw [sq, ← num_prod_and (fun x ↦ f x = y) (fun x ↦ f x = y)]
  apply num_congr; intro z; exact ⟨fun ⟨h, hy⟩ ↦ ⟨hy, h.symm.trans hy⟩, fun ⟨h, h'⟩ ↦ ⟨h.trans h'.symm, h⟩⟩

/-- The finite pigeonhole/Cauchy bound for the number of ordered coincidences. -/
theorem num_collision_cauchy [Finite X] [Finite Y] (f : X → Y) :
    Nat.card X ^ 2 ≤ Nat.card Y * num (fun z : X × X ↦ f z.1 = f z.2) := by
  let := Fintype.ofFinite Y
  have hs := num_split_fibers f (fun _ ↦ True)
  simp only [num_true, true_and] at hs
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Y ↦ (1:ℕ)) (fun y ↦ num (fun x ↦ f x = y))
  simpa only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one,
    ← Nat.card_eq_fintype_card, ← hs, ← num_collision_eq_sum_sq] using h

theorem sq_expect_le_expect_sq [Fintype X] (f : X → ℝ) : (𝔼 x, f x)^2 ≤ 𝔼 x, (f x)^2 := by
  cases isEmpty_or_nonempty X with
  | inl _ => simp
  | inr _ => simpa [Finset.expect_const Finset.univ_nonempty] using expect_cauchy (fun _ ↦ 1) f

/-- Two independent partners of one vertex: the two-edge path rate is at least
the square of the edge rate. -/
theorem rate_sq_le_shared_row [Finite X] [Finite Y] (r : X × Y → Prop) :
    rate r ^ 2 ≤ rate (fun z : X × Y × Y ↦ r (z.1, z.2.1) ∧ r (z.1,z.2.2)) := by
  let := Fintype.ofFinite X
  rw [rate_prod_eq_expect r, rate_prod_eq_expect (fun z : X × Y × Y ↦ _)]
  apply (sq_expect_le_expect_sq (fun x ↦ rate (fun y ↦ r (x,y)))).trans_eq
  apply Finset.expect_congr rfl
  intro x _
  rw [sq]; exact (rate_prod_and (fun y ↦ r (x,y)) (fun y ↦ r (x,y))).symm

/-- Exact diagonal count. -/
@[simp] theorem num_diag : num (fun z : X × X ↦ z.1 = z.2) = Nat.card X := by
  refine Nat.card_congr ⟨(fun z ↦ z.1.1), (fun x ↦ ⟨(x,x),rfl⟩), ?_, fun _ ↦ rfl⟩
  rintro ⟨⟨x,y⟩,h⟩; change x = y at h; subst y; rfl

/-- In particular the diagonal is negligible as soon as the carrier sizes grow. -/
theorem rate_diag : rate (fun z : X × X ↦ z.1 = z.2) = 1 / (Nat.card X : ℝ) := by
  rw [rate, num_diag, Nat.card_prod, Nat.cast_mul]
  by_cases h : (Nat.card X : ℝ) = 0 <;> simp [h, div_eq_mul_inv]

theorem ua_ne_of_card_tendsto {V : ℕ → Type*} (h : Tendsto (fun i ↦ Nat.card (V i)) atTop atTop) :
    UA (fun i (z : V i × V i) ↦ z.1 ≠ z.2) := by
  simpa only [UA, not_not, rate_diag, Function.comp_def] using (tendsto_const_div_atTop_nhds_zero_nat (1:ℝ)).comp h

end Moments

/-! ## Logic, products, and reindexing for full events -/

section Asymptotic
variable {X : ℕ → Type*} {Y : ℕ → Type*} {p q : ∀ i, X i → Prop}

/-- Squeeze the failure rate by any eventually valid error tending to zero. -/
theorem UA.of_rate_le {e : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0))
    (h : ∀ᶠ i in atTop, rate (fun x ↦ ¬p i x) ≤ e i) : UA p :=
  squeeze_zero' (.of_forall fun _ ↦ rate_nonneg _) h he

theorem UA.of_eventually (h : ∀ᶠ i in atTop, ∀ x, p i x) : UA p := by
  apply UA.of_rate_le (e := fun _ ↦ 0) tendsto_const_nhds
  filter_upwards [h] with i hi
  simp [rate_congr (p := fun x ↦ ¬p i x) (q := fun _ ↦ False) (fun x ↦ by simp [hi x])]

theorem UA.of_forall (h : ∀ i x, p i x) : UA p := UA.of_eventually (.of_forall h)

theorem UA.mono_eventually [∀ i, Finite (X i)] (hp : UA p) (h : ∀ᶠ i in atTop, ∀ x, p i x → q i x) : UA q := by
  apply UA.of_rate_le hp
  filter_upwards [h] with i hi
  exact rate_mono fun x ↦ mt (hi x)

theorem UA.mono [∀ i, Finite (X i)] (hp : UA p) (h : ∀ i x, p i x → q i x) : UA q :=
  hp.mono_eventually (.of_forall h)

theorem UA.congr (hp : UA p) (h : ∀ i x, p i x ↔ q i x) : UA q := by
  have e : p = q := funext fun i ↦ funext fun x ↦ propext (h i x)
  exact e ▸ hp

theorem UA.and [∀ i, Finite (X i)] (hp : UA p) (hq : UA q) : UA (fun i x ↦ p i x ∧ q i x) := by
  apply UA.of_rate_le (by simpa using Tendsto.add hp hq)
  exact .of_forall fun i ↦ (rate_mono (q := fun x ↦ ¬p i x ∨ ¬q i x) (fun _ ↦ not_and_or.mp)).trans (rate_or_le ..)

theorem ua_and_iff [∀ i, Finite (X i)] : UA (fun i x ↦ p i x ∧ q i x) ↔ UA p ∧ UA q :=
  ⟨fun h ↦ ⟨h.mono (fun _ _ ↦ And.left), h.mono (fun _ _ ↦ And.right)⟩, fun h ↦ h.1.and h.2⟩

theorem UA.mp [∀ i, Finite (X i)] (h : UA (fun i x ↦ p i x → q i x)) (hp : UA p) : UA q :=
  (h.and hp).mono fun _ _ a ↦ a.1 a.2

theorem UA.or_left [∀ i, Finite (X i)] (hp : UA p) (q : ∀ i, X i → Prop) : UA (fun i x ↦ p i x ∨ q i x) :=
  hp.mono fun _ _ ↦ Or.inl

theorem UA.or_right [∀ i, Finite (X i)] (hq : UA q) (p : ∀ i, X i → Prop) : UA (fun i x ↦ p i x ∨ q i x) :=
  hq.mono fun _ _ ↦ Or.inr

theorem ua_comp_equiv_iff (e : ∀ i, X i ≃ Y i) (q : ∀ i, Y i → Prop) :
    UA (fun i x ↦ q i (e i x)) ↔ UA q := by
  simp only [UA, rate_comp_equiv (p := fun y ↦ ¬q _ y)]

theorem UA.comp_equiv {q : ∀ i, Y i → Prop} (hq : UA q) (e : ∀ i, X i ≃ Y i) :
    UA (fun i x ↦ q i (e i x)) := (ua_comp_equiv_iff e q).2 hq

theorem UA.prod_fst [∀ i, Finite (Y i)] (hp : UA p) : UA (fun i (z : X i × Y i) ↦ p i z.1) := by
  apply UA.of_rate_le hp
  exact .of_forall fun i ↦ (rate_fst (Y := Y i) (fun x ↦ ¬p i x)).le.trans
    (mul_le_of_le_one_right (rate_nonneg _) (rate_le_one _))

theorem UA.prod_snd [∀ i, Finite (Y i)] (hp : UA p) : UA (fun i (z : Y i × X i) ↦ p i z.2) := by
  apply UA.of_rate_le hp
  exact .of_forall fun i ↦ (rate_snd (X := Y i) (fun x ↦ ¬p i x)).le.trans
    (mul_le_of_le_one_left (rate_nonneg _) (rate_le_one _))

theorem UA.prod [∀ i, Finite (X i)] [∀ i, Finite (Y i)] {q : ∀ i, Y i → Prop} (hp : UA p) (hq : UA q) :
    UA (fun i (z : X i × Y i) ↦ p i z.1 ∧ q i z.2) := hp.prod_fst.and hq.prod_snd

theorem UA.prod_swap {r : ∀ i, X i × Y i → Prop} (hr : UA r) :
    UA (fun i (z : Y i × X i) ↦ r i (z.2,z.1)) := hr.comp_equiv (fun _ ↦ Equiv.prodComm _ _)

/-- Change the partner by a permutation which itself depends on the first vertex. -/
theorem UA.comp_rows {Z : ℕ → Type*} {r : ∀ i, X i × Y i → Prop} (hr : UA r)
    (e : ∀ i, X i → Z i ≃ Y i) : UA (fun i (z : X i × Z i) ↦ r i (z.1, e i z.1 z.2)) :=
  hr.comp_equiv fun i ↦ Equiv.prodCongrRight (e i)

end Asymptotic

section FiniteUA
variable {X : ℕ → Type*} {T : Type*}

/-- A fixed finite family of full events holds simultaneously. -/
theorem ua_forall_mem_iff [∀ i, Finite (X i)] (s : Finset T) (p : T → ∀ i, X i → Prop) :
    UA (fun i x ↦ ∀ a ∈ s, p a i x) ↔ ∀ a ∈ s, UA (p a) := by
  induction s using Finset.induction_on with
  | empty => simp; exact UA.of_forall (fun _ _ ↦ trivial)
  | insert a s ha ih => simp only [Finset.forall_mem_insert, ua_and_iff, ih]

theorem ua_forall_iff [Finite T] [∀ i, Finite (X i)] (p : T → ∀ i, X i → Prop) :
    UA (fun i x ↦ ∀ a, p a i x) ↔ ∀ a, UA (p a) := by
  let := Fintype.ofFinite T
  simpa using ua_forall_mem_iff Finset.univ p

theorem UA.reindex {p : ∀ i, X i → Prop} (hp : UA p) {k : ℕ → ℕ} (hk : Tendsto k atTop atTop) :
    UA (fun i (x : X (k i)) ↦ p (k i) x) := Tendsto.comp hp hk

end FiniteUA

section Projections
variable {X : ℕ → Type*} {Y : ℕ → Type*} [∀ i, Finite (Y i)]

/-- Can forget a product factor in either direction if it is eventually nonempty. -/
theorem ua_prod_fst_iff (p : ∀ i, X i → Prop) (hn : ∀ᶠ i in atTop, Nonempty (Y i)) :
    UA (fun i (z : X i × Y i) ↦ p i z.1) ↔ UA p :=
  tendsto_congr' (hn.mono (fun i _hi ↦ rate_fst_of_nonempty (Y := Y i) (fun x ↦ ¬p i x)))

theorem ua_prod_snd_iff (p : ∀ i, X i → Prop) (hn : ∀ᶠ i in atTop, Nonempty (Y i)) :
    UA (fun i (z : Y i × X i) ↦ p i z.2) ↔ UA p :=
  tendsto_congr' (hn.mono (fun i _hi ↦ rate_snd_of_nonempty (Y := Y i) (fun x ↦ ¬p i x)))

end Projections

/-! ## Transport of full events under total and partial maps -/

section MapUA
variable {X : ℕ → Type*} {Y : ℕ → Type*} {p d : ∀ i, X i → Prop} {q : ∀ i, Y i → Prop}
  [∀ i, Finite (Y i)]

/-- General finite counting transfer, applicable even when there is no named
map: a `kᵢ`-to-one bound must be normalized by the two carrier sizes. -/
theorem UA.of_num_le_mul (hq : UA q) {k : ℕ → ℕ} {C : ℝ}
    (h : ∀ᶠ i in atTop, num (fun x ↦ ¬p i x) ≤ k i * num (fun y ↦ ¬q i y))
    (hC : 0 ≤ C) (hs : ∀ᶠ i in atTop, (k i : ℝ) * Nat.card (Y i) ≤ C * Nat.card (X i)) : UA p := by
  apply UA.of_rate_le (e := fun i ↦ C * rate (fun y ↦ ¬q i y))
  · simpa only [mul_zero] using (tendsto_const_nhds (x := C)).mul hq
  · filter_upwards [h, hs] with i hi hsi using rate_le_of_num_le_mul hi hC hsi

/-- Converging distortion factors give the same transfer without clearing denominators. -/
theorem UA.of_num_le_mul_of_ratio (hq : UA q) {k : ℕ → ℕ} {C : ℝ}
    (h : ∀ᶠ i in atTop, num (fun x ↦ ¬p i x) ≤ k i * num (fun y ↦ ¬q i y))
    (hs : Tendsto (fun i ↦ (k i : ℝ) * Nat.card (Y i) / Nat.card (X i)) atTop (𝓝 C)) : UA p := by
  apply UA.of_rate_le (by simpa only [mul_zero] using hs.mul hq)
  exact h.mono fun _ hi ↦ rate_le_scaled_of_num_le hi

variable [∀ i, Finite (X i)]

/-- Pullback along total maps of controlled multiplicity. -/
theorem UA.comp_of_fibers (hq : UA q) (f : ∀ i, X i → Y i) {k : ℕ → ℕ} {C : ℝ}
    (hf : ∀ᶠ i in atTop, ∀ y, num (fun x ↦ f i x = y) ≤ k i)
    (hC : 0 ≤ C) (hs : ∀ᶠ i in atTop, (k i : ℝ) * Nat.card (Y i) ≤ C * Nat.card (X i)) :
    UA (fun i x ↦ q i (f i x)) :=
  hq.of_num_le_mul (hf.mono fun i hi ↦ num_preimage_le (f i) (fun y ↦ ¬q i y) (fun y _ ↦ hi y)) hC hs

/-- A map need only have controlled fibers on its almost-full domain. Both
membership in the domain and the desired target property hold typically. -/
theorem UA.comp_of_fibersOn (hq : UA q) (f : ∀ i, X i → Y i) (hd : UA d) {k : ℕ → ℕ} {C : ℝ}
    (hf : ∀ᶠ i in atTop, ∀ y, ¬q i y → num (fun x ↦ d i x ∧ f i x = y) ≤ k i)
    (hC : 0 ≤ C) (hs : ∀ᶠ i in atTop, (k i : ℝ) * Nat.card (Y i) ≤ C * Nat.card (X i)) :
    UA (fun i x ↦ d i x ∧ q i (f i x)) := by
  have himp : UA (fun i x ↦ d i x → q i (f i x)) := by
    apply hq.of_num_le_mul (k := k) _ hC hs
    filter_upwards [hf] with i hi
    simp only [Classical.not_imp]; exact num_and_preimage_le (f i) (d i) (fun y ↦ ¬q i y) hi
  exact (hd.and himp).mono fun _ _ h ↦ ⟨h.1, h.2 h.1⟩

/-- Same conclusion from a bound stated directly in probability per target point. -/
theorem UA.comp_of_fiber_rates (hq : UA q) (f : ∀ i, X i → Y i) (hd : UA d) {C : ℝ}
    (hf : ∀ᶠ i in atTop, ∀ y, ¬q i y → rate (fun x ↦ d i x ∧ f i x = y) ≤ C / Nat.card (Y i)) :
    UA (fun i x ↦ d i x ∧ q i (f i x)) := by
  have himp : UA (fun i x ↦ d i x → q i (f i x)) := by
    apply UA.of_rate_le (e := fun i ↦ C * rate (fun y ↦ ¬q i y))
    · simpa only [mul_zero] using (tendsto_const_nhds (x := C)).mul hq
    · filter_upwards [hf] with i hi
      simp only [Classical.not_imp]; exact rate_and_preimage_le (f i) (d i) (fun y ↦ ¬q i y) hi
  exact (hd.and himp).mono fun _ _ h ↦ ⟨h.1, h.2 h.1⟩

/-- A total representative of a partial injection; its values off `d` are irrelevant. -/
theorem UA.comp_injOn (hq : UA q) (f : ∀ i, X i → Y i) (hd : UA d) {C : ℝ}
    (hf : ∀ᶠ i in atTop, Set.InjOn (f i) {x | d i x}) (hC : 0 ≤ C)
    (hs : ∀ᶠ i in atTop, (Nat.card (Y i) : ℝ) ≤ C * Nat.card (X i)) : UA (fun i x ↦ d i x ∧ q i (f i x)) := by
  have himp : UA (fun i x ↦ d i x → q i (f i x)) := by
    apply hq.of_num_le_mul (k := fun _ ↦ 1) _ hC (by simpa only [Nat.cast_one, one_mul] using hs)
    filter_upwards [hf] with i hi
    simp only [Classical.not_imp, one_mul]; exact num_and_preimage_le_of_injOn (f i) (d i) (fun y ↦ ¬q i y) hi
  exact (hd.and himp).mono fun _ _ h ↦ ⟨h.1, h.2 h.1⟩

/-- Partial maps into `Option`: success means *defined and good*. No bound is
required on the fiber of `none`. -/
theorem UA.comp_option_of_fibers (hq : UA q) (f : ∀ i, X i → Option (Y i))
    (hd : UA (fun i x ↦ f i x ≠ none)) {k : ℕ → ℕ} {C : ℝ}
    (hf : ∀ᶠ i in atTop, ∀ y, ¬q i y → num (fun x ↦ f i x = some y) ≤ k i)
    (hC : 0 ≤ C) (hs : ∀ᶠ i in atTop, (k i : ℝ) * Nat.card (Y i) ≤ C * Nat.card (X i)) :
    UA (fun i x ↦ ∃ y, f i x = some y ∧ q i y) := by
  have hnone : Tendsto (fun i ↦ rate (fun x ↦ f i x = none)) atTop (𝓝 0) := by simpa only [UA, not_not] using hd
  apply UA.of_rate_le (e := fun i ↦ rate (fun x ↦ f i x = none) + C * rate (fun y ↦ ¬q i y))
  · simpa only [mul_zero, add_zero] using hnone.add ((tendsto_const_nhds (x := C)).mul hq)
  · filter_upwards [hf, hs] with i hi hsi using rate_option_fail_le (f i) (q i) hi hC hsi

theorem UA.comp_partial_inj (hq : UA q) (f : ∀ i, X i → Option (Y i))
    (hd : UA (fun i x ↦ f i x ≠ none)) {C : ℝ}
    (hf : ∀ᶠ i in atTop, ∀ x x' y, f i x = some y → f i x' = some y → x = x') (hC : 0 ≤ C)
    (hs : ∀ᶠ i in atTop, (Nat.card (Y i) : ℝ) ≤ C * Nat.card (X i)) :
    UA (fun i x ↦ ∃ y, f i x = some y ∧ q i y) := by
  apply hq.comp_option_of_fibers f hd (k := fun _ ↦ 1) _ hC (by simpa only [Nat.cast_one, one_mul] using hs)
  filter_upwards [hf] with i hi y _
  exact Finite.card_le_one_iff_subsingleton.mpr ⟨fun a b ↦ Subtype.ext (hi a.1 b.1 y a.2 b.2)⟩

end MapUA

section PartialRatio
variable {X : ℕ → Type*} {Y : ℕ → Type*} [∀ i, Finite (X i)] [∀ i, Finite (Y i)]
  {d : ∀ i, X i → Prop} {q : ∀ i, Y i → Prop}

/-- Directly usable when the cardinality comparison is supplied as a limit
(e.g. `Labels.cardRatio`). The carrier ratio need not tend to one. -/
theorem UA.comp_injOn_of_ratio (hq : UA q) (f : ∀ i, X i → Y i) (hd : UA d) {C : ℝ}
    (hf : ∀ᶠ i in atTop, Set.InjOn (f i) {x | d i x})
    (hs : Tendsto (fun i ↦ (Nat.card (Y i) : ℝ) / Nat.card (X i)) atTop (𝓝 C)) :
    UA (fun i x ↦ d i x ∧ q i (f i x)) := by
  have himp : UA (fun i x ↦ d i x → q i (f i x)) := by
    apply hq.of_num_le_mul_of_ratio (k := fun _ ↦ 1) _ (by simpa only [Nat.cast_one, one_mul] using hs)
    filter_upwards [hf] with i hi
    simpa only [Classical.not_imp, one_mul] using num_and_preimage_le_of_injOn (f i) (d i) (fun y ↦ ¬q i y) hi
  exact (hd.and himp).mono fun _ _ h ↦ ⟨h.1, h.2 h.1⟩

end PartialRatio

/-! ## Typical rows, conditioning, and selection -/

section Typical
variable {X : ℕ → Type*} {Y : ℕ → Type*} [∀ i, Finite (X i)] [∀ i, Finite (Y i)]
  {r : ∀ i, X i × Y i → Prop} {d : ∀ i, X i → Prop}

/-- A full event has a point eventually if the carriers are eventually nonempty. -/
theorem UA.eventually_exists (hd : UA d) (hn : ∀ᶠ i in atTop, Nonempty (X i)) :
    ∀ᶠ i in atTop, ∃ x, d i x := by
  filter_upwards [Tendsto.eventually_lt_const (by norm_num : (0:ℝ) < 1) hd, hn] with i hi hne
  by_contra! h
  rw [rate_congr (q := fun _ ↦ True) (fun x ↦ iff_true_intro (h x)), rate_true] at hi
  exact lt_irrefl _ hi

/-- Explicit typical-row bound for a sequence of good-pair events. -/
theorem UA.fubini_sqrt (hr : UA r) : UA (fun i x ↦
    rate (fun y ↦ ¬r i (x,y)) ≤ Real.sqrt (rate (fun z ↦ ¬r i z))) := by
  apply UA.of_rate_le (e := fun i ↦ Real.sqrt (rate (fun z ↦ ¬r i z)))
  · simpa using Filter.Tendsto.sqrt hr
  · exact .of_forall fun i ↦ by simpa only [not_le] using rate_rows_gt_sqrt_le (fun z ↦ ¬r i z)

/-- On all but a vanishing fraction of rows the failure rate is uniformly `o(1)`. -/
theorem UA.fubini (hr : UA r) : ∃ ε : ℕ → ℝ, (∀ i, 0 ≤ ε i) ∧
    Tendsto ε atTop (𝓝 0) ∧ UA (fun i x ↦ rate (fun y ↦ ¬r i (x,y)) ≤ ε i) :=
  ⟨_, fun _ ↦ Real.sqrt_nonneg _, by simpa using Filter.Tendsto.sqrt hr, hr.fubini_sqrt⟩

/-- Choose one typical row at every order; nonemptiness is needed to supply
values of the section even at the first indices. -/
theorem UA.choose_row [∀ i, Nonempty (X i)] (hr : UA r) :
    ∃ a : ∀ i, X i, UA (fun i y ↦ r i (a i,y)) := by
  choose a ha using fun i ↦ exists_row_rate_le (fun z ↦ ¬r i z)
  exact ⟨a, UA.of_rate_le hr (.of_forall ha)⟩

/-- The row can also obey another full-measure condition. Handles hosts
which are empty at finitely many indices without asking for a total section. -/
theorem UA.eventually_exists_row (hr : UA r) (hd : UA d) (hn : ∀ᶠ i in atTop, Nonempty (X i)) :
    ∀ᶠ i in atTop, ∃ x, d i x ∧ rate (fun y ↦ ¬r i (x,y)) ≤ Real.sqrt (rate (fun z ↦ ¬r i z)) :=
  (hd.and hr.fubini_sqrt).eventually_exists hn

/-- Uniformly small errors on almost all rows suffice for a full pair event. -/
theorem UA.of_fubini {ε : ℕ → ℝ} (hε₀ : ∀ i, 0 ≤ ε i) (hε : Tendsto ε atTop (𝓝 0))
    (h : UA (fun i x ↦ rate (fun y ↦ ¬r i (x,y)) ≤ ε i)) : UA r := by
  let d (i : ℕ) (x : X i) := rate (fun y ↦ ¬r i (x,y)) ≤ ε i
  apply UA.of_rate_le (e := fun i ↦ rate (fun x ↦ ¬d i x) + ε i)
  · simpa only [add_zero] using Tendsto.add h hε
  · exact .of_forall fun i ↦ rate_prod_le_bad_add (fun z ↦ ¬r i z) (d i) (hε₀ i) (fun _ ↦ id)

end Typical

section ConditionalUA
variable {X : ℕ → Type*} [∀ i, Finite (X i)] {d p q : ∀ i, X i → Prop}

/-- Restrict to an almost-full subtype, even when some carriers are empty. -/
theorem UA.subtype (hp : UA p) (hd : UA d) : UA (fun i (x : Subtype (d i)) ↦ p i x.val) := by
  apply UA.of_rate_le (by simpa using Tendsto.add hp hd)
  exact .of_forall fun i ↦ rate_subtype_le_add (d i) (fun x ↦ ¬p i x)

theorem UA.subtype_of_rate_ge (hp : UA p) {c : ℝ} (hc : 0 < c) (hd : ∀ᶠ i in atTop, c ≤ rate (d i)) :
    UA (fun i (x : Subtype (d i)) ↦ p i x.val) := by
  apply UA.of_rate_le (e := fun i ↦ rate (fun x ↦ ¬p i x) / c)
  · simpa using Tendsto.div_const hp c
  · exact hd.mono fun i hi ↦ rate_subtype_le_div (d i) (fun x ↦ ¬p i x) hc hi

/-- An almost-sure statement on a conditioning subtype gives an implication
on the ambient carrier, even if the subtype has tiny mass or is empty. -/
theorem UA.imp_of_subtype (hp : UA (fun i (x : Subtype (d i)) ↦ p i x.val)) : UA (fun i x ↦ d i x → p i x) := by
  apply UA.of_rate_le hp
  apply Filter.Eventually.of_forall
  intro i
  rw [show (fun x ↦ ¬(d i x → p i x)) = (fun x ↦ d i x ∧ ¬p i x) by ext; simp, rate_and_eq_mul_subtype]
  exact mul_le_of_le_one_left (rate_nonneg _) (rate_le_one _)

theorem UA.of_subtype (hd : UA d) (hp : UA (fun i (x : Subtype (d i)) ↦ p i x.val)) :
    UA (fun i x ↦ d i x ∧ p i x) := (hd.and hp.imp_of_subtype).mono (fun _ _ h ↦ ⟨h.1,h.2 h.1⟩)

/-- UA equivalences can be used for rewriting events without pointwise equality. -/
theorem UA.iff (h : UA (fun i x ↦ p i x ↔ q i x)) : UA p ↔ UA q :=
  ⟨(h.mono (fun _ _ ↦ Iff.mp)).mp, (h.mono (fun _ _ ↦ Iff.mpr)).mp⟩

/-- On eventually nonempty carriers, full measure also means the *good* rate tends to one. -/
theorem ua_iff_rate_tendsto_one (hn : ∀ᶠ i in atTop, Nonempty (X i)) :
    UA p ↔ Tendsto (fun i ↦ rate (p i)) atTop (𝓝 1) := by
  have he : (fun i ↦ rate (fun x ↦ ¬p i x)) =ᶠ[atTop] (fun i ↦ 1 - rate (p i)) :=
    hn.mono fun i hi ↦ rate_not (p i)
  constructor
  · intro h
    have hn' := (tendsto_const_nhds (x := (1:ℝ))).sub (Tendsto.congr' he h)
    simpa only [sub_sub_cancel, sub_zero] using hn'
  · intro h
    apply Tendsto.congr' he.symm
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub h

theorem UA.choose_point [∀ i, Nonempty (X i)] (hp : UA p) : ∃ a : ∀ i, X i, ∀ᶠ i in atTop, p i (a i) := by
  let a i := if h : ∃ x, p i x then h.choose else Classical.arbitrary (X i)
  exact ⟨a, (hp.eventually_exists (.of_forall (fun i ↦ inferInstance))).mono (fun i hi ↦ by simpa [a, hi] using hi.choose_spec)⟩

/-- Both typicality and an extra full constraint can be imposed on the selected row sequence. -/
theorem UA.choose_row_with {Y : ℕ → Type*} [∀ i, Finite (Y i)] [∀ i, Nonempty (X i)]
    {r : ∀ i, X i × Y i → Prop} (hr : UA r) (hd : UA d) :
    ∃ a : ∀ i, X i, (∀ᶠ i in atTop, d i (a i)) ∧ UA (fun i y ↦ r i (a i,y)) := by
  obtain ⟨a, ha⟩ := (hd.and hr.fubini_sqrt).choose_point
  refine ⟨a, ha.mono (fun _ hi ↦ hi.1), UA.of_rate_le ?_ (ha.mono (fun _ hi ↦ hi.2))⟩
  simpa using Filter.Tendsto.sqrt hr

end ConditionalUA

end Erdos713Partial.Prism
