import Submission.Rate

/-!
# Combining finite observations

We use concatenation, an explicit choice between two code books, and
constant-length observations. All lengths here are real, not rounded.
-/

open MeasureTheory Set
noncomputable section
namespace HN.Harm.Book

variable {Ω Λ : Type} [MeasurableSpace Ω] [MeasurableSpace Λ]

lemma price_nonneg (B : Book Ω) (x : Ω) : 0 ≤ B.price x := B.nonneg _

lemma measurable_price (B : Book Ω) : Measurable B.price := by
  let _ : MeasurableSpace B.Tag := ⊤
  let _ : MeasurableSingletonClass B.Tag := ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  have hm : Measurable B.tag := measurable_to_countable fun y => B.meas (B.tag y)
  exact (measurable_of_countable B.cost).comp hm

lemma integrable (B : Book Ω) (μ : Measure Ω) [IsFiniteMeasure μ] : Integrable B.price μ := by
  obtain ⟨c,hc⟩ := (finite_range (fun t => ‖B.cost t‖)).bddAbove
  exact .of_bound B.measurable_price.aestronglyMeasurable c (.of_forall fun x => hc ⟨B.tag x,rfl⟩)

def pull (B : Book Λ) (f : Ω → Λ) (hf : Measurable f) : Book Ω where
  Tag := B.Tag
  tag := fun x => B.tag (f x)
  meas := fun t => (B.meas t).preimage hf
  cost := B.cost
  nonneg := B.nonneg
  kraft := B.kraft

lemma pull_price (B : Book Λ) (f : Ω → Λ) (hf : Measurable f) (x : Ω) :
    (B.pull f hf).price x = B.price (f x) := rfl

def pair (B C : Book Ω) : Book Ω where
  Tag := B.Tag × C.Tag
  tag := fun x => (B.tag x, C.tag x)
  meas := by
    rintro ⟨t,s⟩
    simp only [Prod.mk.injEq]
    exact (B.meas t).inter (C.meas s)
  cost := fun t => B.cost t.1 + C.cost t.2
  nonneg := fun t => add_nonneg (B.nonneg _) (C.nonneg _)
  kraft := by
    rw [Fintype.sum_prod_type]
    simp only [neg_add, Real.exp_add]
    rw [← Fintype.sum_mul_sum]
    exact mul_le_one₀ B.kraft (by positivity) C.kraft

lemma pair_tag {B C : Book Ω} {x y : Ω} :
    (B.pair C).tag x = (B.pair C).tag y ↔ B.tag x = B.tag y ∧ C.tag x = C.tag y :=
  Prod.mk.injEq .. |>.to_iff

lemma pair_price (B C : Book Ω) (x : Ω) : (B.pair C).price x = B.price x + C.price x := rfl

/-- Concatenation of a finite family of observations. -/
def many {ι : Type} [Fintype ι] [DecidableEq ι] (B : ι → Book Ω) : Book Ω where
  Tag := ∀ i, (B i).Tag
  tag := fun x i => (B i).tag x
  meas := by
    intro t
    simp only [funext_iff, ofPred_forall]
    exact .iInter fun i => (B i).meas (t i)
  cost := fun t => ∑ i, (B i).cost (t i)
  nonneg := fun _ => Finset.sum_nonneg fun i _ => (B i).nonneg _
  kraft := by
    simp only [← Finset.sum_neg_distrib, Real.exp_sum]
    rw [← Fintype.prod_sum (fun i t => Real.exp (-(B i).cost t))]
    exact Finset.prod_le_one (fun _ _ => by positivity) (fun i _ => (B i).kraft)

lemma many_tag {ι : Type} [Fintype ι] [DecidableEq ι] {B : ι → Book Ω} {x y : Ω} :
    (many B).tag x = (many B).tag y ↔ ∀ i, (B i).tag x = (B i).tag y := funext_iff

lemma many_price {ι : Type} [Fintype ι] [DecidableEq ι] (B : ι → Book Ω) (x : Ω) :
    (many B).price x = ∑ i, (B i).price x := rfl

/-- Choosing one of two alphabets costs one extra bit. -/
def either (E : Set Ω) (hE : MeasurableSet E) (B C : Book Ω) : Book Ω := by
  classical
  exact {
    Tag := B.Tag ⊕ C.Tag
    tag := fun x => if x ∈ E then Sum.inl (B.tag x) else Sum.inr (C.tag x)
    meas := by
      rintro (t|t)
      · convert hE.inter (B.meas t) using 1
        ext x
        by_cases h : x ∈ E <;> simp [h]
      · convert hE.compl.inter (C.meas t) using 1
        ext x
        by_cases h : x ∈ E <;> simp [h]
    cost := fun t => Sum.elim B.cost C.cost t + Real.log 2
    nonneg := by
      rintro (t|t)
      · exact add_nonneg (B.nonneg _) (Real.log_nonneg (by norm_num))
      · exact add_nonneg (C.nonneg _) (Real.log_nonneg (by norm_num))
    kraft := by
      rw [Fintype.sum_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr, neg_add, Real.exp_add,
        Real.exp_neg (Real.log _), Real.exp_log (two_pos : (0:ℝ) < 2), ← Finset.sum_mul]
      linarith only [B.kraft, C.kraft] }

lemma either_tag {E : Set Ω} {hE : MeasurableSet E} {B C : Book Ω} {x y : Ω}
    (h : (either E hE B C).tag x = (either E hE B C).tag y) :
    (x ∈ E ∧ y ∈ E ∧ B.tag x = B.tag y) ∨ (x ∉ E ∧ y ∉ E ∧ C.tag x = C.tag y) := by
  classical
  by_cases hx : x ∈ E <;> by_cases hy : y ∈ E <;> simp [either,hx,hy] at h ⊢ <;> exact h

lemma either_price {E : Set Ω} (hE : MeasurableSet E) (B C : Book Ω) (x : Ω) :
    (either E hE B C).price x ≤ B.price x + Real.log 2 + Eᶜ.indicator C.price x := by
  classical
  have := B.price_nonneg x
  by_cases hx : x ∈ E <;> simp [price,either,hx] at *
  linarith

/-- An observation with uniform description length. -/
def flat {T : Type} [Fintype T] [Nonempty T] (f : Ω → T)
    (hf : ∀ t, MeasurableSet {x | f x = t}) : Book Ω where
  Tag := T
  tag := f
  meas := hf
  cost := fun _ => Real.log (Fintype.card T)
  nonneg := fun _ => Real.log_nonneg (by exact_mod_cast Fintype.card_pos (α := T))
  kraft := by
    have h : 0 < (Fintype.card T : ℝ) := by exact_mod_cast Fintype.card_pos
    simp [Real.exp_neg, Real.exp_log h, nsmul_eq_mul]

end HN.Harm.Book
