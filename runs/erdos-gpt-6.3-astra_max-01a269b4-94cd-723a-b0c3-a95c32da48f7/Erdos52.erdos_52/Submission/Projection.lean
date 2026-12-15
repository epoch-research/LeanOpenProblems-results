import Submission.Fiber

/-!
# A local bound on the loss of information in a family of projections

Within a fiber of one of the projections, changing a label pair must change
both labels. Also, two distinct label pairs may collide for at most one
parameter. These are exactly the properties of `a,b ↦ ra+b` at distinct
nonzero slopes `r` in a field.
-/

open Real Finset

noncomputable section

namespace Erdos52.Fiber

variable {α β : Type*}

section
variable [DecidableEq β]

def prob (A : Finset α) (f : α → β) (i : β) : ℝ :=
  ((A.filter fun x ↦ f x = i).card : ℝ) / A.card

def tick (A : Finset α) (f : α → β) (x : α) :=
  -log (prob A f (f x))

lemma prob_pos {A : Finset α} {f : α → β} {i : β} (hi : i ∈ A.image f) :
    0 < prob A f i := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
  exact div_pos (part_pos f hx) (by exact_mod_cast card_pos.mpr ⟨x,hx⟩)

lemma prob_nonneg (A : Finset α) (f : α → β) (i : β) : 0 ≤ prob A f i := by
  unfold prob; positivity

lemma sum_prob {A : Finset α} (f : α → β) (ha : A.Nonempty) :
    ∑ i ∈ A.image f, prob A f i = 1 := by
  have he := card_eq_sum_card_fiberwise (f := f) (s := A) (t := A.image f)
    (fun x hx ↦ mem_image_of_mem f hx)
  have hp : (0 : ℝ) < A.card := by exact_mod_cast ha.card_pos
  unfold prob
  rw [← sum_div, ← Nat.cast_sum, ← he, div_self hp.ne']

lemma tick_nonneg {A : Finset α} (f : α → β) {x : α} (hx : x ∈ A) : 0 ≤ tick A f x := by
  apply neg_nonneg.mpr
  apply log_nonpos (prob_nonneg ..)
  exact (div_le_one (by exact_mod_cast (card_pos.mpr ⟨x,hx⟩))).mpr (by
    exact_mod_cast card_filter_le A (fun y ↦ f y = f x))

lemma sum_tick (A : Finset α) (f : α → β) :
    ∑ x ∈ A, tick A f x = info A f := by
  refine sum_congr rfl fun x hx ↦ ?_
  change -log ((part A f x).card / (A.card : ℝ)) = _
  rw [log_div (part_pos f hx).ne' (by exact_mod_cast (card_pos.mpr ⟨x,hx⟩).ne'), neg_sub]

end

def both (f : α → ℤ) (g : β → ℤ) (x : α × β) := (f x.1, g x.2)

lemma image_both (A : Finset α) (B : Finset β) (f : α → ℤ) (g : β → ℤ) :
    (A ×ˢ B).image (both f g) = (A.image f) ×ˢ (B.image g) := by
  ext ⟨i,j⟩
  simp [both]
  aesop

lemma prob_both (A : Finset α) (B : Finset β) (f : α → ℤ) (g : β → ℤ) (i j : ℤ) :
    prob (A ×ˢ B) (both f g) (i,j) = prob A f i * prob B g j := by
  have h : ((A ×ˢ B).filter fun t ↦ both f g t = (i,j)) =
      (A.filter fun x ↦ f x = i) ×ˢ (B.filter fun y ↦ g y = j) := by
    ext; simp [both]; tauto
  simp only [prob, h, card_product, Nat.cast_mul, div_mul_div_comm]

lemma tick_both {A : Finset α} {B : Finset β} (f : α → ℤ) (g : β → ℤ)
    {x : α} {y : β} (hx : x ∈ A) (hy : y ∈ B) :
    tick (A ×ˢ B) (both f g) (x,y) = tick A f x + tick B g y := by
  simp only [tick]
  change -log (prob (A ×ˢ B) (both f g) (f x,g y)) = _
  rw [prob_both, log_mul (prob_pos (mem_image_of_mem f hx)).ne'
    (prob_pos (mem_image_of_mem g hy)).ne', neg_add]

lemma info_both (A : Finset α) (B : Finset β) (f : α → ℤ) (g : β → ℤ) :
    info (A ×ˢ B) (both f g) = B.card * info A f + A.card * info B g := by
  simp only [← sum_tick]
  rw [sum_product]
  calc
    _ = ∑ x ∈ A, ∑ y ∈ B, (tick A f x + tick B g y) := by
      exact sum_congr rfl fun x hx ↦ sum_congr rfl fun y hy ↦ tick_both f g hx hy
    _ = _ := by simp [sum_add_distrib, mul_sum]

namespace Local

variable (S : ℝ) (p q : ℤ → ℝ)

def heavy (t : ℤ × ℤ) : Prop := -log (p t.1) ≤ S ∧ -log (q t.2) ≤ S

open scoped Classical in
def good (I : Finset (ℤ × ℤ)) := I.filter (heavy S p q)

@[simp] lemma mem_good {I : Finset (ℤ × ℤ)} {t : ℤ × ℤ} :
    t ∈ good S p q I ↔ t ∈ I ∧ heavy S p q t := by simp [good]

def joint (t : ℤ × ℤ) := p t.1 * q t.2

def tail (I : Finset (ℤ × ℤ)) := ∑ t ∈ I \ good S p q I, joint p q t

def rival (W : Finset (ℤ × ℤ)) (t : ℤ × ℤ) := ∃ u ∈ good S p q W, u ≠ t

open scoped Classical in
def weight (W : Finset (ℤ × ℤ)) (t : ℤ × ℤ) : ℝ :=
  if rival S p q W t then joint p q t else
  if heavy S p q t then 1 else (p t.1 + q t.2) / 2

variable {S p q} {I J : Finset ℤ} {W : Finset (ℤ × ℤ)}

lemma weight_pos {t : ℤ × ℤ} (hp : 0 < p t.1) (hq : 0 < q t.2) :
    0 < weight S p q W t := by
  unfold weight joint
  split_ifs <;> positivity

lemma weight_good (t : ℤ × ℤ) (h : t ∈ W) (ht : heavy S p q t)
    (hp : ∀ i ∈ I, 0 < p i) (hq : ∀ j ∈ J, 0 < q j)
    (sp : ∑ i ∈ I, p i = 1) (sq : ∑ j ∈ J, q j = 1)
    (hw : W ⊆ I ×ˢ J) :
    (∑ u ∈ good S p q W, weight S p q W u) ≤ 1 := by
  by_cases hc : rival S p q W t
  · obtain ⟨v,hv,hn⟩ := hc
    calc
      _ = ∑ u ∈ good S p q W, joint p q u := by
        refine sum_congr rfl fun u hu ↦ ?_
        have : rival S p q W u := by
          by_cases he : t = u
          · exact ⟨v,hv,he ▸ hn⟩
          · exact ⟨t,(mem_good ..).mpr ⟨h,ht⟩,he⟩
        rw [weight, if_pos this]
      _ ≤ ∑ u ∈ I ×ˢ J, joint p q u := by
        refine sum_le_sum_of_subset_of_nonneg (fun u hu ↦ hw ((mem_good ..).mp hu).1)
          fun ⟨i,j⟩ hij _ ↦ ?_
        exact (mul_pos (hp i (mem_product.mp hij).1) (hq j (mem_product.mp hij).2)).le
      _ = 1 := by rw [sum_product]; simp [joint, ← mul_sum, sq, sp]
  · have hg : good S p q W = {t} := by
      ext u
      rw [mem_singleton]
      exact ⟨fun hu ↦ Classical.byContradiction fun he ↦ hc ⟨u,hu,he⟩,
        fun he ↦ he ▸ (mem_good ..).mpr ⟨h,ht⟩⟩
    rw [hg, sum_singleton, weight, if_neg hc, if_pos ht]

lemma sum_weight (hp : ∀ i ∈ I, 0 < p i) (hq : ∀ j ∈ J, 0 < q j)
    (sp : ∑ i ∈ I, p i = 1) (sq : ∑ j ∈ J, q j = 1)
    (hw : W ⊆ I ×ˢ J) (h₁ : Set.InjOn (Prod.fst : ℤ × ℤ → ℤ) ↑W) (h₂ : Set.InjOn (Prod.snd : ℤ × ℤ → ℤ) ↑W) :
    (∑ u ∈ W, weight S p q W u) ≤ 1 + tail S p q (I ×ˢ J) := by
  by_cases hn : (good S p q W).Nonempty
  · obtain ⟨t,ht⟩ := hn
    have h := (mem_good ..).mp ht
    rw [← sum_sdiff (show good S p q W ⊆ W from fun u hu ↦ ((mem_good ..).mp hu).1), add_comm]
    refine add_le_add (weight_good t h.1 h.2 hp hq sp sq hw) ?_
    calc
      _ = ∑ u ∈ W \ good S p q W, joint p q u := by
        refine sum_congr rfl fun u hu ↦ ?_
        have : rival S p q W u := ⟨t,ht,fun he ↦ (mem_sdiff.mp hu).2 (he ▸ ht)⟩
        rw [weight, if_pos this]
      _ ≤ tail S p q (I ×ˢ J) := by
        apply sum_le_sum_of_subset_of_nonneg
        · simp only [subset_iff, mem_sdiff, mem_good]
          grind
        · intro u hu _
          have hmem := mem_product.mp (mem_sdiff.mp hu).1
          exact (mul_pos (hp _ hmem.1) (hq _ hmem.2)).le
  · have e : good S p q W = ∅ := not_nonempty_iff_eq_empty.mp hn
    have hwt (u) (hu : u ∈ W) : weight S p q W u = (p u.1 + q u.2) / 2 := by
      have hn : ¬heavy S p q u := by
        intro h
        have := (mem_good ..).mpr ⟨hu,h⟩
        simp [e] at this
      simp [weight, rival, e, hn]
    rw [sum_congr rfl hwt, ← sum_div, sum_add_distrib]
    have h₃ : (∑ u ∈ W, p u.1) ≤ 1 := by
      rw [← sum_image h₁, ← sp]
      exact sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr fun u hu ↦
        (mem_product.mp (hw hu)).1) fun i hi _ ↦ (hp i hi).le
    have h₄ : (∑ u ∈ W, q u.2) ≤ 1 := by
      rw [← sum_image h₂, ← sq]
      exact sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr fun u hu ↦
        (mem_product.mp (hw hu)).2) fun i hi _ ↦ (hq i hi).le
    have h₅ : 0 ≤ tail S p q (I ×ˢ J) := by
      refine sum_nonneg fun u hu ↦ ?_
      have hmem := mem_product.mp (mem_sdiff.mp hu).1
      exact (mul_pos (hp _ hmem.1) (hq _ hmem.2)).le
    linarith

lemma neg_log_weight {t : ℤ × ℤ} (hs : 0 < S)
    (hp : 0 < p t.1) (hq : 0 < q t.2) (hp' : p t.1 ≤ 1) (hq' : q t.2 ≤ 1) :
    let a := -log (p t.1);
    let b := -log (q t.2);
    -log (weight S p q W t) ≤
      (a + b + 2 * a * b) / S + (@ite ℝ (rival S p q W t) (Classical.propDecidable _) (a + b) 0) := by
  classical
  intro a b
  have ha : 0 ≤ a := neg_nonneg.mpr (log_nonpos hp.le hp')
  have hb : 0 ≤ b := neg_nonneg.mpr (log_nonpos hq.le hq')
  have hab : 0 ≤ (a + b + 2 * a * b) / S := by positivity
  rw [weight]
  split_ifs with hr hh
  · rw [joint, log_mul hp.ne' hq.ne', neg_add]
    exact le_add_of_nonneg_left hab
  · rw [log_one, neg_zero, add_zero]; exact hab
  · rw [add_zero]
    have h₂ : log 2 ≤ 1 := by linarith [log_two_lt_d9]
    have h' : -log ((p t.1 + q t.2) / 2) ≤ 1 - log (p t.1 + q t.2) := by
      rw [log_div (by positivity) (by norm_num)]
      linarith
    apply h'.trans
    have he : S < a ∨ S < b := by
      change ¬ (a ≤ S ∧ b ≤ S) at hh
      exact not_and_or.mp hh |>.imp lt_of_not_ge lt_of_not_ge
    apply (le_div_iff₀ hs).mpr
    rcases he with he | he
    · have hlog : -log (p t.1 + q t.2) ≤ b :=
        neg_le_neg (log_le_log hq (le_add_of_nonneg_left hp.le))
      nlinarith [mul_le_mul_of_nonneg_right hlog hs.le]
    · have hlog : -log (p t.1 + q t.2) ≤ a :=
        neg_le_neg (log_le_log hp (le_add_of_nonneg_right hq.le))
      nlinarith [mul_le_mul_of_nonneg_right hlog hs.le]

lemma card_good (S : ℝ) (hp : ∀ i ∈ I, 0 < p i) (hq : ∀ j ∈ J, 0 < q j)
    (sp : ∑ i ∈ I, p i = 1) (sq : ∑ j ∈ J, q j = 1) :
    ((good S p q (I ×ˢ J)).card : ℝ) ≤ exp (2*S) := by
  have he : (∑ t ∈ I ×ˢ J, joint p q t) = 1 := by
    rw [sum_product]; simp [joint, ← mul_sum, sq, sp]
  apply (mul_le_mul_iff_left₀ (exp_pos (-(2*S)))).mp
  rw [← exp_add, add_neg_cancel, exp_zero]
  calc
    _ = ∑ _ ∈ good S p q (I ×ˢ J), exp (-(2*S)) := by simp [mul_comm]
    _ ≤ ∑ t ∈ good S p q (I ×ˢ J), joint p q t := by
      refine sum_le_sum fun t ht ↦ ?_
      have hm := mem_product.mp ((mem_good ..).mp ht).1
      have hv : -log (p t.1) ≤ S ∧ -log (q t.2) ≤ S := ((mem_good ..).mp ht).2
      have hlog : -(2*S) ≤ log (p t.1) + log (q t.2) := by linarith
      have h := exp_le_exp.mpr hlog
      rwa [exp_add, exp_log (hp _ hm.1), exp_log (hq _ hm.2)] at h
    _ ≤ ∑ t ∈ I ×ˢ J, joint p q t := by
      refine sum_le_sum_of_subset_of_nonneg (fun t ht ↦ ((mem_good ..).mp ht).1) fun t ht _ ↦ ?_
      exact (mul_pos (hp _ (mem_product.mp ht).1) (hq _ (mem_product.mp ht).2)).le
    _ = _ := he

end Local

section
variable [DecidableEq β]

lemma prob_le_one (A : Finset α) (f : α → β) (i : β) : prob A f i ≤ 1 := by
  rcases A.eq_empty_or_nonempty with rfl|hn
  · simp [prob]
  exact (div_le_one (by exact_mod_cast hn.card_pos)).mpr (by
    exact_mod_cast card_filter_le A (fun y ↦ f y = i))

lemma weighted (A : Finset α) (f : α → β) (w : β → ℝ) :
    (A.card : ℝ) * (∑ i ∈ A.image f, prob A f i * w i) = ∑ x ∈ A, w (f x) := by
  rcases A.eq_empty_or_nonempty with rfl|hn
  · simp
  rw [mul_sum]
  refine sum_image' _ fun x _ ↦ ?_
  have hp : (0 : ℝ) < A.card := by exact_mod_cast hn.card_pos
  rw [← mul_assoc, prob, mul_div_cancel₀ _ hp.ne']
  symm
  calc
    _ = ∑ _y ∈ A with f _y = f x, w (f x) := by
      exact sum_congr rfl fun _ hy ↦ congrArg w (mem_filter.mp hy).2
    _ = _ := by simp
end

namespace Local
variable {S : ℝ} {A : Finset α} {B : Finset β}

lemma tail_le (hs : 0 < S) (A : Finset α) (B : Finset β) (f : α → ℤ) (g : β → ℤ) :
    ((A ×ˢ B).card : ℝ) * tail S (prob A f) (prob B g) (A.image f ×ˢ B.image g) ≤
      info (A ×ˢ B) (both f g) / S := by
  classical
  let w (t : ℤ × ℤ) : ℝ := if heavy S (prob A f) (prob B g) t then 0 else 1
  have e : tail S (prob A f) (prob B g) (A.image f ×ˢ B.image g) =
      ∑ t ∈ (A ×ˢ B).image (both f g), prob (A ×ˢ B) (both f g) t * w t := by
    rw [image_both, tail]
    have : A.image f ×ˢ B.image g \ good S (prob A f) (prob B g) (A.image f ×ˢ B.image g) =
        (A.image f ×ˢ B.image g).filter fun t ↦ ¬heavy S (prob A f) (prob B g) t := by
      ext; simp only [mem_sdiff, mem_good, mem_filter]; tauto
    rw [this, sum_filter]
    refine sum_congr rfl fun ⟨i,j⟩ _ ↦ ?_
    simp [prob_both, w, joint]
  rw [e, weighted, ← sum_tick, sum_div]
  refine sum_le_sum fun ⟨x,y⟩ hxy ↦ ?_
  obtain ⟨hx,hy⟩ := mem_product.mp hxy
  rw [tick_both f g hx hy]
  have ha := tick_nonneg f hx
  have hb := tick_nonneg g hy
  dsimp only [w]
  split
  · positivity
  · rename_i h
    change ¬(tick A f x ≤ S ∧ tick B g y ≤ S) at h
    rw [one_le_div hs]
    by_contra!; exact h ⟨by linarith, by linarith⟩

end Local

/-- The two incidence properties needed for suppressing uncertainty
about the label pair. -/
structure Pencil (R : Finset ℤ) (A : Finset α) (B : Finset β)
    (f : α → ℤ) (g : β → ℤ) (F : ℤ → α × β → ℤ) : Prop where
  equiv : ∀ r ∈ R, ∀ x ∈ A ×ˢ B, ∀ y ∈ A ×ˢ B, F r x = F r y →
    (f x.1 = f y.1 ↔ g x.2 = g y.2)
  unique : ∀ r ∈ R, ∀ s ∈ R, ∀ x ∈ A ×ˢ B, ∀ y ∈ A ×ˢ B, ∀ z ∈ A ×ˢ B,
    F r x = F r y → F s x = F s z → both f g y = both f g z → both f g y ≠ both f g x → r = s

namespace Local
variable {S : ℝ} {A : Finset α} {B : Finset β} {R : Finset ℤ}
    {f : α → ℤ} {g : β → ℤ} {F : ℤ → α × β → ℤ}

def labels (A : Finset α) (B : Finset β) (f : α → ℤ) (g : β → ℤ)
    (F : ℤ → α × β → ℤ) (r t : ℤ) :=
  ((A ×ˢ B).filter (fun x ↦ F r x = t)).image (both f g)

lemma mem_labels {r t : ℤ} {v : ℤ × ℤ} :
    v ∈ labels A B f g F r t ↔ ∃ x ∈ A ×ˢ B, F r x = t ∧ both f g x = v := by
  simp only [labels, mem_image, mem_filter, and_assoc]

lemma labels_le (A : Finset α) (B : Finset β) (f : α → ℤ) (g : β → ℤ)
    (F : ℤ → α × β → ℤ) (r t : ℤ) : labels A B f g F r t ⊆ A.image f ×ˢ B.image g := by
  rw [← image_both]; exact image_mono _ (filter_subset ..)

lemma labels_equiv (hF : Pencil R A B f g F) {r t : ℤ} (hr : r ∈ R)
    {u v : ℤ × ℤ} (hu : u ∈ labels A B f g F r t) (hv : v ∈ labels A B f g F r t) :
    u.1 = v.1 ↔ u.2 = v.2 := by
  obtain ⟨x,hx,he,rfl⟩ := mem_labels.mp hu
  obtain ⟨y,hy,he',rfl⟩ := mem_labels.mp hv
  exact hF.equiv r hr x hx y hy (he.trans he'.symm)

open scoped Classical in
lemma count_rivals (hF : Pencil R A B f g F) (S : ℝ) {x : α × β} (hx : x ∈ A ×ˢ B) :
    ((R.filter fun r ↦ rival S (prob A f) (prob B g)
      (labels A B f g F r (F r x)) (both f g x)).card : ℝ) ≤ exp (2*S) := by
  classical
  have ha : A.Nonempty := ⟨_,(mem_product.mp hx).1⟩
  have hb : B.Nonempty := ⟨_,(mem_product.mp hx).2⟩
  refine le_trans ?_ (card_good S (fun _ ↦ prob_pos) (fun _ ↦ prob_pos) (sum_prob f ha) (sum_prob g hb))
  apply Nat.cast_le.mpr
  let W r := labels A B f g F r (F r x)
  let U := R.filter fun r ↦ rival S (prob A f) (prob B g) (W r) (both f g x)
  have h (r : ℤ) (hr : r ∈ U) : ∃ u ∈ good S (prob A f) (prob B g) (W r), u ≠ both f g x :=
    (mem_filter.mp hr).2
  choose! a ha using h
  refine card_le_card_of_injOn a ?_ ?_
  · intro r hr
    have hu := (mem_good ..).mp (ha r hr).1
    exact (mem_good ..).mpr ⟨labels_le _ _ _ _ _ _ _ hu.1,hu.2⟩
  · intro r hr s hs he
    obtain ⟨y,hy,ey,ey'⟩ := mem_labels.mp ((mem_good ..).mp (ha r hr).1).1
    obtain ⟨z,hz,ez,ez'⟩ := mem_labels.mp ((mem_good ..).mp (ha s hs).1).1
    exact hF.unique r (mem_filter.mp hr).1 s (mem_filter.mp hs).1 x hx y hy z hz ey.symm ez.symm
      (ey'.trans (he.trans ez'.symm)) (ey' ▸ (ha r hr).2)

lemma avg_loss (hF : Pencil R A B f g F) (hs : 0 < S) {x : α × β} (hx : x ∈ A ×ˢ B) :
    (∑ r ∈ R, -log (weight S (prob A f) (prob B g) (labels A B f g F r (F r x)) (both f g x))) ≤
      (R.card : ℝ) * ((tick A f x.1 + tick B g x.2 + 2 * tick A f x.1 * tick B g x.2) / S) +
      exp (2*S) * (tick A f x.1 + tick B g x.2) := by
  classical
  obtain ⟨ha,hb⟩ := mem_product.mp hx
  let a := tick A f x.1
  let b := tick B g x.2
  have hab : 0 ≤ a + b := add_nonneg (tick_nonneg _ ha) (tick_nonneg _ hb)
  let H r := rival S (prob A f) (prob B g) (labels A B f g F r (F r x)) (both f g x)
  calc
    _ ≤ ∑ r ∈ R, ((a + b + 2*a*b) / S + if H r then a+b else 0) := by
      refine sum_le_sum fun r _ ↦ ?_
      exact neg_log_weight (t := both f g x) hs (prob_pos (mem_image_of_mem f ha))
        (prob_pos (mem_image_of_mem g hb)) (prob_le_one ..) (prob_le_one ..)
    _ ≤ _ := by
      rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (count_rivals hF S hx) hab)

lemma loss_one (hF : Pencil R A B f g F) (hs : 0 < S) {r : ℤ} (hr : r ∈ R) :
    gain (A ×ˢ B) (F r) (both f g) ≤ info (A ×ˢ B) (both f g) / S +
      ∑ x ∈ A ×ˢ B, -log (weight S (prob A f) (prob B g) (labels A B f g F r (F r x)) (both f g x)) := by
  let w t := weight S (prob A f) (prob B g) (labels A B f g F r t)
  let d := tail S (prob A f) (prob B g) (A.image f ×ˢ B.image g)
  have hw : ∀ x ∈ A ×ˢ B, 0 < w (F r x) (both f g x) := by
    intro x hx
    obtain ⟨ha,hb⟩ := mem_product.mp hx
    exact weight_pos (prob_pos (mem_image_of_mem f ha)) (prob_pos (mem_image_of_mem g hb))
  have hd (x) (hx : x ∈ A ×ˢ B) : ∑ i ∈ labels A B f g F r (F r x), w (F r x) i ≤ 1 + d := by
    obtain ⟨ha,hb⟩ := mem_product.mp hx
    exact sum_weight (fun _ ↦ prob_pos) (fun _ ↦ prob_pos) (sum_prob f ⟨_,ha⟩) (sum_prob g ⟨_,hb⟩)
      (labels_le ..) (fun _ hu _ hv e ↦ Prod.ext e ((labels_equiv hF hr hu hv).mp e))
      (fun _ hu _ hv e ↦ Prod.ext ((labels_equiv hF hr hu hv).mpr e) e)
  apply le_trans (gain_le_weights (w := w) (d := fun _ ↦ d) hw hd)
  simp only [sub_eq_add_neg, sum_add_distrib, sum_const, nsmul_eq_mul]
  exact add_le_add (tail_le hs A B f g) le_rfl

end Local

variable {S : ℝ} {A : Finset α} {B : Finset β} {R : Finset ℤ}
    {f : α → ℤ} {g : β → ℤ} {F : ℤ → α × β → ℤ}

open Local

/-- The uncertainty about the pair of labels, given the value of the
projection and averaged over a pencil of projections. -/
theorem Pencil.loss (hF : Pencil R A B f g F) (hs : 0 < S) :
    (∑ r ∈ R, gain (A ×ˢ B) (F r) (both f g)) ≤
      (2 * R.card / S + exp (2*S)) * (B.card * info A f + A.card * info B g) +
      2 * R.card / S * (info A f * info B g) := by
  apply le_trans (sum_le_sum fun _ hr ↦ loss_one hF hs hr)
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, sum_comm]
  apply le_trans (add_le_add (le_refl _) (sum_le_sum fun _ hx ↦ avg_loss hF hs hx))
  have h₁ : (∑ x ∈ A ×ˢ B, (tick A f x.1 + tick B g x.2)) = info (A ×ˢ B) (both f g) := by
    rw [← sum_tick]
    exact sum_congr rfl fun ⟨_,_⟩ hx ↦ (tick_both f g (mem_product.mp hx).1 (mem_product.mp hx).2).symm
  have h₂ : (∑ x ∈ A ×ˢ B, 2 * tick A f x.1 * tick B g x.2) = 2 * (info A f * info B g) := by
    simp only [mul_assoc, ← mul_sum, ← sum_tick, sum_product, sum_mul_sum]
  rw [sum_add_distrib, ← mul_sum, ← sum_div, sum_add_distrib, ← mul_sum, h₁, h₂, info_both]
  exact le_of_eq (by ring)

lemma parts_card (A : Finset α) (f : α → ℤ) :
    (∑ i ∈ A.image f, ((A.filter fun x ↦ f x = i).card : ℝ)) = A.card := by
  rw [← Nat.cast_sum, ← card_eq_sum_card_fiberwise (fun _ hx ↦ mem_image_of_mem f hx)]

lemma gain_both (A : Finset α) (B : Finset β) (a f : α → ℤ) (b g : β → ℤ) :
    gain (A ×ˢ B) (both a b) (both f g) = B.card * gain A a f + A.card * gain B b g := by
  rw [← sum_info_fiberwise, image_both, sum_product]
  have e (i j : ℤ) : ((A ×ˢ B).filter fun t ↦ both a b t = (i,j)) =
      (A.filter fun x ↦ a x = i) ×ˢ (B.filter fun y ↦ b y = j) := by
    ext; simp [both]; tauto
  simp only [e, info_both, sum_add_distrib, ← mul_sum, ← sum_mul, parts_card, sum_info_fiberwise]

theorem conditioned_loss {a : α → ℤ} {b : β → ℤ}
    (hF : ∀ i ∈ A.image a, ∀ j ∈ B.image b,
      Pencil R (A.filter fun x ↦ a x = i) (B.filter fun y ↦ b y = j) f g F)
    (hs : 0 < S) :
    (∑ r ∈ R, gain (A ×ˢ B) (pair (both a b) (F r)) (both f g)) ≤
      (2 * R.card / S + exp (2*S)) * (B.card * gain A a f + A.card * gain B b g) +
      2 * R.card / S * (gain A a f * gain B b g) := by
  have e (i j : ℤ) : ((A ×ˢ B).filter fun t ↦ both a b t = (i,j)) =
      (A.filter fun x ↦ a x = i) ×ˢ (B.filter fun y ↦ b y = j) := by
    ext; simp [both]; tauto
  simp only [gain_fiberwise, image_both, sum_product, e]
  rw [sum_comm]
  simp_rw [sum_comm (s := R)]
  apply le_trans (sum_le_sum fun i hi ↦ sum_le_sum fun j hj ↦ (hF i hi j hj).loss hs)
  simp only [sum_add_distrib, ← mul_sum, ← sum_mul, parts_card, sum_info_fiberwise]
  apply le_of_eq
  ring

/-- Relative loss bound when at least one of the two labels has a bounded
average conditional entropy. -/
theorem loss_small {a : α → ℤ} {b : β → ℤ} {T δ : ℝ}
    (hF : ∀ i ∈ A.image a, ∀ j ∈ B.image b,
      Pencil R (A.filter fun x ↦ a x = i) (B.filter fun y ↦ b y = j) f g F)
    (ht : 0 ≤ T) (hs : 0 < S)
    (hδ : 2 * R.card / S * (1 + T) + exp (2*S) ≤ δ * R.card)
    (h : gain A a f ≤ T*A.card ∨ gain B b g ≤ T*B.card) :
    (∑ r ∈ R, gain (A ×ˢ B) (pair (both a b) (F r)) (both f g)) ≤
      δ * R.card * gain (A ×ˢ B) (both a b) (both f g) := by
  have hx := gain_nonneg A a f
  have hy := gain_nonneg B b g
  let I := B.card * gain A a f + A.card * gain B b g
  have hi : 0 ≤ I := by unfold I; positivity
  have hab : gain A a f * gain B b g ≤ T * I := by
    unfold I
    rcases h with h|h
    · nlinarith [mul_le_mul_of_nonneg_right h hy,
        show 0 ≤ T * B.card * gain A a f by positivity]
    · nlinarith [mul_le_mul_of_nonneg_left h hx,
        show 0 ≤ T * A.card * gain B b g by positivity]
  rw [gain_both]
  apply le_trans (conditioned_loss hF hs)
  apply le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hab (by positivity)))
  apply le_trans _ (mul_le_mul_of_nonneg_right hδ hi)
  unfold I; exact le_of_eq (by ring)

lemma choose_parameters {T δ : ℝ} (ht : 0 ≤ T) (hd : 0 < δ) :
    ∃ (S : ℝ) (M : ℕ), 0 < S ∧ 0 < M ∧ ∀ n : ℕ, M ≤ n →
      2 * n / S * (1 + T) + exp (2*S) ≤ δ * n := by
  let S := 4 * (1 + T) / δ
  have hs : 0 < S := by unfold S; positivity
  obtain ⟨M,hM⟩ := exists_nat_gt (2 * exp (2*S) / δ)
  have hm : (0 : ℝ) < M := lt_trans (by positivity) hM
  refine ⟨S,M,hs,by exact_mod_cast hm,?_⟩
  intro n hn
  have h : 2 * exp (2*S) < (n:ℝ) * δ :=
    (div_lt_iff₀ hd).mp (hM.trans_le (by exact_mod_cast hn))
  have he : 2 * n / S * (1 + T) = δ * n / 2 := by
    unfold S; field_simp; ring
  rw [he]; linarith

end Erdos52.Fiber
