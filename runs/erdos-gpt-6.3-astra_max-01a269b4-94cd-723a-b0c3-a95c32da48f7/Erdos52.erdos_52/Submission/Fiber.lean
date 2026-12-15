import Mathlib

/-!
# Information in a partition of a finite set

We use sums instead of averages: `gain A f g` is `A.card` times the entropy
of `g` given `f`, under the uniform distribution on `A`.
-/

open Finset Real

noncomputable section

namespace Erdos52.Fiber

variable {α β γ ι : Type*} [DecidableEq β] [DecidableEq γ] [DecidableEq ι]

def part (A : Finset α) (f : α → β) (x : α) : Finset α :=
  A.filter fun y ↦ f y = f x

def pair (f : α → β) (g : α → γ) (x : α) := (f x, g x)

def bill (A : Finset α) (f : α → β) (g : α → γ) (x : α) : ℝ :=
  log (part A f x).card - log (part A (pair f g) x).card

def gain (A : Finset α) (f : α → β) (g : α → γ) : ℝ :=
  ∑ x ∈ A, bill A f g x

def info (A : Finset α) (f : α → β) : ℝ :=
  ∑ x ∈ A, (log A.card - log (part A f x).card)

variable {A : Finset α} {x y : α} {f : α → β} {g : α → γ} {h : α → ι}

@[simp] lemma mem_part : y ∈ part A f x ↔ y ∈ A ∧ f y = f x := mem_filter

lemma part_self (f : α → β) (hx : x ∈ A) : x ∈ part A f x :=
  mem_part.mpr ⟨hx, rfl⟩

lemma part_pos (f : α → β) (hx : x ∈ A) : 0 < ((part A f x).card : ℝ) := by
  exact_mod_cast (card_pos.mpr ⟨x, part_self f hx⟩)

lemma part_eq (A : Finset α) (h : f x = f y) : part A f x = part A f y := by
  simp only [part, h]

lemma part_le (f : α → β) (g : α → γ) (A : Finset α) (x : α) :
    part A (pair f g) x ⊆ part A f x := by
  simp [subset_iff, pair]
  grind

lemma bill_eq (A : Finset α) (ef : f x = f y) (eg : g x = g y) :
    bill A f g x = bill A f g y := by
  unfold bill
  rw [part_eq A ef, part_eq A (show pair f g x = pair f g y from Prod.ext ef eg)]

lemma bill_nonneg (f : α → β) (g : α → γ) (hx : x ∈ A) :
    0 ≤ bill A f g x := by
  exact sub_nonneg.mpr (log_le_log (part_pos _ hx) (by exact_mod_cast card_le_card (part_le f g A x)))

lemma gain_nonneg (A : Finset α) (f : α → β) (g : α → γ) : 0 ≤ gain A f g :=
  sum_nonneg fun _ ↦ bill_nonneg f g

lemma gain_eq (A : Finset α) (f : α → β) (g : α → γ) :
    gain A f g = info A (pair f g) - info A f := by
  simp only [gain, info, bill, ← sum_sub_distrib]
  exact sum_congr rfl fun _ _ ↦ by ring

/-- Changing the names of classes does not affect information. -/
lemma info_congr (h : ∀ x ∈ A, ∀ y ∈ A, f x = f y ↔ g x = g y) :
    info A f = info A g := by
  refine sum_congr rfl fun x hx ↦ ?_
  have : part A f x = part A g x := by
    ext y
    simp only [mem_part]
    exact and_congr_right fun hy ↦ h y hy x hx
  rw [this]

lemma info_le (A : Finset α) (f : α → β) :
    info A f ≤ A.card * log A.card := by
  calc
    _ ≤ ∑ _ ∈ A, log A.card := by
      refine sum_le_sum fun x hx ↦ sub_le_self _ (log_nonneg ?_)
      exact_mod_cast card_pos.mpr ⟨x, part_self f hx⟩
    _ = _ := by simp

lemma info_inj (h : Set.InjOn f A) : info A f = A.card * log A.card := by
  classical
  calc
    _ = ∑ _ ∈ A, log A.card := by
      refine sum_congr rfl fun x hx ↦ ?_
      have : part A f x = {x} := by
        ext y
        rw [mem_part, mem_singleton]
        exact ⟨fun hy ↦ h hy.1 hx hy.2, by rintro rfl; exact ⟨hx, rfl⟩⟩
      simp [this]
    _ = _ := by simp

lemma info_const (A : Finset α) (b : β) : info A (fun _ ↦ b) = 0 := by
  simp [info, part]

lemma gain_of_const (A : Finset α) (b : β) (g : α → γ) :
    gain A (fun _ ↦ b) g = info A g := by
  rw [gain_eq, info_const, sub_zero]
  apply info_congr
  simp [pair]

lemma exp_neg_bill (f : α → β) (g : α → γ) (hx : x ∈ A) :
    exp (-bill A f g x) = (part A (pair f g) x).card / (part A f x).card := by
  rw [bill, neg_sub, exp_sub, exp_log (part_pos _ hx), exp_log (part_pos _ hx)]

lemma exp_bill (f : α → β) (g : α → γ) (hx : x ∈ A) :
    exp (bill A f g x) = (part A f x).card / (part A (pair f g) x).card := by
  rw [bill, exp_sub, exp_log (part_pos _ hx), exp_log (part_pos _ hx)]

/-- Sum one term for each class, using inverse class sizes. -/
lemma sum_by_class (A : Finset α) (g : α → γ) (w : γ → ℝ) :
    (∑ x ∈ A, w (g x) / (part A g x).card) = ∑ i ∈ A.image g, w i := by
  symm
  refine sum_image' _ fun x hx ↦ ?_
  change w (g x) = ∑ y ∈ part A g x, w (g y) / (part A g y).card
  rw [sum_congr (s₂ := part A g x) (g := fun _ ↦ w (g x) / (part A g x).card)
    rfl (by
      intro y hy
      have h := (mem_part.mp hy).2
      rw [part_eq A h, h])]
  rw [sum_const, nsmul_eq_mul, mul_div_cancel₀ _ (part_pos g hx).ne']

lemma part_part (f : α → β) (g : α → γ) (hy : y ∈ part A f x) :
    part (part A f x) g y = part A (pair f g) y := by
  have e := (mem_part.mp hy).2
  ext
  simp [pair, e, and_assoc]

/-- Finite relative entropy bound, with a possibly sub- or super-normalized
weight on the classes in each fiber. -/
lemma gain_le_weights {w : β → γ → ℝ} {d : β → ℝ}
    (hpos : ∀ x ∈ A, 0 < w (f x) (g x))
    (hsum : ∀ x ∈ A, (∑ i ∈ (part A f x).image g, w (f x) i) ≤ 1 + d (f x)) :
    gain A f g ≤ ∑ x ∈ A, (d (f x) - log (w (f x) (g x))) := by
  let F (x : α) := exp (bill A f g x) * w (f x) (g x)
  have h₁ : (∑ x ∈ A, F x) ≤ ∑ x ∈ A, (1 + d (f x)) := by
    apply le_of_sub_nonpos
    rw [← sum_sub_distrib, ← sum_fiberwise_of_maps_to (fun x hx ↦ mem_image_of_mem f hx)]
    refine sum_nonpos fun i hi ↦ ?_
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hi
    change (∑ y ∈ part A f x, (F y - (1 + d (f y)))) ≤ 0
    rw [sum_sub_distrib, sub_nonpos]
    calc
      _ = (part A f x).card * (∑ i ∈ (part A f x).image g, w (f x) i) := by
        rw [← sum_by_class, mul_sum]
        refine sum_congr rfl fun y hy ↦ ?_
        have e := mem_part.mp hy
        dsimp only [F]
        rw [exp_bill _ _ e.1, part_eq A e.2, part_part _ _ hy, e.2]
        ring
      _ ≤ (part A f x).card * (1 + d (f x)) :=
        mul_le_mul_of_nonneg_left (hsum _ hx) (by positivity)
      _ = _ := by
        rw [← nsmul_eq_mul, ← sum_const]
        exact sum_congr rfl fun y hy ↦ by rw [(mem_part.mp hy).2]
  apply le_of_sub_nonpos
  rw [gain, ← sum_sub_distrib]
  calc
    _ ≤ ∑ x ∈ A, (F x - (1 + d (f x))) := by
      refine sum_le_sum fun x hx ↦ ?_
      have h := log_le_sub_one_of_pos (show 0 < F x from mul_pos (exp_pos _) (hpos x hx))
      dsimp only [F] at h ⊢
      rw [log_mul (exp_pos _).ne' (hpos x hx).ne', log_exp] at h
      linarith
    _ ≤ 0 := by rw [sum_sub_distrib]; exact sub_nonpos.mpr h₁

lemma info_le_log_image (A : Finset α) (f : α → β) :
    info A f ≤ A.card * log (A.image f).card := by
  rcases A.eq_empty_or_nonempty with rfl | hn
  · simp [info]
  have hp : (0 : ℝ) < (A.image f).card := by exact_mod_cast (hn.image f).card_pos
  have h := gain_le_weights (A := A) (f := fun _ ↦ ()) (g := f)
    (w := fun _ _ ↦ ((A.image f).card : ℝ)⁻¹) (d := fun _ ↦ 0)
    (fun _ _ ↦ inv_pos.mpr hp) (by
      intro x hx
      simp [part, mul_inv_cancel₀ hp.ne'])
  rw [gain_of_const] at h
  simpa [log_inv] using h

lemma gain_fiberwise (A : Finset α) (f : α → β) (g : α → γ) (h : α → ι) :
    gain A (pair f g) h = ∑ i ∈ A.image f, gain (A.filter fun x ↦ f x = i) g h := by
  unfold gain
  rw [← sum_fiberwise_of_maps_to (fun x hx ↦ mem_image_of_mem f hx)]
  refine sum_congr rfl fun i hi ↦ sum_congr rfl fun y hy ↦ ?_
  obtain ⟨_,rfl⟩ := mem_filter.mp hy
  have e : part A (pair (pair f g) h) y = part A (pair f (pair g h)) y := by
    ext
    simp [pair, and_assoc]
  rw [bill, bill, e]
  have hy' := part_self f (mem_filter.mp hy).1
  change _ = log (part (part A f y) g y).card - log (part (part A f y) (pair g h) y).card
  rw [part_part f g hy', part_part f _ hy']

lemma sum_info_fiberwise (A : Finset α) (f : α → β) (g : α → γ) :
    ∑ i ∈ A.image f, info (A.filter fun x ↦ f x = i) g = gain A f g := by
  simp_rw [← gain_of_const _ () g]
  rw [← gain_fiberwise, gain_eq, gain_eq]
  congr 1 <;> apply info_congr <;> simp [pair]

lemma info_nonneg (A : Finset α) (f : α → β) : 0 ≤ info A f :=
  gain_of_const A () f ▸ gain_nonneg A (fun _ ↦ ()) f

lemma info_mono (h : ∀ x ∈ A, ∀ y ∈ A, g x = g y → f x = f y) :
    info A f ≤ info A g := by
  have e : info A (pair f g) = info A g := by
    apply info_congr
    exact fun x hx y hy ↦ ⟨fun hf ↦ (Prod.mk.inj hf).2,
      fun hg ↦ Prod.ext (h x hx y hy hg) hg⟩
  have t := gain_nonneg A f g
  rwa [gain_eq, e, sub_nonneg] at t

lemma gain_refine (h : ∀ x ∈ A, ∀ y ∈ A, g x = g y → f x = f y) :
    gain A f g = info A g - info A f := by
  rw [gain_eq]
  congr 1
  apply info_congr
  exact fun x hx y hy ↦ ⟨fun hf ↦ (Prod.mk.inj hf).2,
      fun hg ↦ Prod.ext (h x hx y hy hg) hg⟩

end Erdos52.Fiber
