import Submission.Projection

/-!
# Additive noise of controlled support

If `X` is uniform on a finite set of integers and `T = X + Y` for an independent
copy `Y`, we build an independent noise `R` of polynomially bounded support
such that `X + R` reveals little further information on `X` given `T`.
-/

open Finset Real
noncomputable section
namespace Erdos52.Fiber

variable {α β γ ι ζ : Type*}

section Entropies
variable [DecidableEq β] [DecidableEq γ] [DecidableEq ι] [DecidableEq ζ]

def H (A : Finset α) (f : α → β) : ℝ := info A f / A.card

def G (A : Finset α) (f : α → β) (g : α → γ) : ℝ := gain A f g / A.card

lemma H_nonneg (A : Finset α) (f : α → β) : 0 ≤ H A f :=
  div_nonneg (info_nonneg ..) (by positivity)

lemma G_eq (A : Finset α) (f : α → β) (g : α → γ) :
    G A f g = H A (pair f g) - H A f := by
  rw [G, gain_eq, sub_div]; rfl

lemma H_id {A : Finset α} [DecidableEq α] (ha : A.Nonempty) :
    H A id = log A.card := by
  rw [H, info_inj (f := id) (fun _ _ _ _ e ↦ e), mul_div_cancel_left₀]
  exact_mod_cast ha.card_pos.ne'

lemma H_congr {f : α → β} {g : α → γ} (A : Finset α)
    (h : ∀ x y, f x = f y ↔ g x = g y) : H A f = H A g := by
  unfold H
  rw [info_congr (fun x _ y _ ↦ h x y)]

lemma G_congr {f : α → β} {g : α → γ} {u : α → ι} {v : α → ζ} (A : Finset α)
    (h : ∀ x y, f x = f y ↔ g x = g y)
    (hh : ∀ x y, f x = f y → (u x = u y ↔ v x = v y)) : G A f u = G A g v := by
  rw [G_eq, G_eq, H_congr A h]
  congr 1
  apply H_congr
  intro x y
  simp only [pair, Prod.mk.injEq]
  exact ⟨fun e ↦ ⟨(h x y).1 e.1, (hh x y e.1).1 e.2⟩, fun e ↦
    ⟨(h x y).2 e.1, (hh x y ((h x y).2 e.1)).2 e.2⟩⟩

lemma gain_condition {f : α → β} {g : α → γ} {A : Finset α}
    (h : ∀ x ∈ A, ∀ y ∈ A, g x = g y → f x = f y) (u : α → ι) :
    gain A g u ≤ gain A f u := by
  classical
  let w (b : β) := prob (A.filter fun z ↦ f z = b) u
  have hsum : ∀ x ∈ A, (∑ i ∈ (part A g x).image u, w (f x) i) ≤ 1 := by
    intro x hx
    have hl : part A g x ⊆ part A f x := fun y hy ↦
      mem_part.mpr ⟨(mem_part.mp hy).1, h y (mem_part.mp hy).1 _ hx (mem_part.mp hy).2⟩
    exact (sum_le_sum_of_subset_of_nonneg (image_mono u hl)
      (fun i _ _ ↦ prob_nonneg (part A f x) u i)).trans_eq (sum_prob u ⟨x,part_self f hx⟩)
  let v (c : γ) := if he : ∃ x ∈ A, g x = c then w (f he.choose) else fun _ ↦ 0
  have hv : ∀ x ∈ A, v (g x) = w (f x) := by
    intro x hx
    have he : ∃ y ∈ A, g y = g x := ⟨x,hx,rfl⟩
    exact (dif_pos he).trans (congrArg w (h _ he.choose_spec.1 x hx he.choose_spec.2))
  refine (gain_le_weights (w := v) (d := fun _ ↦ 0) ?_ ?_).trans_eq ?_
  · intro x hx
    rw [hv _ hx]
    exact prob_pos (mem_image_of_mem _ (part_self f hx))
  · intro x hx
    rw [hv _ hx, add_zero]
    exact hsum x hx
  · refine sum_congr rfl fun x hx ↦ ?_
    rw [hv _ hx, zero_sub]
    change -log ((part (part A f x) u x).card / ((part A f x).card : ℝ)) = bill A f u x
    rw [part_part _ _ (part_self f hx), log_div (part_pos _ hx).ne' (part_pos _ hx).ne',
      neg_sub, bill]

lemma G_condition {f : α → β} {g : α → γ} (A : Finset α)
    (h : ∀ x y, g x = g y → f x = f y) (u : α → ι) :
    G A g u ≤ G A f u :=
  div_le_div_of_nonneg_right (gain_condition (fun x _ y _ ↦ h x y) u) (by positivity)

lemma G_swap (A : Finset α) (f : α → β) (u : α → γ) (v : α → ι) :
    G A f u + G A (pair f u) v = G A f v + G A (pair f v) u := by
  have h : H A (pair (pair f u) v) = H A (pair (pair f v) u) := by
    apply H_congr; simp [pair]; grind
  rw [G_eq, G_eq, G_eq, G_eq, h]; ring

end Entropies

section
variable {δ : Type*} [DecidableEq γ] [DecidableEq ι] [DecidableEq δ] [DecidableEq ζ]

lemma G_increment {A : Finset α} {f : α → γ} {g : α → ι} {x : α → δ} {z : α → ζ}
    (hle : ∀ a b, g a = g b → f a = f b) (hi : G A f x = G A g x) :
    G A f z - G A (pair f x) z ≤ G A g z - G A (pair g x) z := by
  have h := G_condition A (f := pair f z) (g := pair g z)
    (fun a b e ↦ Prod.ext (hle a b (Prod.mk.inj e).1) (Prod.mk.inj e).2) x
  linarith [G_swap A f x z,G_swap A g x z]

lemma H_prod {A : Finset α} {B : Finset β} (ha : A.Nonempty) (hb : B.Nonempty)
    (f : α → γ) (g : β → ι) :
    H (A ×ˢ B) (fun z ↦ (f z.1, g z.2)) = H A f + H B g := by
  let F (z : α × β) := (f z.1, g z.2)
  have h : info (A ×ˢ B) F = B.card * info A f + A.card * info B g := by
    have e : ∀ x y, part (A ×ˢ B) F (x,y) = part A f x ×ˢ part B g y := by
      intro x y; ext; simp [F]; tauto
    unfold info
    rw [sum_product]
    calc
      _ = ∑ x ∈ A, ∑ y ∈ B, ((log A.card - log (part A f x).card) +
          (log B.card - log (part B g y).card)) := by
        refine sum_congr rfl fun x hx ↦ sum_congr rfl fun y hy ↦ ?_
        rw [e, card_product, card_product, Nat.cast_mul, Nat.cast_mul,
          log_mul (by exact_mod_cast ha.card_pos.ne') (by exact_mod_cast hb.card_pos.ne'),
          log_mul (part_pos _ hx).ne' (part_pos _ hy).ne']
        ring
      _ = _ := by simp only [sum_add_distrib,sum_const,nsmul_eq_mul, mul_sum]
  unfold H
  rw [h, card_product, Nat.cast_mul]
  have a : (A.card : ℝ) ≠ 0 := by exact_mod_cast ha.card_pos.ne'
  have b : (B.card : ℝ) ≠ 0 := by exact_mod_cast hb.card_pos.ne'
  field_simp

lemma G_prod {A : Finset α} {B : Finset β} (ha : A.Nonempty) (hb : B.Nonempty)
    (f : α → γ) (g : β → ι) (x : α → δ) (y : β → ζ) :
    G (A ×ˢ B) (fun z ↦ (f z.1, g z.2)) (fun z ↦ (x z.1, y z.2)) = G A f x + G B g y := by
  rw [G_eq, G_eq, G_eq, H_prod ha hb f g]
  have he : H (A ×ˢ B) (pair (fun z ↦ (f z.1,g z.2)) (fun z ↦ (x z.1,y z.2))) =
      H (A ×ˢ B) (fun z ↦ (pair f x z.1,pair g y z.2)) := by
    apply H_congr; simp [pair]; grind
  rw [he,H_prod ha hb]; ring

lemma G_prod_left {A : Finset α} {B : Finset β} (ha : A.Nonempty) (hb : B.Nonempty)
    (f : α → γ) (g : β → ι) (x : α → δ) :
    G (A ×ˢ B) (fun z ↦ (f z.1, g z.2)) (fun z ↦ x z.1) = G A f x := by
  have h := G_prod ha hb f g x g
  rw [show G B g g = 0 by rw [G_eq, H_congr B
    (f := pair g g) (g := g) (by simp [pair]), sub_self], add_zero] at h
  refine Eq.trans ?_ h
  apply G_congr <;> simp; grind

lemma H_const (A : Finset α) (v : γ) : H A (fun _ ↦ v) = 0 := by
  rw [H, info_const, zero_div]

lemma G_const (A : Finset α) (v : γ) (f : α → δ) : G A (fun _ ↦ v) f = H A f := by
  rw [G,gain_of_const]; rfl

end

section
variable {A : Finset α} {B : Finset β}

lemma H_copy [DecidableEq γ] (e : α ≃ β) (he : ∀ a, a ∈ A ↔ e a ∈ B) (f : α → γ) :
    H A f = H B (fun x ↦ f (e.symm x)) := by
  have ha : A.card = B.card := card_bij' (fun a _ ↦ e a) (fun b _ ↦ e.symm b)
    (fun a ha ↦ (he _).mp ha) (fun b hb ↦ (he _).mpr (by simpa using hb))
    (by simp) (by simp)
  rw [H,H,ha]
  congr 1
  unfold info
  rw [ha]
  refine sum_bij' (fun a _ ↦ e a) (fun b _ ↦ e.symm b) (fun a h ↦ (he _).mp h)
    (fun b h ↦ (he _).mpr (by simpa using h)) (by simp) (by simp) ?_
  intro a _
  have hp : (part A f a).card = (part B (fun x ↦ f (e.symm x)) (e a)).card := by
    apply card_bij' (fun a _ ↦ e a) (fun b _ ↦ e.symm b)
    · simp [he]
    · simp [he]
    · simp
    · simp
  rw [hp]

lemma G_copy [DecidableEq γ] [DecidableEq ι] (e : α ≃ β)
    (he : ∀ a, a ∈ A ↔ e a ∈ B) (f : α → γ) (g : α → ι) :
    G A f g = G B (fun x ↦ f (e.symm x)) (fun x ↦ g (e.symm x)) := by
  rw [G_eq, G_eq, H_copy e he, H_copy e he f]; rfl

lemma G_prod_right {A : Finset α} {B : Finset β} [DecidableEq γ] [DecidableEq ι]
    (ha : A.Nonempty) (hb : B.Nonempty) (f : α → γ) (g : β → ι) (y : β → ℤ) :
    G (A ×ˢ B) (fun z ↦ (f z.1, g z.2)) (fun z ↦ y z.2) = G B g y := by
  rw [G_copy (B := B ×ˢ A) (Equiv.prodComm ..) (by simp [and_comm])]
  refine Eq.trans ?_ (G_prod_left hb ha g f y)
  apply G_congr <;> simp [and_comm]
end

section
variable {D : Finset α} {R : Finset β} [DecidableEq γ]

lemma G_strip (hd : D.Nonempty) (hr : R.Nonempty)
    (f : α → γ) (x : α → ℤ) (r : β → ℤ) :
    G (D ×ˢ R) (fun z ↦ (f z.1, x z.1)) (fun z ↦ x z.1 + r z.2) = H R r := by
  rw [← G_const _ () r, ← G_prod_right hd hr (pair f x)]
  apply G_congr <;> simp [pair]; grind

lemma G_ignore (hd : D.Nonempty) (hr : R.Nonempty)
    (f : α → γ) (x : α → ℤ) :
    G (D ×ˢ R) (fun z ↦ f z.1) (fun z ↦ x z.1) = G D f x := by
  refine Eq.trans ?_ (G_prod_left hd hr f (fun _ ↦ ()) x)
  apply G_congr <;> simp

/-- The information about `x` leaked by a noisy measurement, beyond the side `f`. -/
def leak (D : Finset α) (f : α → γ) (x : α → ℤ) (R : Finset β) (r : β → ℤ) :=
  G (D ×ˢ R) (fun z ↦ f z.1) (fun z ↦ x z.1 + r z.2) - H R r

set_option maxHeartbeats 800000 in
lemma leak_dbl (hd : D.Nonempty) (hr : R.Nonempty)
    (f : α → ℤ) (x : α → ℤ) (r : β → ℤ) :
    2 * leak D f x (D ×ˢ R) (fun z ↦ x z.1 + r z.2) ≤
      leak (D ×ˢ D) (fun z ↦ f z.1 + f z.2) (fun z ↦ x z.1 + x z.2) R r := by
  let M := D ×ˢ (D ×ˢ R)
  let F (z : α × α × β) := f z.1
  let J (z : α × α × β) := (f z.1, f z.2.1)
  let X (z : α × α × β) := x z.1
  let X' (z : α × α × β) := x z.2.1
  let Z (z : α × α × β) := x z.1 + (x z.2.1 + r z.2.2)
  let e : α × α × β ≃ α × α × β :=
    { toFun := fun z ↦ (z.2.1,z.1,z.2.2)
      invFun := fun z ↦ (z.2.1,z.1,z.2.2)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hem : ∀ z, z ∈ M ↔ e z ∈ M := by
    intro z; change z ∈ M ↔ (z.2.1,z.1,z.2.2) ∈ M
    simp [M]; tauto
  have h₁ : G M F X = G M J X := by
    rw [show G M F X = G D f x from G_ignore hd (hd.product hr) f x]
    exact (G_prod_left hd (hd.product hr) f (fun z ↦ f z.1) x).symm
  have h₂ := G_increment (z := Z) (g := J) (fun _ _ h ↦ (Prod.mk.inj h).1) h₁
  have h₃ : G M (pair F X) Z = H (D ×ˢ R) (fun z ↦ x z.1 + r z.2) :=
    G_strip hd (hd.product hr) f x (fun z ↦ x z.1 + r z.2)
  have h₄ : G M J X' = G M (pair J X) X' := by
    have he : G M J X' = G (D ×ˢ R) (fun z ↦ f z.1) (fun z ↦ x z.1) :=
      G_prod_right hd (hd.product hr) f (fun z ↦ f z.1) (fun z ↦ x z.1)
    rw [he, ← G_prod_right hd (hd.product hr) (pair f x)]
    apply G_congr <;> simp [pair, J, X, X']; grind
  have h₅ := G_increment (z := Z) (g := pair J X) (fun _ _ h ↦ (Prod.mk.inj h).1) h₄
  have h₆ : G M (pair J X') Z = G M (pair J X) Z := by
    rw [G_copy e hem (pair J X')]
    apply G_congr
    · intro a b
      change ((f a.2.1,f a.1),x a.1) = ((f b.2.1,f b.1),x b.1) ↔ _
      simp [pair,J,X,and_comm]
    · intro a b _
      change x a.2.1 + (x a.1 + r a.2.2) = x b.2.1 + (x b.1 + r b.2.2) ↔ _
      dsimp [Z]; omega
  have h₇ : G M (pair (pair J X) X') Z = H R r := by
    rw [G_copy (B := (D ×ˢ D) ×ˢ R) (Equiv.prodAssoc ..).symm (by simp [M,and_assoc])]
    let g (z : α × α) := ((f z.1,f z.2),x z.1,x z.2)
    rw [← G_const _ () r, ← G_prod_right (hd.product hd) hr g]
    apply G_congr
    · simp [g,pair,J,X,X',and_assoc]
    · simp [pair,J,X,X',Z]; grind
  have h₈ : G M J Z - H R r ≤
      leak (D ×ˢ D) (fun z ↦ f z.1 + f z.2) (fun z ↦ x z.1 + x z.2) R r := by
    rw [leak, G_copy (B := (D ×ˢ D) ×ˢ R) (Equiv.prodAssoc ..).symm
      (by simp [M,and_assoc]) J]
    rw [sub_le_sub_iff_right]
    simp [Z,add_assoc]
    apply G_condition
    simp [J]
    grind
  change 2 * (G M F Z - _) ≤ _
  linarith

end

section

/-- Sum of two independent copies of an integer-valued observation. -/
def twins (x : α → ℤ) (z : α × α) := x z.1 + x z.2

/-- Starting from source `A`, the leakage when the side information is a sum
with another copy. The arguments `R,r` model an arbitrary independent noise. -/
def audit (A : Finset α) (x : α → ℤ) (R : Finset β) (r : β → ℤ) :=
  leak (A ×ˢ A) (twins x) (fun z ↦ x z.1) R r

variable {A : Finset α} {R : Finset β}

lemma audit_dbl (ha : A.Nonempty) (hr : R.Nonempty) (x : α → ℤ) (r : β → ℤ) :
    2 * audit A x ((A ×ˢ A) ×ˢ R) (fun z ↦ x z.1.1 + r z.2) ≤
      audit (A ×ˢ A) (twins x) R r := by
  let D := A ×ˢ A
  let e : (α × α) × α × α ≃ (α × α) × α × α :=
    { toFun := fun z ↦ ((z.1.1,z.2.1),z.1.2,z.2.2)
      invFun := fun z ↦ ((z.1.1,z.2.1),z.1.2,z.2.2)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have he : ∀ z, z ∈ (D ×ˢ D) ×ˢ R ↔ Equiv.prodCongr e (Equiv.refl β) z ∈ (D ×ˢ D) ×ˢ R := by
    intro z; simp [D,e]; tauto
  refine (leak_dbl (ha.product ha) hr (twins x) (fun z ↦ x z.1) r).trans_eq ?_
  unfold audit leak
  rw [G_copy _ he]
  congr 1
  apply G_congr
  · intro a b
    change x a.1.1.1 + x a.1.2.1 + (x a.1.1.2 + x a.1.2.2) =
      x b.1.1.1 + x b.1.2.1 + (x b.1.1.2 + x b.1.2.2) ↔ _
    dsimp only [twins]; omega
  · intro a b _; rfl

lemma audit_zero (ha : A.Nonempty) (x : α → ℤ) :
    audit A x {()} (fun _ ↦ 0) = 2 * H A x - H (A ×ˢ A) (twins x) := by
  rw [audit, leak, H_const, sub_zero]
  simp only [add_zero]
  rw [G_ignore (ha.product ha) (singleton_nonempty ()) (twins x) (fun z ↦ x z.1), G_eq]
  have e : H (A ×ˢ A) (pair (twins x) (fun z ↦ x z.1)) =
      H (A ×ˢ A) (fun z ↦ (x z.1,x z.2)) := by
    apply H_congr
    intro a b; simp [pair,twins]; omega
  rw [e, H_prod ha ha, two_mul]

end

section
variable {ξ : Type}

/-- If information about a single summand always leaks at rate `d`, then the
normalized entropy of the sum would have to drop by `d/2` at each doubling. -/
lemma no_bank (k : ℕ) (A : Finset ξ) (ha : A.Nonempty) (x : ξ → ℤ) (d : ℝ)
    (h : ∀ (σ : Type) (R : Finset σ), R.Nonempty → R.card ≤ A.card^(2*(2^k-1)) →
      ∀ r : σ → ℤ, d ≤ audit A x R r) :
    (k+1:ℝ) * d ≤ 2 * H A x := by
  have h₀ : d ≤ 2 * H A x - H (A ×ˢ A) (twins x) := by
    rw [← audit_zero ha]
    refine h _ _ (singleton_nonempty ()) ?_ _
    rw [card_singleton]
    exact Nat.one_le_pow _ _ ha.card_pos
  induction k generalizing ξ d with
  | zero =>
    push_cast
    linarith [H_nonneg (A ×ˢ A) (twins x)]
  | succ k ih =>
    have h' : ∀ (σ : Type) (R : Finset σ), R.Nonempty →
        R.card ≤ (A ×ˢ A).card^(2*(2^k-1)) →
        ∀ r : σ → ℤ, 2*d ≤ audit (A ×ˢ A) (twins x) R r := by
      intro σ R hr hc r
      refine le_trans ?_ (audit_dbl ha hr x r)
      gcongr
      refine h _ _ ((ha.product ha).product hr) ?_ _
      rw [card_product]
      refine (Nat.mul_le_mul_left _ hc).trans_eq ?_
      rw [← pow_succ', card_product, ← sq, ← pow_mul]
      have hh : 1 ≤ 2^k := Nat.one_le_two_pow
      rw [pow_succ 2 k, show 2 * (2*(2^k-1)+1) = 2*(2^k*2-1) by omega]
    have hv := ih (A ×ˢ A) (ha.product ha) (twins x) (2*d) h' (by
      rw [← audit_zero (ha.product ha)]
      refine h' _ _ (singleton_nonempty ()) ?_ _
      rw [card_singleton]; exact Nat.one_le_pow _ _ (ha.product ha).card_pos)
    push_cast
    linarith

/-- Independent integer noise with polynomially bounded sample space, for which
measuring a noisy summand costs at most `δ log |A|` information beyond the sum. -/
theorem bank {δ : ℝ} (hd : 0 < δ) : ∃ L : ℕ, ∀ A : Finset ℤ, A.Nonempty →
    ∃ (σ : Type) (R : Finset σ), R.Nonempty ∧ R.card ≤ A.card^L ∧
      ∃ r : σ → ℤ, audit A id R r ≤ δ * log A.card := by
  obtain ⟨k,hk⟩ := exists_nat_gt (2 / δ)
  refine ⟨2*(2^k-1),fun A ha ↦ ?_⟩
  by_contra! h
  have hn : 1 ≤ (A.card:ℝ) := by exact_mod_cast ha.card_pos
  rcases hn.eq_or_lt with hh|hh
  · have hz := h Unit {()} (singleton_nonempty ()) (by
      rw [card_singleton]; exact Nat.one_le_pow _ _ ha.card_pos) (fun _ ↦ 0)
    rw [audit_zero ha, H_id ha, ← hh, log_one] at hz
    linarith [H_nonneg (A ×ˢ A) (twins id)]
  have hc := no_bank k A ha id (δ * log A.card)
    (fun σ R hr hc r ↦ (h σ R hr hc r).le)
  rw [H_id ha, ← mul_assoc] at hc
  have h₁ := (div_lt_iff₀ hd).mp hk
  have h₂ : 2 < ((k:ℝ)+1)*δ := by linarith
  exact (not_lt.mpr hc) (mul_lt_mul_of_pos_right h₂ (log_pos hh))
end

end Erdos52.Fiber
