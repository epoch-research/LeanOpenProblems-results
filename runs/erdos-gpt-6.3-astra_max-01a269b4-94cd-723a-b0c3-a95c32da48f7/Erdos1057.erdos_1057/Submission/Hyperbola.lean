import Submission.Imprimitive

/-! A bilinear large sieve with a hyperbolic cutoff. -/

namespace Erdos1057

open Finset DirichletCharacter

noncomputable def boxCut (A B H : ℕ) (f g : ℕ → ℂ) : ℂ :=
  ∑ a ∈ Ico 1 (A + 1), ∑ b ∈ Ico 1 (B + 1), if a * b ≤ H then f a * g b else 0

private noncomputable def twistedSum (A : ℕ) (f : ℕ → ℂ) {q : ℕ}
    (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ a ∈ Ico 1 (A + 1), f a * χ a

private noncomputable def twistedCut (A B H : ℕ) (f g : ℕ → ℂ) {q : ℕ}
    (χ : DirichletCharacter ℂ q) : ℂ :=
  boxCut A B H (fun a ↦ f a * χ a) (fun b ↦ g b * χ b)

private noncomputable def boxMass {ι : Type} (S : Finset ι) (l : ι → ℕ) (R : ℕ)
    (v : ι → ℂ) : ℝ :=
  (R : ℝ) * ∑ i ∈ S, ‖v i‖ / (l i : ℝ)

private noncomputable def energy (N : ℕ) (f : ℕ → ℂ) : ℝ :=
  ∑ n ∈ Ico 1 (N + 1), ‖f n‖ ^ 2

private noncomputable def boxCost (A B : ℕ) (f g : ℕ → ℂ) : ℝ :=
  (B : ℝ) * energy A f + (A : ℝ) * energy B g

private lemma scaled_product {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (u v : ℂ) (n : ℕ) :
    ‖u * v‖ / (n : ℝ) ≤
      b / (2 * a) * (‖u‖ ^ 2 / n) + a / (2 * b) * (‖v‖ ^ 2 / n) := by
  rw [norm_mul, ← mul_div_assoc, ← mul_div_assoc, ← add_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
  field_simp
  nlinarith only [sq_nonneg (b * ‖u‖ - a * ‖v‖)]

/-- Balance the two conductor sieves using the original side lengths, even
when the coefficients are supported on only part of a side. -/
private lemma rectangle_sieve {ι : Type} (S : Finset ι) (l : ι → ℕ)
    (χ : ∀ i, DirichletCharacter ℂ (l i)) (D A B R : ℕ) (ha : 0 < A) (hb : 0 < B)
    (hsize : S.card * D ^ 2 ≤ A) (hsize' : S.card * D ^ 2 ≤ B)
    (hl : ∀ i ∈ S, 0 < l i ∧ l i ≤ D ∧ R ≤ (χ i).conductor)
    (hdist : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ∀ h : l i = l j, (h ▸ χ i) ≠ χ j)
    (f g : ℕ → ℂ) :
    boxMass S l R (fun i ↦ twistedSum A f (χ i) * twistedSum B g (χ i)) ≤
      (1 + Real.log D) * boxCost A B f g := by
  let x := (B : ℝ) / (2 * A)
  let y := (A : ℝ) / (2 * B)
  have hx : 0 ≤ x := by unfold x; positivity
  have hy : 0 ≤ y := by unfold y; positivity
  have hf := mul_le_mul_of_nonneg_left (conductor_sieve S l χ D A R hsize hl hdist f) hx
  have hg := mul_le_mul_of_nonneg_left (conductor_sieve S l χ D B R hsize' hl hdist g) hy
  refine le_trans ?_ ((add_le_add hf hg).trans_eq ?_)
  · unfold boxMass
    rw [mul_left_comm x, mul_left_comm y, ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg R)
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun i _ ↦ ?_
    exact scaled_product (Nat.cast_pos.mpr ha) (Nat.cast_pos.mpr hb) _ _ _
  · have ex : x * (2 * (A : ℝ)) = B := div_mul_cancel₀ _ (by positivity)
    have ey : y * (2 * (B : ℝ)) = A := div_mul_cancel₀ _ (by positivity)
    unfold boxCost energy
    rw [mul_left_comm x, mul_left_comm y, ← mul_assoc x, ← mul_assoc y, ex, ey, ← mul_add]

private noncomputable def keep (P : ℕ → Prop) [DecidablePred P] (f : ℕ → ℂ) (n : ℕ) : ℂ :=
  if P n then f n else 0

private lemma energy_partition (N : ℕ) (P : ℕ → Prop) [DecidablePred P] (f : ℕ → ℂ) :
    energy N (keep P f) + energy N (keep (fun n ↦ ¬ P n) f) = energy N f := by
  unfold energy
  rw [← sum_add_distrib]
  refine sum_congr rfl fun n _ ↦ ?_
  by_cases h : P n <;> simp [keep, h]

private lemma energy_keep_le (N : ℕ) (P : ℕ → Prop) [DecidablePred P] (f : ℕ → ℂ) :
    energy N (keep P f) ≤ energy N f := by
  refine le_trans ?_ (energy_partition N P f).le
  exact le_add_of_nonneg_right (by unfold energy; positivity)

/-- A single row leaves only a cutoff on the second variable. -/
private lemma twistedCut_row (A B H m : ℕ) (f g : ℕ → ℂ) {q : ℕ}
    (χ : DirichletCharacter ℂ q) (hf : ∀ a ∈ Ico 1 (A + 1), f a ≠ 0 → a = m) :
    twistedCut A B H f g χ =
      twistedSum A f χ * twistedSum B (keep (fun b ↦ m * b ≤ H) g) χ := by
  unfold twistedCut boxCut twistedSum
  rw [sum_mul_sum]
  refine sum_congr rfl fun a ha ↦ sum_congr rfl fun b _ ↦ ?_
  by_cases h : f a = 0
  · simp [h]
  · rw [hf a ha h]
    by_cases hb : m * b ≤ H <;> simp [keep, hb]

/-- The lower-left rectangle lies below the hyperbola, and the opposite
rectangle is empty. Only the two cross terms still need the cutoff. -/
private lemma twistedCut_split (A B H m : ℕ) (f g : ℕ → ℂ) {q : ℕ}
    (χ : DirichletCharacter ℂ q) :
    twistedCut A B H f g χ =
      twistedSum A (keep (fun a ↦ a ≤ m) f) χ * twistedSum B (keep (fun b ↦ m * b ≤ H) g) χ +
      (twistedCut A B H (keep (fun a ↦ a ≤ m) f) (keep (fun b ↦ ¬ m * b ≤ H) g) χ +
       twistedCut A B H (keep (fun a ↦ ¬ a ≤ m) f) (keep (fun b ↦ m * b ≤ H) g) χ) := by
  unfold twistedCut boxCut twistedSum
  rw [sum_mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun b _ ↦ ?_
  by_cases ha : a ≤ m <;> by_cases hb : m * b ≤ H
  · have hab := (Nat.mul_le_mul_right b ha).trans hb
    simp [keep, ha, hb, hab]
  · simp [keep, ha, hb]
  · simp [keep, ha, hb]
  · have hab : ¬ a * b ≤ H := fun h ↦ hb ((Nat.mul_le_mul_right b (le_of_not_ge ha)).trans h)
    simp [keep, ha, hb, hab]

private lemma boxMass_split {ι : Type} {S : Finset ι} {l : ι → ℕ} {R : ℕ}
    {u v w z : ι → ℂ} (h : ∀ i, u i = v i + (w i + z i)) :
    boxMass S l R u ≤ boxMass S l R v + (boxMass S l R w + boxMass S l R z) := by
  unfold boxMass
  rw [← mul_add, ← mul_add, ← sum_add_distrib, ← sum_add_distrib]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun i _ ↦ ?_) (Nat.cast_nonneg R)
  rw [h i, ← add_div, ← add_div]
  exact div_le_div_of_nonneg_right ((norm_add_le _ _).trans (add_le_add le_rfl (norm_add_le _ _)))
    (Nat.cast_nonneg _)

/-- Halve the support interval of `f` at every step. The two recursive calls
partition the energy of each coefficient sequence, so each level costs at most
one application of the rectangular bound. -/
private lemma dyadic_sieve {ι : Type} (S : Finset ι) (l : ι → ℕ)
    (χ : ∀ i, DirichletCharacter ℂ (l i)) (A B H R : ℕ) (C : ℝ) (hc : 0 ≤ C)
    (hrect : ∀ f g : ℕ → ℂ,
      boxMass S l R (fun i ↦ twistedSum A f (χ i) * twistedSum B g (χ i)) ≤ C * boxCost A B f g)
    (k p : ℕ) (f g : ℕ → ℂ)
    (hf : ∀ a ∈ Ico 1 (A + 1), f a ≠ 0 → p < a ∧ a ≤ p + 2 ^ k) :
    boxMass S l R (fun i ↦ twistedCut A B H f g (χ i)) ≤
      ((k : ℝ) + 1) * C * boxCost A B f g := by
  induction k generalizing p f g with
  | zero =>
    have hrow (a : ℕ) (ha : a ∈ Ico 1 (A + 1)) (hne : f a ≠ 0) : a = p + 1 := by
      have h := hf a ha hne
      rw [pow_zero] at h
      omega
    let gL := keep (fun b ↦ (p + 1) * b ≤ H) g
    have he : (fun i ↦ twistedCut A B H f g (χ i)) =
        (fun i ↦ twistedSum A f (χ i) * twistedSum B gL (χ i)) :=
      funext fun i ↦ twistedCut_row A B H (p + 1) f g (χ i) hrow
    rw [he, Nat.cast_zero, zero_add, one_mul]
    refine (hrect f gL).trans (mul_le_mul_of_nonneg_left ?_ hc)
    unfold boxCost
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (energy_keep_le B (fun b ↦ (p + 1) * b ≤ H) g) (Nat.cast_nonneg A))
  | succ k ih =>
    let m := p + 2 ^ k
    let fL := keep (fun a ↦ a ≤ m) f
    let fR := keep (fun a ↦ ¬ a ≤ m) f
    let gL := keep (fun b ↦ m * b ≤ H) g
    let gR := keep (fun b ↦ ¬ m * b ≤ H) g
    have hL := ih p fL gR (by
      intro a ha hne
      by_cases h : a ≤ m
      · exact ⟨(hf a ha (by simpa [fL, keep, h] using hne)).1, h⟩
      · simp [fL, keep, h] at hne)
    have hR := ih m fR gL (by
      intro a ha hne
      by_cases h : a ≤ m
      · simp [fR, keep, h] at hne
      · have hu := (hf a ha (by simpa [fR, keep, h] using hne)).2
        rw [pow_succ] at hu
        exact ⟨lt_of_not_ge h, by unfold m; omega⟩)
    have hcost : boxCost A B fL gL ≤ boxCost A B f g :=
      add_le_add
        (mul_le_mul_of_nonneg_left (energy_keep_le A (fun a ↦ a ≤ m) f) (Nat.cast_nonneg B))
        (mul_le_mul_of_nonneg_left (energy_keep_le B (fun b ↦ m * b ≤ H) g) (Nat.cast_nonneg A))
    have hpart : boxCost A B fL gR + boxCost A B fR gL = boxCost A B f g := by
      have ef : energy A fL + energy A fR = energy A f := energy_partition A (fun a ↦ a ≤ m) f
      have eg : energy B gL + energy B gR = energy B g := energy_partition B (fun b ↦ m * b ≤ H) g
      unfold boxCost
      rw [← ef, ← eg]
      ring
    have hbox := (hrect fL gL).trans (mul_le_mul_of_nonneg_left hcost hc)
    refine le_trans ?_ ((add_le_add hbox (add_le_add hL hR)).trans_eq ?_)
    · exact boxMass_split fun i ↦ twistedCut_split A B H m f g (χ i)
    · rw [← mul_add, hpart, Nat.cast_succ]
      ring

/-- Large sieve for a bilinear sum with `a * b ≤ H`, losing one rectangular
bound per dyadic level of the first variable. -/
theorem hyperbola_sieve {ι : Type} (S : Finset ι) (l : ι → ℕ)
    (χ : ∀ i, DirichletCharacter ℂ (l i)) (D A B R k H : ℕ) (ha : 0 < A) (hb : 0 < B)
    (hsize : S.card * D ^ 2 ≤ A) (hsize' : S.card * D ^ 2 ≤ B)
    (hl : ∀ i ∈ S, 0 < l i ∧ l i ≤ D ∧ R ≤ (χ i).conductor)
    (hdist : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ∀ h : l i = l j, (h ▸ χ i) ≠ χ j)
    (hk : A ≤ 2 ^ k) (f g : ℕ → ℂ) :
    (R : ℝ) * (∑ i ∈ S, ‖boxCut A B H (fun x ↦ f x * χ i x) (fun x ↦ g x * χ i x)‖ / (l i : ℝ)) ≤
      ((k : ℝ) + 1) * (1 + Real.log D) *
        ((B : ℝ) * (∑ n ∈ Ico 1 (A + 1), ‖f n‖ ^ 2) +
         (A : ℝ) * (∑ n ∈ Ico 1 (B + 1), ‖g n‖ ^ 2)) := by
  refine dyadic_sieve S l χ A B H R (1 + Real.log D) (by positivity)
    (rectangle_sieve S l χ D A B R ha hb hsize hsize' hl hdist) k 0 f g ?_
  intro a ha' _
  obtain ⟨_, _⟩ := mem_Ico.mp ha'
  omega

end Erdos1057
