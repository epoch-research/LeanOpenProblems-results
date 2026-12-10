import FormalConjecturesUtil

/-!
# An energy bound for families of labels with involutions

An active label is one whose opposite occurs. The number of opposite pairs is bounded
by the number of equal pairs with active labels. Cutting the vertex set into the two
orientations at a chosen coordinate makes its opposite-pair count vanish. The other
coordinates then pay for that coordinate, with only active diagonal terms remaining.
-/

namespace Erdos126.Energy

open Finset
noncomputable section
open Classical

variable {τ : Type*}

def same (f : ℕ → τ) (a b : ℕ) : ℝ := if f a = f b then 1 else 0

def opp (f : ℕ → τ) (s : τ → τ) (a b : ℕ) : ℝ := if f a = s (f b) then 1 else 0

def active (A : Finset ℕ) (f : ℕ → τ) (s : τ → τ) : Finset ℕ :=
  A.filter (fun a => ∃ b ∈ A, f a = s (f b))

def pay (S : Finset ℕ) (L : ℕ → Finset ℕ) (w : ℕ → ℝ)
    (sc : ℕ → ℕ → ℕ → ℕ → ℝ) (a b : ℕ) : ℝ :=
  ∑ p ∈ S, w p * ∑ e ∈ L p, sc p e a b

private def twin (A : Finset ℕ) (f : ℕ → τ) (s : τ → τ) (a b : ℕ) : ℝ :=
  if a ∈ active A f s then same f a b else 0

private def grid (B : Finset ℕ) (F : ℕ → ℕ → ℝ) : ℝ :=
  ∑ ab ∈ B ×ˢ B, F ab.1 ab.2

private theorem grid_eq (B : Finset ℕ) (F : ℕ → ℕ → ℝ) :
    grid B F = ∑ a ∈ B, ∑ b ∈ B, F a b :=
  sum_product' B B F

private theorem grid_diag_off (B : Finset ℕ) (F : ℕ → ℕ → ℝ) :
    grid B F = (∑ a ∈ B, F a a) + ∑ ab ∈ B.offDiag, F ab.1 ab.2 := by
  unfold grid
  rw [← B.diag_union_offDiag, sum_union B.disjoint_diag_offDiag, B.sum_diag]

private theorem collision (A B : Finset ℕ) (hB : B ⊆ A) (f : ℕ → τ)
    (s : τ → τ) (hs : Function.Involutive s) :
    grid B (opp f s) ≤ grid B (twin A f s) := by
  let K := (active A f s).image f
  have hK {a : ℕ} (ha : a ∈ A) : f a ∈ K ↔ a ∈ active A f s := by
    constructor
    · intro hx
      obtain ⟨b, hb, eq⟩ := mem_image.mp hx
      obtain ⟨c, hc, hfc⟩ := (mem_filter.mp hb).2
      exact mem_filter.mpr ⟨ha, c, hc, eq ▸ hfc⟩
    · exact mem_image_of_mem f
  have hsk {x : τ} (hx : x ∈ K) : s x ∈ K := by
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
    obtain ⟨b, hb, hab⟩ := (mem_filter.mp ha).2
    have hba : f b = s (f a) := by rw [hab, hs]
    rw [← hba]
    exact (hK hb).mpr (mem_filter.mpr ⟨hb, a, (mem_filter.mp ha).1, hba⟩)
  let I (x y : τ) : ℝ := if x = y then 1 else 0
  let m (x : τ) : ℝ := ∑ b ∈ B, I (f b) x
  have hconv (u : τ → τ) :
      (∑ x ∈ K, m x * m (u x)) =
      ∑ a ∈ B, ∑ b ∈ B, if f a ∈ K then I (f b) (u (f a)) else 0 := by
    dsimp only [m]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply sum_congr rfl; intro a ha
    rw [Finset.sum_comm]
    apply sum_congr rfl; intro b hb
    change (∑ x ∈ K, (if f a = x then (1 : ℝ) else 0) * I (f b) (u x)) = _
    simp_rw [ite_mul, one_mul, zero_mul]
    exact Finset.sum_ite_eq K (f a) _
  have hop : grid B (opp f s) = ∑ x ∈ K, m x * m (s x) := by
    rw [grid_eq, hconv]
    apply sum_congr rfl; intro a ha
    apply sum_congr rfl; intro b hb
    by_cases h : f a = s (f b)
    · have mem := (hK (hB ha)).mpr (mem_filter.mpr ⟨hB ha, b, hB hb, h⟩)
      rw [if_pos mem]; simp only [opp, h, ↓reduceIte, I, hs (f b)]
    · have hn : f b ≠ s (f a) := fun e => h (by rw [e, hs])
      simp [opp, h, I, hn]
  have heq : grid B (twin A f s) = ∑ x ∈ K, m x * m x := by
    rw [grid_eq, hconv (fun x => x)]
    apply sum_congr rfl; intro a ha
    apply sum_congr rfl; intro b hb
    simp only [twin, hK (hB ha), same, I, eq_comm (a := f b)]
  rw [hop, heq]
  have hswap : ∑ x ∈ K, m (s x) * m (s x) = ∑ x ∈ K, m x * m x :=
    sum_bij' (fun x _ => s x) (fun x _ => s x) (fun _ hx => hsk hx) (fun _ hx => hsk hx)
      (fun x _ => hs x) (fun x _ => hs x) (fun _ _ => rfl)
  have H := sum_le_sum (s := K) (fun x _ => (show 2 * (m x * m (s x)) ≤ m x * m x + m (s x) * m (s x) by nlinarith [sq_nonneg (m x - m (s x))]))
  rw [← mul_sum, sum_add_distrib, hswap] at H
  linarith


private def energy (A B : Finset ℕ) (f : ℕ → τ) (s : τ → τ) : ℝ :=
  grid B (twin A f s) - grid B (opp f s)

private theorem grid_split_color (A : Finset ℕ) (F : ℕ → ℕ → ℝ) (t : ℕ → Bool)
    (h : ∀ a ∈ A, ∀ b ∈ A, t a ≠ t b → F a b = 0) :
    grid A F = grid (A.filter (fun a => t a = true)) F +
      grid (A.filter (fun a => t a = false)) F := by
  simp only [grid_eq, sum_filter, ← sum_add_distrib]
  apply sum_congr rfl; intro a ha
  cases H : t a <;> simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, zero_add, add_zero]
  all_goals
    apply sum_congr rfl; intro b hb
    cases J : t b <;> simp only [↓reduceIte, Bool.true_eq_false, Bool.false_eq_true]
    all_goals exact h a ha b hb (by simp [H, J])

private theorem color_energy (A : Finset ℕ) (f : ℕ → τ) (s : τ → τ)
    (hs : Function.Involutive s) (t : ℕ → Bool)
    (heq : ∀ a ∈ A, ∀ b ∈ A, f a = f b → t a = t b)
    (hopp : ∀ a ∈ A, ∀ b ∈ A, f a = s (f b) → t a ≠ t b) :
    grid A (opp f s) ≤ energy A (A.filter (fun a => t a = true)) f s +
      energy A (A.filter (fun a => t a = false)) f s := by
  have hz (u : Bool) : grid (A.filter (fun a => t a = u)) (opp f s) = 0 := by
    rw [grid_eq]; apply sum_eq_zero; intro a ha; apply sum_eq_zero; intro b hb
    apply if_neg; intro hab
    exact hopp a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hab
      ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
  simp only [energy, hz, sub_zero]
  refine (collision A A (by rfl) f s hs).trans_eq (grid_split_color A _ t ?_)
  intro a ha b hb hn
  have hne : f a ≠ f b := fun h => hn (heq a ha b hb h)
  simp [twin, same, hne]

private theorem flip {ι : Type*} (X : Finset ι) (S : Finset ℕ)
    (L : ℕ → Finset ℕ) (w : ℕ → ℝ) (F : ℕ → ℕ → ι → ℝ) :
    (∑ x ∈ X, ∑ p ∈ S, w p * ∑ e ∈ L p, F p e x) =
      ∑ p ∈ S, w p * ∑ e ∈ L p, ∑ x ∈ X, F p e x := by
  rw [sum_comm]; apply sum_congr rfl; intro p hp
  rw [← mul_sum, sum_comm]

private theorem pay_flip_grid (B S : Finset ℕ) (L : ℕ → Finset ℕ) (w : ℕ → ℝ)
    (sc : ℕ → ℕ → ℕ → ℕ → ℝ) :
    grid B (pay S L w sc) = ∑ p ∈ S, w p * ∑ e ∈ L p, grid B (sc p e) :=
  flip (B ×ˢ B) S L w (fun p e x => sc p e x.1 x.2)

private theorem diag_twin_le (A B : Finset ℕ) (f : ℕ → τ) (s : τ → τ) :
    ∑ a ∈ B, twin A f s a a ≤ ((active A f s).card : ℝ) := by
  simp only [twin, same, ↓reduceIte, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  exact_mod_cast card_le_card (s := B.filter (fun a => a ∈ active A f s))
    (t := active A f s) (fun a ha => (mem_filter.mp ha).2)

section

variable {T : ℕ → ℕ → Type*}

private theorem total_energy_le (A S B : Finset ℕ) (hB : B ⊆ A) (L : ℕ → Finset ℕ)
    (w : ℕ → ℝ) (hw : ∀ p ∈ S, 0 ≤ w p) (lab : (p e : ℕ) → ℕ → T p e)
    (inv : (p e : ℕ) → T p e → T p e)
    (hpay : ∀ a ∈ A, ∀ b ∈ A, a ≠ b →
      pay S L w (fun p e => same (lab p e)) a b ≤
      pay S L w (fun p e => opp (lab p e) (inv p e)) a b) :
    (∑ p ∈ S, w p * ∑ e ∈ L p, energy A B (lab p e) (inv p e)) ≤
    ∑ p ∈ S, w p * ∑ e ∈ L p, ((active A (lab p e) (inv p e)).card : ℝ) := by
  let t := fun p e => twin A (lab p e) (inv p e)
  let o := fun p e => opp (lab p e) (inv p e)
  have hpt (a b : ℕ) (ha : a ∈ B) (hb : b ∈ B) (hne : a ≠ b) :
      pay S L w t a b ≤ pay S L w o a b := by
    refine le_trans ?_ (hpay a (hB ha) b (hB hb) hne)
    apply sum_le_sum; intro p hp; apply mul_le_mul_of_nonneg_left _ (hw p hp)
    apply sum_le_sum; intro e he
    dsimp only [t, twin]
    unfold same; split_ifs <;> norm_num
  have Hoff : (∑ ab ∈ B.offDiag, pay S L w t ab.1 ab.2) ≤
      ∑ ab ∈ B.offDiag, pay S L w o ab.1 ab.2 := by
    apply sum_le_sum; intro ab hab
    obtain ⟨ha, hb, hn⟩ := mem_offDiag.mp hab
    exact hpt _ _ ha hb hn
  have Hd : (∑ a ∈ B, pay S L w t a a) ≤
      ∑ p ∈ S, w p * ∑ e ∈ L p, ((active A (lab p e) (inv p e)).card : ℝ) := by
    unfold pay; rw [flip B S L w (fun p e a => t p e a a)]
    apply sum_le_sum; intro p hp; apply mul_le_mul_of_nonneg_left _ (hw p hp)
    exact sum_le_sum fun e _ => diag_twin_le A B _ _
  have H0 : 0 ≤ ∑ a ∈ B, pay S L w o a a := by
    apply sum_nonneg; intro a _; apply sum_nonneg; intro p hp
    apply mul_nonneg (hw p hp); apply sum_nonneg; intro e _; dsimp [o, opp]; split_ifs <;> norm_num
  change (∑ p ∈ S, w p * ∑ e ∈ L p, (grid B (t p e) - grid B (o p e))) ≤ _
  simp_rw [sum_sub_distrib, mul_sub, sum_sub_distrib]
  rw [← pay_flip_grid, ← pay_flip_grid, grid_diag_off, grid_diag_off]
  linarith


/-- Bound all the opposite matches by diagonal terms for the active labels. -/
theorem energy_bound (A S : Finset ℕ) (L : ℕ → Finset ℕ) (w : ℕ → ℝ)
    (hw : ∀ p ∈ S, 0 ≤ w p) (lab : (p e : ℕ) → ℕ → T p e)
    (inv : (p e : ℕ) → T p e → T p e)
    (hinv : ∀ p ∈ S, ∀ e ∈ L p, Function.Involutive (inv p e))
    (horient : ∀ p ∈ S, ∃ t : ℕ → Bool, ∀ e ∈ L p,
      (∀ a ∈ A, ∀ b ∈ A, lab p e a = lab p e b → t a = t b) ∧
      (∀ a ∈ A, ∀ b ∈ A, lab p e a = inv p e (lab p e b) → t a ≠ t b))
    (hpay : ∀ a ∈ A, ∀ b ∈ A, a ≠ b →
      pay S L w (fun p e => same (lab p e)) a b ≤
      pay S L w (fun p e => opp (lab p e) (inv p e)) a b) :
    (∑ ab ∈ A.offDiag, pay S L w (fun p e => opp (lab p e) (inv p e)) ab.1 ab.2) ≤
    (2 * (S.card : ℝ)) * ∑ p ∈ S, w p * ∑ e ∈ L p, ((active A (lab p e) (inv p e)).card : ℝ) := by
  let o := fun p e => opp (lab p e) (inv p e)
  let D := ∑ p ∈ S, w p * ∑ e ∈ L p, ((active A (lab p e) (inv p e)).card : ℝ)
  have single (B : Finset ℕ) (hB : B ⊆ A) (p : ℕ) (hp : p ∈ S) :
      w p * ∑ e ∈ L p, energy A B (lab p e) (inv p e) ≤ D := by
    refine le_trans (single_le_sum (f := fun q => w q * ∑ e ∈ L q, energy A B (lab q e) (inv q e)) ?_ hp) ?_
    · intro q hq; apply mul_nonneg (hw q hq); apply sum_nonneg; intro e he
      exact sub_nonneg.mpr (collision A B hB _ _ (hinv q hq e he))
    · exact total_energy_le A S B hB L w hw lab inv hpay
  have key (p : ℕ) (hp : p ∈ S) : w p * ∑ e ∈ L p, grid A (o p e) ≤ 2 * D := by
    obtain ⟨t, ht⟩ := horient p hp
    let P := A.filter (fun a => t a = true)
    let N := A.filter (fun a => t a = false)
    have hle : (∑ e ∈ L p, grid A (o p e)) ≤
        ∑ e ∈ L p, (energy A P (lab p e) (inv p e) + energy A N (lab p e) (inv p e)) :=
      sum_le_sum fun e he => color_energy A _ _ (hinv p hp e he) t (ht e he).1 (ht e he).2
    have hwp := mul_le_mul_of_nonneg_left hle (hw p hp)
    rw [sum_add_distrib, mul_add] at hwp
    linarith [single P (filter_subset _ _) p hp, single N (filter_subset _ _) p hp]
  calc
    _ ≤ grid A (pay S L w o) := by
      rw [grid_diag_off]; apply le_add_of_nonneg_left
      apply sum_nonneg; intro a _; apply sum_nonneg; intro p hp
      apply mul_nonneg (hw p hp); apply sum_nonneg; intro e _
      dsimp [o, opp]; split_ifs <;> norm_num
    _ = ∑ p ∈ S, w p * ∑ e ∈ L p, grid A (o p e) := pay_flip_grid _ _ _ _ _
    _ ≤ ∑ _p ∈ S, 2 * D := sum_le_sum key
    _ = _ := by change _ = (2 * (S.card : ℝ)) * D; simp [mul_comm, mul_assoc]

end
end
end Erdos126.Energy
