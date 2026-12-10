import FormalConjecturesUtil

/-!
# Constant-size counts for boxes in the ordered rank-four slice

A box consists of lower and upper bounds on each of four coordinates. Normalize
both lists of endpoints to be nondecreasing. Inclusion-exclusion over the three
bad steps `xᵢ ≥ xᵢ₊₁` now has eight terms. A run of `t` coordinates linked by bad
steps is exactly a weakly decreasing `t`-tuple in **one** interval: from the
last lower bound to the first upper bound of the run. Its size is a multichoose.
No enumeration of the ground set or of the points in any box is needed to
evaluate `volume`.
-/

namespace Erdos1020.RankFourBox
open Finset

abbrev Tuple := ℕ × ℕ × ℕ × ℕ

def points (l u : Tuple) : Finset Tuple :=
  Icc l.1 u.1 ×ˢ (Icc l.2.1 u.2.1 ×ˢ (Icc l.2.2.1 u.2.2.1 ×ˢ Icc l.2.2.2 u.2.2.2))

def asc (p : Tuple) : Prop := p.1 < p.2.1 ∧ p.2.1 < p.2.2.1 ∧ p.2.2.1 < p.2.2.2
instance (p : Tuple) : Decidable (asc p) := inferInstanceAs (Decidable (_ ∧ _ ∧ _))

def ordered (l u : Tuple) := (points l u).filter asc

/-- Size of a weakly decreasing `t`-tuple in the inclusive interval `[l,u]`.
Use the descending factorial of *length* `t ≤ 4` to avoid Pascal recursion.
Only used at positive `t`. -/
def multi (l u t : ℕ) : ℕ := (u+1-l+(t-1)).descFactorial t / t.factorial

private lemma multi_spec (l u t : ℕ) : multi l u t = (u+1-l+(t-1)).choose t :=
  (Nat.choose_eq_descFactorial_div_factorial ..).symm

private lemma sum_multi (l u t : ℕ) (ht : 0 < t) :
    ∑ x ∈ Icc l u, multi l x t = multi l u (t+1) := by
  have he : Icc l u = Ico l (u+1) := by ext x; simp
  rw [he, sum_Ico_eq_sum_range, multi_spec]
  simp only [multi_spec]
  by_cases hh : l ≤ u
  · have aux (x : ℕ) : l + x + 1 - l + (t-1) = x+t := by omega
    simp only [aux, show u+1-l = (u-l)+1 by omega, Nat.add_sub_cancel]
    rw [Nat.sum_range_add_choose]
    congr 1; omega
  · rw [show u+1-l=0 by omega]; simp

private def addFirst {α : Type*} [DecidableEq α] (l u : ℕ) (s : ℕ → Finset α) : Finset (ℕ × α) :=
  ((Icc l u).sigma s).map ⟨fun p ↦ (p.1,p.2), fun ⟨_,_⟩ ⟨_,_⟩ h ↦ by simpa using h⟩

private lemma mem_addFirst {α : Type*} [DecidableEq α] {l u x : ℕ} {y : α} {s : ℕ → Finset α} :
    (x,y) ∈ addFirst l u s ↔ (l ≤ x ∧ x ≤ u) ∧ y ∈ s x := by
  rw [addFirst, mem_map]; constructor
  · rintro ⟨⟨z,b⟩, h, heq⟩; change (z,b) = (x,y) at heq; cases heq; simpa using h
  · intro h; exact ⟨⟨x,y⟩, by simpa using h,rfl⟩

private lemma card_addFirst {α : Type*} [DecidableEq α] (l u : ℕ) (s : ℕ → Finset α) :
    (addFirst l u s).card = ∑ x ∈ Icc l u, (s x).card := by simp [addFirst]

private def d₂ (l u : ℕ) := addFirst l u (Icc l)
private def d₃ (l u : ℕ) := addFirst l u (d₂ l)
private def d₄ (l u : ℕ) := addFirst l u (d₃ l)

private lemma card₁ (l u : ℕ) : (Icc l u).card = multi l u 1 := by simp [multi_spec]
private lemma card₂ (l u : ℕ) : (d₂ l u).card = multi l u 2 := by
  simp only [d₂,card_addFirst,card₁]; exact sum_multi l u 1 (by decide)
private lemma card₃ (l u : ℕ) : (d₃ l u).card = multi l u 3 := by
  simp only [d₃,card_addFirst,card₂]; exact sum_multi l u 2 (by decide)
private lemma card₄ (l u : ℕ) : (d₄ l u).card = multi l u 4 := by
  simp only [d₄,card_addFirst,card₃]; exact sum_multi l u 3 (by decide)

private theorem pie {α : Type*} (s : Finset α) (P Q R : α → Prop)
    [DecidablePred P] [DecidablePred Q] [DecidablePred R] :
    (s.filter (fun x ↦ ¬ P x ∧ ¬ Q x ∧ ¬ R x)).card + (s.filter P).card + (s.filter Q).card +
      (s.filter R).card + (s.filter (fun x ↦ P x ∧ Q x ∧ R x)).card =
      s.card + (s.filter (fun x ↦ P x ∧ Q x)).card + (s.filter (fun x ↦ P x ∧ R x)).card +
      (s.filter (fun x ↦ Q x ∧ R x)).card := by
  simp only [card_filter]
  conv_rhs => rw [show s.card = ∑ _x ∈ s, 1 by simp]
  simp only [← sum_add_distrib]; apply sum_congr rfl
  intro x _; by_cases hP : P x <;> by_cases hQ : Q x <;> by_cases hR : R x <;> simp [hP,hQ,hR]

private def bad₁ (p : Tuple) : Prop := p.2.1 ≤ p.1
private def bad₂ (p : Tuple) : Prop := p.2.2.1 ≤ p.2.1
private def bad₃ (p : Tuple) : Prop := p.2.2.2 ≤ p.2.2.1
private instance (p : Tuple) : Decidable (bad₁ p) := Nat.decLe ..
private instance (p : Tuple) : Decidable (bad₂ p) := Nat.decLe ..
private instance (p : Tuple) : Decidable (bad₃ p) := Nat.decLe ..

def mono (q : Tuple) : Prop := q.1 ≤ q.2.1 ∧ q.2.1 ≤ q.2.2.1 ∧ q.2.2.1 ≤ q.2.2.2

private lemma term0 (l u : Tuple) (hl : mono l) (hu : mono u) :
    (points l u).card = multi l.1 u.1 1 * (multi l.2.1 u.2.1 1 * (multi l.2.2.1 u.2.2.1 1 * (multi l.2.2.2 u.2.2.2 1))) := by
  obtain ⟨hl₁,hl₂,hl₃⟩ := hl
  obtain ⟨hu₁,hu₂,hu₃⟩ := hu
  calc
    _ = ((Icc l.1 u.1 ×ˢ Icc l.2.1 u.2.1 ×ˢ Icc l.2.2.1 u.2.2.1 ×ˢ Icc l.2.2.2 u.2.2.2)).card := by
      apply Finset.card_equiv
        (⟨fun (a,b,c,d) ↦ (a,b,c,d), fun (a,b,c,d) ↦ (a,b,c,d), fun (a,b,c,d) ↦ rfl, fun (a,b,c,d) ↦ rfl⟩ : _ ≃ _)
      rintro ⟨a,b,c,d⟩
      simp only [points, mem_product, mem_Icc, Equiv.coe_fn_mk]
    _ = _ := by simp only [card_product, card₁]

private lemma term1 (l u : Tuple) (hl : mono l) (hu : mono u) :
    ((points l u).filter bad₁).card = multi l.2.1 u.1 2 * (multi l.2.2.1 u.2.2.1 1 * (multi l.2.2.2 u.2.2.2 1)) := by
  obtain ⟨hl₁,hl₂,hl₃⟩ := hl
  obtain ⟨hu₁,hu₂,hu₃⟩ := hu
  calc
    _ = ((d₂ l.2.1 u.1 ×ˢ Icc l.2.2.1 u.2.2.1 ×ˢ Icc l.2.2.2 u.2.2.2)).card := by
      apply Finset.card_equiv
        (⟨fun (a,b,c,d) ↦ ((a,b),c,d), fun ((a,b),c,d) ↦ (a,b,c,d), fun (a,b,c,d) ↦ rfl, fun ((a,b),c,d) ↦ rfl⟩ : _ ≃ _)
      rintro ⟨a,b,c,d⟩
      rw [mem_filter]
      simp only [points, mem_product, d₂, mem_addFirst, mem_Icc, bad₁, Equiv.coe_fn_mk]; omega
    _ = _ := by simp only [card_product, card₁, card₂]

private lemma term2 (l u : Tuple) (hl : mono l) (hu : mono u) :
    ((points l u).filter bad₂).card = multi l.1 u.1 1 * (multi l.2.2.1 u.2.1 2 * (multi l.2.2.2 u.2.2.2 1)) := by
  obtain ⟨hl₁,hl₂,hl₃⟩ := hl
  obtain ⟨hu₁,hu₂,hu₃⟩ := hu
  calc
    _ = ((Icc l.1 u.1 ×ˢ d₂ l.2.2.1 u.2.1 ×ˢ Icc l.2.2.2 u.2.2.2)).card := by
      apply Finset.card_equiv
        (⟨fun (a,b,c,d) ↦ (a,(b,c),d), fun (a,(b,c),d) ↦ (a,b,c,d), fun (a,b,c,d) ↦ rfl, fun (a,(b,c),d) ↦ rfl⟩ : _ ≃ _)
      rintro ⟨a,b,c,d⟩
      rw [mem_filter]
      simp only [points, mem_product, d₂, mem_addFirst, mem_Icc, bad₂, Equiv.coe_fn_mk]; omega
    _ = _ := by simp only [card_product, card₁, card₂]

private lemma term3 (l u : Tuple) (hl : mono l) (hu : mono u) :
    ((points l u).filter (fun p ↦ bad₁ p ∧ bad₂ p)).card = multi l.2.2.1 u.1 3 * (multi l.2.2.2 u.2.2.2 1) := by
  obtain ⟨hl₁,hl₂,hl₃⟩ := hl
  obtain ⟨hu₁,hu₂,hu₃⟩ := hu
  calc
    _ = ((d₃ l.2.2.1 u.1 ×ˢ Icc l.2.2.2 u.2.2.2)).card := by
      apply Finset.card_equiv
        (⟨fun (a,b,c,d) ↦ ((a,b,c),d), fun ((a,b,c),d) ↦ (a,b,c,d), fun (a,b,c,d) ↦ rfl, fun ((a,b,c),d) ↦ rfl⟩ : _ ≃ _)
      rintro ⟨a,b,c,d⟩
      rw [mem_filter]
      simp only [points, mem_product, d₂, d₃, mem_addFirst, mem_Icc, bad₁, bad₂, Equiv.coe_fn_mk]; omega
    _ = _ := by simp only [card_product, card₁, card₃]

private lemma term4 (l u : Tuple) (hl : mono l) (hu : mono u) :
    ((points l u).filter bad₃).card = multi l.1 u.1 1 * (multi l.2.1 u.2.1 1 * (multi l.2.2.2 u.2.2.1 2)) := by
  obtain ⟨hl₁,hl₂,hl₃⟩ := hl
  obtain ⟨hu₁,hu₂,hu₃⟩ := hu
  calc
    _ = ((Icc l.1 u.1 ×ˢ Icc l.2.1 u.2.1 ×ˢ d₂ l.2.2.2 u.2.2.1)).card := by
      apply Finset.card_equiv
        (⟨fun (a,b,c,d) ↦ (a,b,(c,d)), fun (a,b,(c,d)) ↦ (a,b,c,d), fun (a,b,c,d) ↦ rfl, fun (a,b,(c,d)) ↦ rfl⟩ : _ ≃ _)
      rintro ⟨a,b,c,d⟩
      rw [mem_filter]
      simp only [points, mem_product, d₂, mem_addFirst, mem_Icc, bad₃, Equiv.coe_fn_mk]; omega
    _ = _ := by simp only [card_product, card₁, card₂]

private lemma term5 (l u : Tuple) (hl : mono l) (hu : mono u) :
    ((points l u).filter (fun p ↦ bad₁ p ∧ bad₃ p)).card = multi l.2.1 u.1 2 * (multi l.2.2.2 u.2.2.1 2) := by
  obtain ⟨hl₁,hl₂,hl₃⟩ := hl
  obtain ⟨hu₁,hu₂,hu₃⟩ := hu
  calc
    _ = ((d₂ l.2.1 u.1 ×ˢ d₂ l.2.2.2 u.2.2.1)).card := by
      apply Finset.card_equiv
        (⟨fun (a,b,c,d) ↦ ((a,b),(c,d)), fun ((a,b),(c,d)) ↦ (a,b,c,d), fun (a,b,c,d) ↦ rfl, fun ((a,b),(c,d)) ↦ rfl⟩ : _ ≃ _)
      rintro ⟨a,b,c,d⟩
      rw [mem_filter]
      simp only [points, mem_product, d₂, mem_addFirst, mem_Icc, bad₁, bad₃, Equiv.coe_fn_mk]; omega
    _ = _ := by simp only [card_product, card₂]

private lemma term6 (l u : Tuple) (hl : mono l) (hu : mono u) :
    ((points l u).filter (fun p ↦ bad₂ p ∧ bad₃ p)).card = multi l.1 u.1 1 * (multi l.2.2.2 u.2.1 3) := by
  obtain ⟨hl₁,hl₂,hl₃⟩ := hl
  obtain ⟨hu₁,hu₂,hu₃⟩ := hu
  calc
    _ = ((Icc l.1 u.1 ×ˢ d₃ l.2.2.2 u.2.1)).card := by
      apply Finset.card_equiv
        (⟨fun (a,b,c,d) ↦ (a,(b,c,d)), fun (a,(b,c,d)) ↦ (a,b,c,d), fun (a,b,c,d) ↦ rfl, fun (a,(b,c,d)) ↦ rfl⟩ : _ ≃ _)
      rintro ⟨a,b,c,d⟩
      rw [mem_filter]
      simp only [points, mem_product, d₂, d₃, mem_addFirst, mem_Icc, bad₂, bad₃, Equiv.coe_fn_mk]; omega
    _ = _ := by simp only [card_product, card₁, card₃]

private lemma term7 (l u : Tuple) (hl : mono l) (hu : mono u) :
    ((points l u).filter (fun p ↦ bad₁ p ∧ bad₂ p ∧ bad₃ p)).card = multi l.2.2.2 u.1 4 := by
  obtain ⟨hl₁,hl₂,hl₃⟩ := hl
  obtain ⟨hu₁,hu₂,hu₃⟩ := hu
  calc
    _ = (d₄ l.2.2.2 u.1).card := by
      apply Finset.card_equiv
        (⟨fun (a,b,c,d) ↦ (a,b,c,d), fun (a,b,c,d) ↦ (a,b,c,d), fun (a,b,c,d) ↦ rfl, fun (a,b,c,d) ↦ rfl⟩ : _ ≃ _)
      rintro ⟨a,b,c,d⟩
      rw [mem_filter]
      simp only [points, mem_product, d₂, d₃, d₄, mem_addFirst, mem_Icc, bad₁, bad₂, bad₃, Equiv.coe_fn_mk]; omega
    _ = _ := by simp only [card₄]

/-- Inclusion-exclusion for a box whose bounds are already sorted. -/
def normalizedVolume (l u : Tuple) : ℕ :=
    multi l.1 u.1 1 * (multi l.2.1 u.2.1 1 * (multi l.2.2.1 u.2.2.1 1 * (multi l.2.2.2 u.2.2.2 1))) +
    multi l.2.2.1 u.1 3 * (multi l.2.2.2 u.2.2.2 1) +
    multi l.2.1 u.1 2 * (multi l.2.2.2 u.2.2.1 2) +
    multi l.1 u.1 1 * (multi l.2.2.2 u.2.1 3) - (
    multi l.2.1 u.1 2 * (multi l.2.2.1 u.2.2.1 1 * (multi l.2.2.2 u.2.2.2 1)) +
    multi l.1 u.1 1 * (multi l.2.2.1 u.2.1 2 * (multi l.2.2.2 u.2.2.2 1)) +
    multi l.1 u.1 1 * (multi l.2.1 u.2.1 1 * (multi l.2.2.2 u.2.2.1 2)) +
    multi l.2.2.2 u.1 4)

theorem card_normalized (l u : Tuple) (hl : mono l) (hu : mono u) :
    (ordered l u).card = normalizedVolume l u := by
  have h := pie (points l u) bad₁ bad₂ bad₃
  have hp (p : Tuple) : (¬ bad₁ p ∧ ¬ bad₂ p ∧ ¬ bad₃ p) ↔ asc p := by
    simp [bad₁,bad₂,bad₃,asc]
  have heq : (points l u).filter (fun p ↦ ¬ bad₁ p ∧ ¬ bad₂ p ∧ ¬ bad₃ p) = ordered l u := by
    ext p; simp only [ordered, mem_filter, hp]
  rw [heq] at h
  simp only [term0 l u hl hu, term1 l u hl hu, term2 l u hl hu, term3 l u hl hu, term4 l u hl hu, term5 l u hl hu, term6 l u hl hu, term7 l u hl hu] at h
  apply Nat.eq_sub_of_add_eq; simpa only [Nat.add_assoc] using h

def lower (l : Tuple) : Tuple :=
  let b := max l.1 l.2.1; let c := max b l.2.2.1; (l.1,b,c,max c l.2.2.2)

def upper (u : Tuple) : Tuple :=
  let c := min u.2.2.1 u.2.2.2; let b := min u.2.1 c; (min u.1 b,b,c,u.2.2.2)

/-- Number of strictly increasing quadruples in the (inclusive) box `[l,u]`. -/
def volume (l u : Tuple) := normalizedVolume (lower l) (upper u)

theorem card_ordered (l u : Tuple) : (ordered l u).card = volume l u := by
  have hh : ordered l u = ordered (lower l) (upper u) := by
    ext ⟨a,b,c,d⟩; simp only [ordered, points, mem_filter, mem_product, mem_Icc, asc, lower, upper]; omega
  rw [hh]; exact card_normalized _ _ (by simp only [mono,lower]; omega) (by simp only [mono,upper]; omega)

/-- Specialized arithmetic form of `volume`, avoiding Pascal or factorial
recursion during replay. -/
def fastVolume (L U : Tuple) : ℕ :=
  let l := lower L; let u := upper U
  let one := fun (a b : ℕ) ↦ b+1-a
  let two := fun (a b : ℕ) ↦ let x := one a b; (x+1)*x/2
  let three := fun (a b : ℕ) ↦ let x := one a b; (x+2)*(x+1)*x/6
  let four := fun (a b : ℕ) ↦ let x := one a b; (x+3)*(x+2)*(x+1)*x/24
  let a := one l.1 u.1; let b := one l.2.1 u.2.1; let c := one l.2.2.1 u.2.2.1; let d := one l.2.2.2 u.2.2.2
  let ab := two l.2.1 u.1; let bc := two l.2.2.1 u.2.1; let cd := two l.2.2.2 u.2.2.1
  a*(b*(c*d)) + three l.2.2.1 u.1*d + ab*cd + a*three l.2.2.2 u.2.1 -
    (ab*(c*d) + a*(bc*d) + a*(b*cd) + four l.2.2.2 u.1)

theorem fastVolume_eq (l u : Tuple) : fastVolume l u = volume l u := by
  have m₁ (a b : ℕ) : multi a b 1 = b+1-a := by simp [multi_spec]
  have m₂ (a b : ℕ) : multi a b 2 = (b+1-a+1)*(b+1-a)/2 := by
    let x := b+1-a; change (x+1).descFactorial 2 / 2 = _; simp [Nat.descFactorial_succ, x]; ac_rfl
  have m₃ (a b : ℕ) : multi a b 3 = (b+1-a+2)*(b+1-a+1)*(b+1-a)/6 := by
    let x := b+1-a; change (x+2).descFactorial 3 / 6 = _; simp [Nat.descFactorial_succ,x]; ac_rfl
  have m₄ (a b : ℕ) : multi a b 4 = (b+1-a+3)*(b+1-a+2)*(b+1-a+1)*(b+1-a)/24 := by
    let x := b+1-a; change (x+3).descFactorial 4 / 24 = _; simp [Nat.descFactorial_succ,x]; ac_rfl
  simp only [fastVolume,volume,normalizedVolume,m₁,m₂,m₃,m₄]

end Erdos1020.RankFourBox
