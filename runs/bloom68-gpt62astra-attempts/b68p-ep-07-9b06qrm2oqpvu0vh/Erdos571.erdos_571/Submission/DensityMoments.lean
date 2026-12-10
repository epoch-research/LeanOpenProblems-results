import Submission.Power

/-! # Second moment of the edge count

All averages are uniform finite averages in `ℚ`. Interpolation gives a surjective
additive homomorphism of coefficient lists onto prescribed evaluations at one or
two points. Counting its kernel gives the one- and two-edge probabilities.
-/

namespace Power571.Density
open Function AlgebraicLower571
open scoped BigOperators Classical

/-- Rational indicator of an event (no decidability assumptions on the event). -/
noncomputable def bit (p : Prop) : ℚ := if p then 1 else 0

lemma sum_bit {T : Type*} [Fintype T] (P : T → Prop) :
    (∑ t, bit (P t)) = (Nat.card {t // P t} : ℚ) := by
  simp [bit, Nat.card_eq_fintype_card, Fintype.card_subtype]

private lemma bit_mul_bit (p q : Prop) : bit p * bit q = bit (p ∧ q) := by
  by_cases hp : p <;> by_cases hq : q <;> simp [bit, hp, hq]

private lemma expect_ker {C Y : Type*} [AddGroup C] [AddGroup Y] [Fintype C] [Fintype Y]
    (f : C →+ Y) (hf : Surjective f) :
    (𝔼 c, bit (f c = 0)) = (Fintype.card Y : ℚ)⁻¹ := by
  have hcard := f.ker.card_eq_card_quotient_mul_card_addSubgroup
  rw [Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective f hf).toEquiv] at hcard
  rw [Fintype.expect_eq_sum_div_card, sum_bit, ← Nat.card_eq_fintype_card, hcard]
  change (Nat.card f.ker : ℚ) / ↑(Nat.card Y * Nat.card f.ker) = _
  have hk : (Nat.card f.ker : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  rw [Nat.cast_mul, Nat.card_eq_fintype_card (α := Y), mul_comm (Fintype.card Y : ℚ),
    ← div_div, div_self hk, one_div]

private abbrev Point (b : ℕ) (K : Type) := (Fin b → K) × (Fin b → K)

variable {a b d : ℕ} {K : Type} [Field K]

private noncomputable def sample {I : Type} (x : I → Point b K) :
    (CoeffIdx a b d → K) →+ (I → Fin a → K) where
  toFun c j i := ∑ m, monValue m (Sum.elim (x j).1 (x j).2) * c (i, m)
  map_zero' := by ext; simp
  map_add' c c' := by ext; simp [mul_add, Finset.sum_add_distrib]

variable [Fintype K]

private lemma prob_all {I : Type} [Fintype I] (x : I → Point b K) (hx : Injective x)
    (hd : Fintype.card I - 1 ≤ d) :
    (𝔼 c : CoeffIdx a b d → K, bit (∀ j, tests c (x j).1 (x j).2)) =
      (((Fintype.card K : ℚ) ^ a) ^ Fintype.card I)⁻¹ := by
  let f := sample (a := a) (d := d) x
  have hinj : Injective (fun j => Sum.elim (x j).1 (x j).2) :=
    (Equiv.sumArrowEquivProdArrow (Fin b) (Fin b) K).symm.injective.comp hx
  have hf : Surjective f := by
    intro y
    choose v hv using fun i : Fin a => interpolate_list _ hinj hd (fun j => y j i)
    exact ⟨fun p => v p.1 p.2, funext fun j => funext fun i => hv i j⟩
  have hz (c) : (∀ j, tests c (x j).1 (x j).2) ↔ f c = 0 :=
    ⟨fun h => funext fun j => funext (h j), fun h j i => congrFun (congrFun h j) i⟩
  simpa only [hz, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow] using expect_ker f hf

/-- The variance of a sum of pairwise independent event indicators of common
mean `s` is at most the mean of the sum: the off-diagonal centered terms vanish. -/
private lemma variance_bound {C P : Type*} [Fintype C] [Nonempty C] [Fintype P]
    (E : C → P → Prop) (s : ℚ) (h₁ : ∀ p, (𝔼 c, bit (E c p)) = s)
    (h₂ : ∀ p r, p ≠ r → (𝔼 c, bit (E c p) * bit (E c r)) = s ^ 2) :
    (𝔼 c, ((∑ p, bit (E c p)) - Fintype.card P * s) ^ 2) ≤ Fintype.card P * s := by
  have hcross (p r : P) :
      (𝔼 c, (bit (E c p) - s) * (bit (E c r) - s)) ≤ if p = r then s else 0 := by
    have h : (𝔼 c, (bit (E c p) - s) * (bit (E c r) - s)) =
        (𝔼 c, bit (E c p) * bit (E c r)) - s ^ 2 := by
      simp_rw [sub_mul, mul_sub, Finset.expect_sub_distrib, ← Finset.expect_mul,
        ← Finset.mul_expect, Fintype.expect_const, h₁]
      ring
    rw [h]
    by_cases he : p = r
    · subst r
      simp only [bit_mul_bit, and_self, h₁, if_true]
      nlinarith [sq_nonneg s]
    · rw [h₂ p r he, if_neg he, sub_self]
  have hcenter (c : C) : (∑ p, bit (E c p)) - Fintype.card P * s =
      ∑ p, (bit (E c p) - s) := by simp [Finset.sum_sub_distrib]
  simp_rw [hcenter, sq, Fintype.sum_mul_sum, Finset.expect_sum_comm]
  calc
    _ ≤ ∑ p : P, ∑ r : P, (if p = r then s else 0) :=
      Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun r _ => hcross p r
    _ = _ := by simp

/-- Over any finite field, the mean-square deviation from `Q^(2*b-a)` is at
most `Q^(2*b-a)`. The exponent is a natural number when `a ≤ 2*b`. -/
lemma edgeCount_variance (ha : a ≤ 2 * b) (hd : 1 ≤ d) :
    (𝔼 c : CoeffIdx a b d → K, ((edgeCount (tests c) : ℚ) -
      (Fintype.card K : ℚ) ^ (2*b-a)) ^ 2) ≤ (Fintype.card K : ℚ) ^ (2*b-a) := by
  let E (c : CoeffIdx a b d → K) (p : Point b K) := tests c p.1 p.2
  let s := ((Fintype.card K : ℚ) ^ a)⁻¹
  have h₁ (p : Point b K) : (𝔼 c, bit (E c p)) = s := by
    simpa [E, s] using prob_all (a := a) (d := d) (fun _ : Unit => p)
      (fun _ _ _ => Subsingleton.elim ..) (by simp)
  have h₂ (p r : Point b K) (hne : p ≠ r) : (𝔼 c, bit (E c p) * bit (E c r)) = s ^ 2 := by
    let x : Bool → Point b K := fun t => if t then r else p
    have hx : Injective x := by intro i j hij; cases i <;> cases j <;> simp_all [x]
    simp_rw [bit_mul_bit]
    simpa [x, Bool.forall_bool, E, s] using prob_all (a := a) x hx (by simpa using hd)
  have hmean : (Fintype.card (Point b K) : ℚ) * s = (Fintype.card K : ℚ) ^ (2*b-a) := by
    simp only [Point, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
      Nat.cast_pow, s, ← pow_add]
    rw [← div_eq_mul_inv, div_eq_iff (by positivity), ← pow_add]
    congr 1; omega
  simpa only [sum_bit, hmean, E, edgeCount] using variance_bound E s h₁ h₂

end Power571.Density
