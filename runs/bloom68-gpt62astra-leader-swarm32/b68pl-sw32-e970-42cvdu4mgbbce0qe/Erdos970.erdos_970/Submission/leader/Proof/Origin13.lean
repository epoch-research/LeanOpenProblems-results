import FormalConjecturesUtil
import Submission.Proof.Cells16

/-! # Rebase a signed interval on `(0,H]`, preserving every CRT test

The generic-row arm may use abscissas in `[0,H)`. Translating by `+1`
uses exactly the endpoints `0,H` of the host discrepancy estimates. The
numerator, prime marks, the joint CRT center, and the erased anchor must
all move together. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace Erdos970.Origin13
open Finset Filter Real

/-- Translation of a filtered signed interval under pointwise detection law. -/
theorem count_shift (a k : ℤ) (H : ℕ) (P Q : ℤ → Prop) [DecidablePred P] [DecidablePred Q]
    (h : ∀ x, P x ↔ Q (x+k)) :
    ((Ico a (a+H)).filter P).card = ((Ico (a+k) (a+k+H)).filter Q).card := by
  apply card_bijective (fun x : ℤ => x+k) (Equiv.addRight k).bijective
  intro x
  simp only [mem_filter,mem_Ico,h x,and_congr_left_iff]
  omega

/-- Shifted origins can use any representatives of the shifted prime classes. -/
theorem sieve_shift (a k : ℤ) (H : ℕ) (P : Finset ℕ) (r s : ℕ → ℤ)
    (hs : ∀ p∈P, Int.ModEq p (r p+k) (s p)) :
    ((Ico a (a+H)).filter fun x => ∀ p∈P, ¬Int.ModEq p x (r p)).card =
    ((Ico (a+k) (a+k+H)).filter fun x => ∀ p∈P, ¬Int.ModEq p x (s p)).card := by
  apply count_shift
  intro x
  constructor
  · intro hx p hp he
    exact hx p hp ((he.trans (hs p hp).symm).add_right_cancel' k)
  · intro hx p hp he
    exact hx p hp ((he.add_right k).trans (hs p hp))

/-- Primitive integer divisibility at any signed origin. No positivity
assumption on `a`; the normalized palette can consist of the same signed
integer `1-a` at all primes. -/
theorem exact_sieve (a : ℤ) (H : ℕ) (P : Finset ℕ) (r : ℕ → ℤ)
    (hr : ∀ p∈P, Int.ModEq p (1-a) (r p)) :
    ((Ico a (a+H)).filter fun x => ∀ p∈P, ¬(p:ℤ)∣x).card =
    ((Ico 1 (1+(H:ℤ))).filter fun x => ∀ p∈P, ¬Int.ModEq p x (r p)).card := by
  have h := sieve_shift a (1-a) H P (fun _=>0) r (by simpa using hr)
  simpa [Int.modEq_zero_iff_dvd,add_sub_cancel] using h

/-- Translate the *erased* congruence count exactly, for arbitrary signed
common lifts `b,b'`. This permits a squareful extension to choose a new
representative independently at each modulus after the translation. -/
theorem clipped_shift (a k drop b b' : ℤ) (H q : ℕ) (hb : Int.ModEq q (b+k) b') :
    (((Ico a (a+H)).filter fun x => Int.ModEq q x b).erase drop).card =
    (((Ico (a+k) (a+k+H)).filter fun x => Int.ModEq q x b').erase (drop+k)).card := by
  apply card_bijective (fun x : ℤ => x+k) (Equiv.addRight k).bijective
  intro x
  have heq : Int.ModEq q (x+k) b' ↔ Int.ModEq q x b :=
    ⟨fun h => (h.trans hb.symm).add_right_cancel' k, fun h => (h.add_right k).trans hb⟩
  have ho : a+k ≤ x+k ∧ x+k < a+k+H ↔ a ≤ x ∧ x < a+H := by omega
  have hne : x+k ≠ drop+k ↔ x ≠ drop := by omega
  simp only [mem_erase,mem_filter,mem_Ico,heq,hne,ho]

/-- Transport a full signed sum of raw discrepant CRT cells, including the
natural main term `H/q`, without charging an endpoint per monomial. -/
theorem raw_shift {ι : Type*} (I : Finset ι) (w : ι → ℝ) (q : ι → ℕ)
    (a k drop : ℤ) (b b' : ι → ℤ) (H : ℕ)
    (hb : ∀ i∈I, Int.ModEq (q i) (b i+k) (b' i)) :
    (∑ i∈I,w i*(((((Ico a (a+H)).filter fun x => Int.ModEq (q i) x (b i)).erase drop).card:ℝ)
      - (H:ℝ)/(q i))) =
    ∑ i∈I,w i*(((((Ico (a+k) (a+k+H)).filter fun x => Int.ModEq (q i) x (b' i)).erase (drop+k)).card:ℝ)
      - (H:ℝ)/(q i)) := by
  exact sum_congr rfl fun i hi => by rw [clipped_shift a k drop _ _ H _ (hb i hi)]

lemma normalized_interval (H : ℕ) : Ico (1:ℤ) (1+H) = Ioc 0 (H:ℤ) := by
  ext x
  simp only [mem_Ico,mem_Ioc]
  omega

/-- The canonical reduced rational numerator after any integer translation. -/
theorem numerator_shift (h : ℚ) (k : ℤ) : (h+k).num = h.num+h.den*k := by
  have e := Rat.add_num_den' h k
  apply mul_right_cancel₀ (b:=(h.den:ℤ)) (by exact_mod_cast h.den_ne_zero)
  simpa only [Rat.den_intCast,Rat.num_intCast,Rat.add_intCast_den,Int.natCast_one,mul_one,mul_comm k (h.den:ℤ)] using e

/-- Matching to reduced data before excluding denominator primes. -/
theorem good_iff (h : ℚ) (k : ℤ) (r s : ℕ→ℤ) (p : ℕ)
    (he : Int.ModEq p (r p+k) (s p)) :
    ((p:ℤ)∣(h+k).den*s p-(h+k).num) ↔ ((p:ℤ)∣h.den*r p-h.num) := by
  rw [Rat.add_intCast_den,numerator_shift]
  have hd := dvd_mul_of_dvd_right he.dvd (h.den:ℤ)
  have hid : (h.den:ℤ)*s p - (h.num+h.den*k) = (h.den*r p-h.num)+h.den*(s p-(r p+k)) := by ring
  rw [hid,dvd_add_left hd]

/-- Matching to reduced data, including which primes are ramified. -/
theorem matched_iff (h : ℚ) (k : ℤ) (r s : ℕ→ℤ) (p : ℕ)
    (he : Int.ModEq p (r p+k) (s p)) :
    (¬p∣(h+k).den ∧ (p:ℤ)∣(h+k).den*s p-(h+k).num) ↔
      (¬p∣h.den ∧ (p:ℤ)∣h.den*r p-h.num) := by
  rw [good_iff h k r s p he,Rat.add_intCast_den]

/-- The exact bilinear expression `v z − A` is invariant under rebasing,
including at the erased anchor. -/
lemma linear_invariant (h : ℚ) (x k : ℤ) : (h+k).den*(x+k)-(h+k).num = h.den*x-h.num := by
  rw [Rat.add_intCast_den,numerator_shift]; ring

/-- A single integer can equal the host iff the reduced denominator is one. -/
lemma integer_root {h : ℚ} {x : ℤ} (hr : (h.den:ℤ)*x=h.num) : h.den = 1 := by
  have hy : h = (x:ℚ) := by
    rw [←Rat.num_div_den h]
    apply (div_eq_iff (Nat.cast_ne_zero.mpr h.den_ne_zero)).mpr
    exact_mod_cast (by rw [mul_comm x]; exact hr.symm : h.num=x*h.den)
  simp [hy]

/-- At a nonintegral host, zero is a harmless sentinel *outside* `(0,H]`.
At an integer host, erase exactly that host, not its old pre-shift numerator. -/
def drop (h : ℚ) : ℤ := if h.den=1 then h.num else 0

lemma reduced_dvd_iff (h : ℚ) : (h.den:ℤ) ∣ h.num ↔ h.den=1 := by
  constructor
  · rintro ⟨x,hx⟩; exact integer_root hx.symm
  · intro hh; simp [hh]

/-- Literal arithmetic inside `CRT23.anchor`: no existence of a nonzero
integer root is assumed in the nonintegral case. -/
lemma anchor_one (h : ℚ) : (if (h.den:ℤ)∣h.num then h.num/h.den else (1:ℤ)-1) = drop h := by
  simp only [reduced_dvd_iff]
  by_cases hh : h.den=1 <;> simp [drop,hh]

lemma anchor_shift (a k : ℤ) (h : ℚ) :
    (if ((h+k).den:ℤ)∣(h+k).num then (h+k).num/(h+k).den else a+k-1) =
      (if (h.den:ℤ)∣h.num then h.num/h.den else a-1)+k := by
  simp only [reduced_dvd_iff]
  simp only [Rat.add_intCast_den,numerator_shift]
  by_cases hh : h.den=1 <;> simp [hh]; ring

lemma drop_ne_iff {h : ℚ} {x : ℤ} (hx : 0 < x) : x ≠ drop h ↔ (h.den:ℤ)*x ≠ h.num := by
  by_cases hh : h.den=1
  · simp [drop,hh]
  · simp only [drop,if_neg hh]
    exact iff_of_true hx.ne' (fun hr => hh (integer_root hr))

theorem clipped_set (h : ℚ) (H q : ℕ) (b : ℤ) :
    ((Ico 1 (1+(H:ℤ))).filter fun x => Int.ModEq q x b).erase (drop h) =
    (Ioc 0 (H:ℤ)).filter fun x => Int.ModEq q x b ∧ (h.den:ℤ)*x ≠ h.num := by
  rw [normalized_interval]
  ext x
  simp only [mem_erase,mem_filter,mem_Ioc]
  by_cases hx : 0 < x
  · rw [drop_ne_iff hx]; tauto
  · tauto

lemma height_plus_one (ε : ℝ) (hε : 0 < ε) : ∀ᶠ Y : ℝ in atTop,
    ∀ h : ℚ, |(h.num:ℝ)| ≤ h.den*Y^(1+ε/2) →
    |((h+1).num:ℝ)| ≤ (h+1).den*Y^(1+ε) := by
  filter_upwards [eventually_ge_atTop 1,(tendsto_rpow_atTop (by linarith : 0 < ε/2)).eventually_ge_atTop 2] with Y hY hy h hh
  have hy' := one_le_rpow hY (by linarith : (0:ℝ) ≤ 1+ε/2)
  have hab : Y^(1+ε/2)+1 ≤ Y^(1+ε) := by
    have he : Y^(1+ε) = Y^(1+ε/2)*Y^(ε/2) := by
      rw [←rpow_add (by linarith : 0<Y)]; congr 1; ring
    rw [he]
    nlinarith [mul_le_mul_of_nonneg_left hy (le_trans zero_le_one hy')]
  change |(((h+(1:ℤ)).num:ℤ):ℝ)| ≤ (h+(1:ℤ)).den*Y^(1+ε)
  rw [Rat.add_intCast_den,numerator_shift]
  push_cast
  calc
    _ ≤ |(h.num:ℝ)|+(h.den:ℝ) := by simpa using abs_add_le (h.num:ℝ) (h.den:ℝ)
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hab (Nat.cast_nonneg (α:=ℝ) h.den)]

end Erdos970.Origin13
