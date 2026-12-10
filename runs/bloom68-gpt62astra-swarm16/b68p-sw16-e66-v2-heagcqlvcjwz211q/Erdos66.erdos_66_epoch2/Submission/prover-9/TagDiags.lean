import Submission.ShiftIndex
import FormalConjecturesUtil

/-! # Diagonals of a mixed-radix tag sum

A tag in `Fin (T * J * J)` has digits of radices `T, J, J`, least significant
first. For fixed modular sum `h`, `tagDiags T J h` records the **ordinary**
sums of the three pairs of digits.
-/

namespace Erdos66.ShiftSmooth

open Finset

variable {T J : ℕ}

/-- Least significant (radix `T`) digit of a tag. -/
def tagA (r : Fin (T * J * J)) : ℕ := r.val % T

/-- Middle (radix `J`) digit of a tag. -/
def tagX (r : Fin (T * J * J)) : ℕ := r.val / T % J

/-- Most significant (radix `J`) digit of a tag. -/
def tagY (r : Fin (T * J * J)) : ℕ := r.val / (T * J)

/-- The three digits, least significant first. -/
def tagDigits (r : Fin (T * J * J)) : ℕ × ℕ × ℕ := (tagA r, tagX r, tagY r)

lemma tagDigits_bounds (hT : 0 < T) (hJ : 0 < J) (r : Fin (T * J * J)) :
    tagA r < T ∧ tagX r < J ∧ tagY r < J := by
  refine ⟨Nat.mod_lt _ hT, Nat.mod_lt _ hJ, (Nat.div_lt_iff_lt_mul (Nat.mul_pos hT hJ)).2 ?_⟩
  simpa only [Nat.mul_comm J (T * J)] using r.isLt

/-- The value of a triple, without reducing any of the digits. -/
def tagWeight (T J : ℕ) (d : ℕ × ℕ × ℕ) : ℕ := d.1 + T * (d.2.1 + J * d.2.2)

@[simp] lemma tagWeight_tagDigits (r : Fin (T * J * J)) :
    tagWeight T J (tagDigits r) = r.val := by
  simp only [tagWeight, tagDigits, tagA, tagX, tagY, ← Nat.div_div_eq_div_mul, Nat.mod_add_div]

lemma tagWeight_add (T J : ℕ) (u v : ℕ × ℕ × ℕ) :
    tagWeight T J (u + v) = tagWeight T J u + tagWeight T J v := by
  dsimp [tagWeight]; ring

lemma tagDigits_injective : Function.Injective (tagDigits (T := T) (J := J)) := by
  intro r t e
  apply Fin.ext
  simpa only [tagWeight_tagDigits] using congrArg (tagWeight T J) e

private lemma extend_lt {a b q n : ℕ} (ha : a < b) (hq : q < n) : a + b * q < b * n :=
  calc a + b * q < b + b * q := Nat.add_lt_add_right ha _
       _ = b * (q + 1) := by ring
       _ ≤ b * n := Nat.mul_le_mul_left _ hq

/-- Encode bounded digits as a tag (no modular reduction is needed). -/
def tagEncode (a l m : ℕ) (ha : a < T) (hl : l < J) (hm : m < J) : Fin (T * J * J) :=
  ⟨tagWeight T J (a, l, m), by simpa [tagWeight, Nat.mul_assoc] using extend_lt ha (extend_lt hl hm)⟩

@[simp] lemma tagDigits_tagEncode (a l m : ℕ) (ha : a < T) (hl : l < J) (hm : m < J) :
    tagDigits (tagEncode a l m ha hl hm) = (a, l, m) := by
  have hT := Nat.zero_lt_of_lt ha
  have hJ := Nat.zero_lt_of_lt hl
  simp [tagDigits, tagA, tagX, tagY, tagEncode, tagWeight, ← Nat.div_div_eq_div_mul,
    Nat.add_mul_div_left _ _ hT, Nat.add_mul_div_left _ _ hJ, Nat.mod_eq_of_lt ha,
    Nat.mod_eq_of_lt hl, Nat.div_eq_of_lt ha, Nat.div_eq_of_lt hl]

/-- The ordinary digit sums for the modularly complementary tags `r` and `h - r`. -/
def tagDiag (h r : Fin (T * J * J)) : ℕ × ℕ × ℕ := tagDigits r + tagDigits (h - r)

lemma tagWeight_tagDiag (h r : Fin (T * J * J)) :
    tagWeight T J (tagDiag h r) = r.val + (h - r).val := by
  simp only [tagDiag, tagWeight_add, tagWeight_tagDigits]

lemma tagDiag_modEq (h r : Fin (T * J * J)) :
    tagWeight T J (tagDiag h r) ≡ h.val [MOD T * J * J] := by
  let : NeZero (T * J * J) := ⟨(Nat.zero_lt_of_lt h.isLt).ne'⟩
  rw [Nat.ModEq, tagWeight_tagDiag, ← Fin.val_add, add_sub_cancel, Nat.mod_eq_of_lt h.isLt]

/-- Exactly the triples of ordinary digit sums attained when the tag sum is `h`. -/
def tagDiags (T J : ℕ) (h : Fin (T * J * J)) : Finset (ℕ × ℕ × ℕ) :=
  univ.image (tagDiag h)

lemma mem_tagDiags {h : Fin (T * J * J)} {d : ℕ × ℕ × ℕ} :
    d ∈ tagDiags T J h ↔ ∃ r : Fin (T * J * J), tagDiag h r = d := by
  simp [tagDiags]

lemma tagDiag_mem_tagDiags (h r : Fin (T * J * J)) : tagDiag h r ∈ tagDiags T J h :=
  mem_tagDiags.mpr ⟨r, rfl⟩

lemma tagDiags_modEq {h : Fin (T * J * J)} {d : ℕ × ℕ × ℕ} (hd : d ∈ tagDiags T J h) :
    tagWeight T J d ≡ h.val [MOD T * J * J] := by
  obtain ⟨r, rfl⟩ := mem_tagDiags.mp hd
  exact tagDiag_modEq h r

lemma tagDiags_bounds (hT : 0 < T) (hJ : 0 < J) {h : Fin (T * J * J)} {d : ℕ × ℕ × ℕ}
    (hd : d ∈ tagDiags T J h) : d.1 < 2*T ∧ d.2.1 < 2*J ∧ d.2.2 < 2*J := by
  obtain ⟨r, rfl⟩ := mem_tagDiags.mp hd
  obtain ⟨ha, hx, hy⟩ := tagDigits_bounds hT hJ r
  obtain ⟨ha', hx', hy'⟩ := tagDigits_bounds hT hJ (h - r)
  change tagA r + tagA (h-r) < 2*T ∧ tagX r + tagX (h-r) < 2*J ∧ tagY r + tagY (h-r) < 2*J
  omega

/-- The three side lengths of a diagonal box are bounded by their respective radices. -/
lemma tagDiag_lengths_le (T J : ℕ) (d : ℕ × ℕ × ℕ) :
    (shiftRange T d.1).card ≤ T ∧ (shiftRange J d.2.1).card ≤ J ∧ (shiftRange J d.2.2).card ≤ J :=
  ⟨card_shiftRange_le .., card_shiftRange_le .., card_shiftRange_le ..⟩

private lemma eq_of_digit_parts {b u v : ℕ} (hr : u ≡ v [MOD b]) (hq : u / b = v / b) : u = v :=
  calc u = u % b + b * (u / b) := (Nat.mod_add_div ..).symm
       _ = v % b + b * (v / b) := by rw [show u % b = v % b from hr, hq]
       _ = v := Nat.mod_add_div ..

/-- Peel off one digit of a congruence when its high bit (quotient) is known. -/
private lemma peel_radix {b n u v w z : ℕ} (hb : 0 < b)
    (e : u + b * w ≡ v + b * z [MOD b * n]) (hq : u / b = v / b) : u = v ∧ w ≡ z [MOD n] := by
  have hr : u ≡ v [MOD b] := by
    simpa only [Nat.ModEq, Nat.add_mul_mod_self_left] using e.of_dvd (dvd_mul_right b n)
  obtain rfl := eq_of_digit_parts hr hq
  exact ⟨rfl, Nat.ModEq.mul_left_cancel' hb.ne' (Nat.ModEq.add_left_cancel' _ e)⟩

/-- Each sum digit is less than twice its radix. The three one-bit quotients determine
all three remainders, successively, since the weighted sum is fixed modulo `T*J*J`. -/
theorem card_tagDiags_le (hT : 0 < T) (hJ : 0 < J) (h : Fin (T * J * J)) :
    (tagDiags T J h).card ≤ 8 := by
  let bits (d : ℕ × ℕ × ℕ) := (d.1 / T, d.2.1 / J, d.2.2 / J)
  let cube := range 2 ×ˢ (range 2 ×ˢ range 2)
  have hcube : cube.card = 8 := by simp [cube]
  rw [← hcube]
  apply card_le_card_of_injOn bits
  · intro d hd
    obtain ⟨hs, hk, hj⟩ := tagDiags_bounds hT hJ hd
    change bits d ∈ cube
    simp only [bits, cube, mem_product, mem_range]
    exact ⟨(Nat.div_lt_iff_lt_mul hT).2 hs, (Nat.div_lt_iff_lt_mul hJ).2 hk,
      (Nat.div_lt_iff_lt_mul hJ).2 hj⟩
  · intro d hd e he hbits
    have hw := (tagDiags_modEq hd).trans (tagDiags_modEq he).symm
    rw [Nat.mul_assoc] at hw
    obtain ⟨hs, hrest⟩ := peel_radix hT hw (congrArg Prod.fst hbits)
    obtain ⟨hk, hj⟩ := peel_radix hJ hrest (congrArg (fun t => t.2.1) hbits)
    exact Prod.ext hs (Prod.ext hk (eq_of_digit_parts hj (congrArg (fun t => t.2.2) hbits)))

/-- All ways of choosing the three first digits on an ordinary sum diagonal. -/
def tagDiagBox (T J : ℕ) (d : ℕ × ℕ × ℕ) : Finset (ℕ × ℕ × ℕ) :=
  shiftRange T d.1 ×ˢ (shiftRange J d.2.1 ×ˢ shiftRange J d.2.2)

lemma tagDigits_mem_tagDiagBox (hT : 0 < T) (hJ : 0 < J) (h r : Fin (T * J * J)) :
    tagDigits r ∈ tagDiagBox T J (tagDiag h r) := by
  have digit {B u v : ℕ} (hu : u < B) (hv : v < B) : u ∈ shiftRange B (u + v) := by
    simpa using And.intro hu hv
  obtain ⟨ha, hx, hy⟩ := tagDigits_bounds hT hJ r
  obtain ⟨ha', hx', hy'⟩ := tagDigits_bounds hT hJ (h - r)
  exact mem_product.mpr ⟨digit ha ha', mem_product.mpr ⟨digit hx hx', digit hy hy'⟩⟩

/-- Every attained diagonal has positive length in each coordinate. -/
lemma tagDiags_lengths_pos (hT : 0 < T) (hJ : 0 < J) {h : Fin (T * J * J)} {d : ℕ × ℕ × ℕ}
    (hd : d ∈ tagDiags T J h) :
    0 < (shiftRange T d.1).card ∧ 0 < (shiftRange J d.2.1).card ∧ 0 < (shiftRange J d.2.2).card := by
  obtain ⟨r, rfl⟩ := mem_tagDiags.mp hd
  have hb := tagDigits_mem_tagDiagBox hT hJ h r
  simp only [tagDiagBox, mem_product] at hb
  exact ⟨card_pos.mpr ⟨_, hb.1⟩, card_pos.mpr ⟨_, hb.2.1⟩, card_pos.mpr ⟨_, hb.2.2⟩⟩

/-- For a fixed attained diagonal, its box is precisely the decoded fiber. In particular
there are no compatibility conditions between the three digit splits. -/
theorem mem_tagDiagBox_iff (hT : 0 < T) (hJ : 0 < J) {h : Fin (T * J * J)} {d u : ℕ × ℕ × ℕ}
    (hd : d ∈ tagDiags T J h) :
    u ∈ tagDiagBox T J d ↔ ∃ r : Fin (T * J * J), tagDiag h r = d ∧ tagDigits r = u := by
  constructor
  · rcases d with ⟨s, k, j⟩
    rcases u with ⟨a, l, m⟩
    intro hu
    simp only [tagDiagBox, mem_product, mem_shiftRange] at hu
    obtain ⟨⟨ha, has, ha'⟩, ⟨hl, hlk, hl'⟩, ⟨hm, hmj, hm'⟩⟩ := hu
    let r := tagEncode a l m ha hl hm
    let t := tagEncode (s-a) (k-l) (j-m) ha' hl' hm'
    have hAdd : (a, l, m) + (s-a, k-l, j-m) = (s, k, j) := by
      simp only [Prod.mk_add_mk, Nat.add_sub_of_le has, Nat.add_sub_of_le hlk, Nat.add_sub_of_le hmj]
    have hsum : r.val + t.val = tagWeight T J (s, k, j) :=
      (tagWeight_add T J (a, l, m) (s-a, k-l, j-m)).symm.trans (congrArg (tagWeight T J) hAdd)
    let : NeZero (T * J * J) := ⟨(Nat.zero_lt_of_lt h.isLt).ne'⟩
    have ht : h - r = t := by
      symm
      apply eq_sub_iff_add_eq.mpr
      apply Fin.ext
      rw [Fin.val_add, Nat.add_comm t.val r.val, hsum]
      simpa only [Nat.ModEq, Nat.mod_eq_of_lt h.isLt] using tagDiags_modEq hd
    refine ⟨r, ?_, tagDigits_tagEncode ..⟩
    rw [tagDiag, ht]
    simpa only [r, t, tagDigits_tagEncode] using hAdd
  · rintro ⟨r, rfl, rfl⟩
    exact tagDigits_mem_tagDiagBox hT hJ h r

/-- Disintegrate the tag sum into at most eight ordinary diagonals. The arguments of
`F` are the three digits of `r`, followed by the three digits of `h - r`. -/
theorem sum_fin_eq_sum_tagDiags {M : Type*} [AddCommMonoid M] (hT : 0 < T) (hJ : 0 < J)
    (h : Fin (T * J * J)) (F : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → M) :
    (∑ r : Fin (T * J * J),
      F (tagA r) (tagX r) (tagY r) (tagA (h-r)) (tagX (h-r)) (tagY (h-r))) =
    ∑ d ∈ tagDiags T J h, ∑ a ∈ shiftRange T d.1, ∑ l ∈ shiftRange J d.2.1,
      ∑ m ∈ shiftRange J d.2.2, F a l m (d.1-a) (d.2.1-l) (d.2.2-m) := by
  let K (r : Fin (T * J * J)) := F (tagA r) (tagX r) (tagY r) (tagA (h-r)) (tagX (h-r)) (tagY (h-r))
  let D (d u : ℕ × ℕ × ℕ) := F u.1 u.2.1 u.2.2 (d.1-u.1) (d.2.1-u.2.1) (d.2.2-u.2.2)
  calc (∑ r, K r) = ∑ d ∈ tagDiags T J h, ∑ r : Fin (T * J * J) with tagDiag h r = d, K r :=
          (sum_fiberwise_of_maps_to (fun r _ => tagDiag_mem_tagDiags h r) K).symm
       _ = ∑ d ∈ tagDiags T J h, ∑ u ∈ tagDiagBox T J d, D d u := by
          refine sum_congr rfl fun d hd => sum_nbij tagDigits ?_ tagDigits_injective.injOn ?_ ?_
          · intro r hr
            exact (mem_tagDiagBox_iff hT hJ hd).mpr ⟨r, (mem_filter.mp hr).2, rfl⟩
          · intro u hu
            obtain ⟨r, hr, rfl⟩ := (mem_tagDiagBox_iff hT hJ hd).mp hu
            exact ⟨r, mem_filter.mpr ⟨mem_univ _, hr⟩, rfl⟩
          · intro r hr
            obtain rfl := (mem_filter.mp hr).2
            simp [K, D, tagDiag, tagDigits]
       _ = _ := by simp only [tagDiagBox, sum_product, D]

/-- The total number of digit splits over all attained diagonals is exactly the tag modulus. -/
theorem sum_tagDiags_lengths (hT : 0 < T) (hJ : 0 < J) (h : Fin (T * J * J)) :
    ∑ d ∈ tagDiags T J h,
      (shiftRange T d.1).card * (shiftRange J d.2.1).card * (shiftRange J d.2.2).card = T * J * J := by
  simpa [nsmul_eq_mul, Nat.mul_assoc] using
    (sum_fin_eq_sum_tagDiags hT hJ h (fun _ _ _ _ _ _ => (1 : ℕ))).symm

end Erdos66.ShiftSmooth
