import Mathlib

/-!
# Wilson reflection and factorial-image bounds

These are unconditional finite statements related to Erdős problem 478.  They
are independent of the (open) asymptotic limit in the problem specification.
-/

namespace Erdos478

/-- Wilson reflection: complementary factorials multiply to the indicated sign. -/
theorem wilson_reflection (p k : ℕ) (hp : p.Prime) (hk : k < p) :
    (k.factorial : ZMod p) * ((p - 1 - k).factorial : ZMod p) =
      (-1 : ZMod p) ^ (k + 1) := by
  let : Fact p.Prime := ⟨hp⟩
  have hk' : k ≤ p - 1 := by omega
  have hk'' : k ≤ p := by omega
  have hprod := congrArg (fun n : ℕ => (n : ZMod p))
    (Nat.factorial_mul_descFactorial hk')
  simp only [Nat.cast_mul, ZMod.cast_descFactorial hk'', ZMod.wilsons_lemma] at hprod
  have h : (-1 : ZMod p) ^ k *
      ((k.factorial : ZMod p) * ((p - 1 - k).factorial : ZMod p)) = -1 := by
    calc
      _ = ((p - 1 - k).factorial : ZMod p) *
          ((-1 : ZMod p) ^ k * (k.factorial : ZMod p)) := by ring
      _ = -1 := hprod
  have hsign : (-1 : ZMod p) ^ k * (-1 : ZMod p) ^ k = 1 := by
    rw [← mul_pow]
    simp
  calc
    (k.factorial : ZMod p) * ((p - 1 - k).factorial : ZMod p) =
        (-1 : ZMod p) ^ k * ((-1 : ZMod p) ^ k *
          ((k.factorial : ZMod p) * ((p - 1 - k).factorial : ZMod p))) := by
      rw [← mul_assoc, hsign, one_mul]
    _ = (-1 : ZMod p) ^ (k + 1) := by rw [h, pow_succ]

/--
If every element of `r ⊆ s` has an equal-image representative in `s` outside
`r`, then the image of `s` has at least `r.card` fewer elements than `s`.
The representatives are not required to be distinct.
-/
theorem card_image_add_card_le_of_repeated {α β : Type*} [DecidableEq β]
    (s r : Finset α) (f : α → β) (hr : r ⊆ s)
    (hrepeat : ∀ a ∈ r, ∃ u ∈ s, u ∉ r ∧ f a = f u) :
    (s.image f).card + r.card ≤ s.card := by
  classical
  have himage : s.image f ⊆ (s \ r).image f := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    by_cases hxr : x ∈ r
    · obtain ⟨u, hu, hur, hfu⟩ := hrepeat x hxr
      exact Finset.mem_image.mpr ⟨u, Finset.mem_sdiff.mpr ⟨hu, hur⟩, hfu.symm⟩
    · exact Finset.mem_image.mpr ⟨x, Finset.mem_sdiff.mpr ⟨hx, hxr⟩, rfl⟩
  have hcard : (s.image f).card ≤ (s \ r).card :=
    (Finset.card_le_card himage).trans Finset.card_image_le
  have hdiff := Finset.card_sdiff_add_card_eq_card hr
  omega

/--
If two distinct elements of a finite domain each have a representative outside
those two elements, deleting them preserves the image.  Their representatives
may coincide; in particular, a fibre of size at least three is allowed.
-/
theorem card_image_add_two_le_of_repeated {α β : Type*} [DecidableEq β]
    (s : Finset α) (f : α → β) {a b u v : α}
    (ha : a ∈ s) (hb : b ∈ s) (hab : a ≠ b)
    (hu : u ∈ s) (hv : v ∈ s)
    (hua : u ≠ a) (hub : u ≠ b) (hva : v ≠ a) (hvb : v ≠ b)
    (hfa : f a = f u) (hfb : f b = f v) :
    (s.image f).card + 2 ≤ s.card := by
  classical
  have hr : ({a, b} : Finset α) ⊆ s := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hrepeat : ∀ x ∈ ({a, b} : Finset α),
      ∃ w ∈ s, w ∉ ({a, b} : Finset α) ∧ f x = f w := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact ⟨u, hu, by simp [hua, hub], hfa⟩
    · exact ⟨v, hv, by simp [hva, hvb], hfb⟩
  simpa only [Finset.card_pair hab] using
    card_image_add_card_le_of_repeated s {a, b} f hr hrepeat

/-- The index `p - 2` has the same factorial residue as index `1`. -/
theorem factorial_sub_two_eq_one (p : ℕ) (hp : p.Prime) :
    ((p - 2).factorial : ZMod p) = 1 := by
  have h := wilson_reflection p 1 hp hp.one_lt
  simpa [Nat.sub_sub] using h

/-- When `p ≡ 3 (mod 4)`, the middle factorial is a square root of one. -/
theorem midpoint_factorial_eq_one_or_neg_one (p : ℕ) (hp : p.Prime)
    (hmod : p % 4 = 3) :
    (((p - 1) / 2).factorial : ZMod p) = 1 ∨
      (((p - 1) / 2).factorial : ZMod p) = -1 := by
  let : Fact p.Prime := ⟨hp⟩
  have hk : (p - 1) / 2 < p := by omega
  have hflip : p - 1 - (p - 1) / 2 = (p - 1) / 2 := by omega
  have heven : Even ((p - 1) / 2 + 1) := by
    rw [Nat.even_iff]
    omega
  have hsquare : (((p - 1) / 2).factorial : ZMod p) ^ 2 = 1 := by
    simpa only [hflip, heven.neg_one_pow, pow_two] using
      wilson_reflection p ((p - 1) / 2) hp hk
  exact sq_eq_one_iff.mp hsquare

/-- The first repeated factorial residue, expressed using natural-number remainders. -/
theorem factorial_sub_two_mod_eq_factorial_one (p : ℕ) (hp : p.Prime) :
    (p - 2).factorial % p = (1 : ℕ).factorial % p := by
  apply (ZMod.natCast_eq_natCast_iff' _ _ p).mp
  simpa using factorial_sub_two_eq_one p hp

/-- The middle factorial repeats either the first or the last factorial residue. -/
theorem midpoint_factorial_mod_repeats (p : ℕ) (hp : p.Prime)
    (hmod : p % 4 = 3) :
    ((p - 1) / 2).factorial % p = (1 : ℕ).factorial % p ∨
      (p - 1).factorial % p = ((p - 1) / 2).factorial % p := by
  let : Fact p.Prime := ⟨hp⟩
  rcases midpoint_factorial_eq_one_or_neg_one p hp hmod with h | h
  · left
    apply (ZMod.natCast_eq_natCast_iff' _ _ p).mp
    simpa using h
  · right
    apply (ZMod.natCast_eq_natCast_iff' _ _ p).mp
    calc
      ((p - 1).factorial : ZMod p) = -1 := ZMod.wilsons_lemma p
      _ = (((p - 1) / 2).factorial : ZMod p) := h.symm

/--
For every prime `p > 5` congruent to `3` modulo `4`, the factorial residues
appearing in the Erdős 478 specification have cardinality at most `p - 3`.
-/
theorem factorial_residue_image_card_le (p : ℕ) (hp : p.Prime)
    (hp5 : 5 < p) (hmod : p % 4 = 3) :
    ((Finset.Ico 1 p).image (fun k => k.factorial % p)).card ≤ p - 3 := by
  let m := (p - 1) / 2
  have horder : 1 < m ∧ m < p - 2 ∧ p - 2 < p - 1 ∧ p - 1 < p := by
    dsimp [m]
    omega
  have h1 : 1 ∈ Finset.Ico 1 p := by simp [Finset.mem_Ico]; omega
  have hm : m ∈ Finset.Ico 1 p := by simp [Finset.mem_Ico]; omega
  have htwo : p - 2 ∈ Finset.Ico 1 p := by simp [Finset.mem_Ico]; omega
  have hlast : p - 1 ∈ Finset.Ico 1 p := by simp [Finset.mem_Ico]; omega
  have htwo_repeat : (p - 2).factorial % p = (1 : ℕ).factorial % p :=
    factorial_sub_two_mod_eq_factorial_one p hp
  have hmid_repeat : m.factorial % p = (1 : ℕ).factorial % p ∨
      (p - 1).factorial % p = m.factorial % p := by
    simpa only [m] using midpoint_factorial_mod_repeats p hp hmod
  have hbound : ((Finset.Ico 1 p).image (fun k => k.factorial % p)).card + 2 ≤ p - 1 := by
    rcases hmid_repeat with hmid | hmid
    · have h := card_image_add_two_le_of_repeated (Finset.Ico 1 p)
        (fun k => k.factorial % p) (a := p - 2) (b := m) (u := 1) (v := 1)
        htwo hm (by omega) h1 h1 (by omega) (by omega) (by omega) (by omega)
        htwo_repeat hmid
      simpa only [Nat.card_Ico] using h
    · have h := card_image_add_two_le_of_repeated (Finset.Ico 1 p)
        (fun k => k.factorial % p) (a := p - 2) (b := p - 1) (u := 1) (v := m)
        htwo hlast (by omega) h1 hm (by omega) (by omega) (by omega) (by omega)
        htwo_repeat hmid
      simpa only [Nat.card_Ico] using h
  omega

end Erdos478
