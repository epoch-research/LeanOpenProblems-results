import Submission.BoseChowla

/-!
# Elementary upper bounds for strong B₃ sets

The signed words `a + b - c`, with the positive pair unordered (and repetitions
allowed) and `c` different from both positive letters, are all distinct in a
strong B₃ set. Counting these words in `[-N, 2N]` gives
`#A * (#A).choose 2 ≤ 3 * N + 1`, hence `#A ^ 3 ≤ 6 * N + #A ^ 2 + 2`.

The final theorem also records the general stars-and-bars bound for strong Bᵣ
sets. This module does not import the conjecture statements or use them.
-/

namespace Erdos241.Bounds

/-- A negative letter together with an unordered pair of positive letters.
The positive letters can coincide with each other, but not with the negative
letter. -/
abbrev SignedWord (A : Finset ℕ) :=
  (c : A) × Sym (A.erase (c : ℕ)) 2

namespace SignedWord

/-- The positive letters of a signed word, as a multiset of natural numbers. -/
def positives {A : Finset ℕ} (w : SignedWord A) : Multiset ℕ :=
  w.2.val.map Subtype.val

/-- Signed words are evaluated in `ℤ`, so subtraction is not truncated. -/
def value {A : Finset ℕ} (w : SignedWord A) : ℤ :=
  (w.positives.sum : ℤ) - (w.1 : ℕ)

@[simp] theorem card_positives {A : Finset ℕ} (w : SignedWord A) :
    w.positives.card = 2 := by
  simp [positives]

theorem mem_positives {A : Finset ℕ} (w : SignedWord A) {a : ℕ}
    (ha : a ∈ w.positives) : a ∈ A := by
  obtain ⟨b, _, rfl⟩ := Multiset.mem_map.mp ha
  exact Finset.mem_of_mem_erase b.property

@[simp] theorem not_mem_positives {A : Finset ℕ} (w : SignedWord A) :
    (w.1 : ℕ) ∉ w.positives := by
  intro h
  obtain ⟨b, _, hb⟩ := Multiset.mem_map.mp h
  exact (Finset.mem_erase.mp b.property).1 hb

/-- Strong B₃ uniqueness forces equality of signed words: after cross-adding
the negative letters, the resulting triples coincide; the excluded negative
letter identifies the two negative letters, and they can then be cancelled. -/
theorem value_injective {A : Finset ℕ} (hB : BoseChowla.IsB 3 A) :
    Function.Injective (value (A := A)) := by
  intro w w' h
  have heq : (w'.1 : ℕ) ::ₘ w.positives = (w.1 : ℕ) ::ₘ w'.positives := by
    apply hB
    · simp
    · simp
    · intro a ha
      rcases Multiset.mem_cons.mp ha with rfl | ha
      · exact w'.1.property
      · exact w.mem_positives ha
    · intro a ha
      rcases Multiset.mem_cons.mp ha with rfl | ha
      · exact w.1.property
      · exact w'.mem_positives ha
    · simp only [Multiset.sum_cons]
      dsimp only [value] at h
      omega
  have hneg : w.1 = w'.1 := by
    apply Subtype.ext
    have hmem : (w.1 : ℕ) ∈ (w'.1 : ℕ) ::ₘ w.positives := by
      rw [heq]
      exact Multiset.mem_cons_self _ _
    rcases Multiset.mem_cons.mp hmem with hneg | hmem
    · exact hneg
    · exact False.elim (w.not_mem_positives hmem)
  rcases w with ⟨c, m⟩
  rcases w' with ⟨d, n⟩
  dsimp only at hneg
  subst d
  have hmn : m = n := by
    apply Sym.ext
    apply Multiset.map_injective (f := fun a : A.erase (c : ℕ) ↦ (a : ℕ))
      Subtype.val_injective
    exact (Multiset.cons_inj_right (c : ℕ)).mp heq
  exact congrArg (Sigma.mk c) hmn

/-- Every signed value lies in the integer interval `[-N, 2N]`. -/
theorem value_mem_Icc {A : Finset ℕ} {N : ℕ}
    (hA : A ⊆ Finset.Icc 1 N) (w : SignedWord A) :
    w.value ∈ Finset.Icc (-(N : ℤ)) (2 * (N : ℤ)) := by
  have hc : (w.1 : ℕ) ≤ N := (Finset.mem_Icc.mp (hA w.1.property)).2
  have hs : w.positives.sum ≤ 2 * N := by
    have hb : ∀ a ∈ w.positives, a ≤ N :=
      fun a ha ↦ (Finset.mem_Icc.mp (hA (w.mem_positives ha))).2
    simpa using w.positives.sum_le_card_nsmul N hb
  simp only [Finset.mem_Icc, value]
  omega

end SignedWord

/-- There are `k * choose(k, 2)` signed words on an alphabet of cardinality `k`.
This includes words with two equal positive letters. -/
theorem card_signedWord (A : Finset ℕ) :
    Fintype.card (SignedWord A) = A.card * A.card.choose 2 := by
  classical
  rw [Fintype.card_sigma]
  calc
    (∑ c : A, Fintype.card (Sym (A.erase (c : ℕ)) 2)) =
        ∑ _c : A, A.card.choose 2 := by
      apply Finset.sum_congr rfl
      intro c _
      rw [Sym.card_sym_eq_choose, Fintype.card_coe]
      congr 1
      have hc := Finset.card_erase_add_one c.property
      omega
    _ = A.card * A.card.choose 2 := by simp

/-- The signed-sum counting bound, with sharp leading constant `6` in its
cubic form. No positivity assumption on `N` or nonemptiness assumption on `A`
is needed. -/
theorem signed_sum_bound {A : Finset ℕ} {N : ℕ}
    (hA : A ⊆ Finset.Icc 1 N) (hB : BoseChowla.IsB 3 A) :
    A.card * A.card.choose 2 ≤ 3 * N + 1 := by
  classical
  let e (w : SignedWord A) : ↥(Finset.Icc (-(N : ℤ)) (2 * (N : ℤ))) :=
    ⟨w.value, w.value_mem_Icc hA⟩
  have he : Function.Injective e := by
    intro w w' h
    exact SignedWord.value_injective hB (congrArg Subtype.val h)
  have hc := Fintype.card_le_of_injective e he
  rw [card_signedWord, Fintype.card_coe, Int.card_Icc] at hc
  have hi : 2 * (N : ℤ) + 1 - -(N : ℤ) = (3 * N + 1 : ℕ) := by omega
  simpa only [hi, Int.toNat_natCast] using hc

private theorem two_mul_choose_two (k : ℕ) :
    2 * k.choose 2 = k * (k - 1) := by
  have h := Nat.descFactorial_eq_factorial_mul_choose k 2
  simpa [Nat.descFactorial_succ, Nat.mul_comm] using h.symm

/-- The equivalent signed-sum bound written with natural-number division. -/
theorem signed_sum_div_bound {A : Finset ℕ} {N : ℕ}
    (hA : A ⊆ Finset.Icc 1 N) (hB : BoseChowla.IsB 3 A) :
    A.card ^ 2 * (A.card - 1) / 2 ≤ 3 * N + 1 := by
  have heq : A.card ^ 2 * (A.card - 1) =
      (A.card * A.card.choose 2) * 2 := by
    have h := congrArg (fun n : ℕ ↦ A.card * n) (two_mul_choose_two A.card)
    nlinarith
  rw [heq, Nat.mul_div_cancel _ (by decide : 0 < 2)]
  exact signed_sum_bound hA hB

/-- A division-free polynomial version of the signed-sum bound. -/
theorem signed_sum_polynomial_bound {A : Finset ℕ} {N : ℕ}
    (hA : A ⊆ Finset.Icc 1 N) (hB : BoseChowla.IsB 3 A) :
    A.card ^ 3 ≤ 6 * N + A.card ^ 2 + 2 := by
  by_cases hk : A.card = 0
  · simp [hk]
  have hsub : A.card - 1 + 1 = A.card :=
    Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hk)
  have hchoose := congrArg (fun n : ℕ ↦ A.card * n) (two_mul_choose_two A.card)
  have hpoly := congrArg (fun n : ℕ ↦ A.card ^ 2 * n) hsub
  have hbound := Nat.mul_le_mul_left 2 (signed_sum_bound hA hB)
  nlinarith

/-- General stars and bars: distinct unordered `r`-sums inject into `[r, rN]`.
Adapted from the independently verified elementary counting argument. -/
theorem counting_bound {A : Finset ℕ} {N r : ℕ}
    (hA : A ⊆ Finset.Icc 1 N) (hB : BoseChowla.IsB r A) :
    (A.card + r - 1).choose r ≤ r * N + 1 - r := by
  classical
  let g (s : Sym A r) : Multiset ℕ := s.val.map Subtype.val
  have hgcard (s : Sym A r) : (g s).card = r := by
    simp [g]
  have hgmem (s : Sym A r) (a : ℕ) (ha : a ∈ g s) : a ∈ A := by
    obtain ⟨b, _, rfl⟩ := Multiset.mem_map.mp ha
    exact b.property
  have hbounds (s : Sym A r) : r ≤ (g s).sum ∧ (g s).sum ≤ r * N := by
    constructor
    · have hb : ∀ a ∈ g s, 1 ≤ a :=
        fun a ha ↦ (Finset.mem_Icc.mp (hA (hgmem s a ha))).1
      simpa [hgcard] using Multiset.card_nsmul_le_sum (s := g s) (a := 1) hb
    · have hb : ∀ a ∈ g s, a ≤ N :=
        fun a ha ↦ (Finset.mem_Icc.mp (hA (hgmem s a ha))).2
      simpa [hgcard] using (g s).sum_le_card_nsmul N hb
  let e (s : Sym A r) : ↥(Finset.Icc r (r * N)) :=
    ⟨(g s).sum, Finset.mem_Icc.mpr (hbounds s)⟩
  have he : Function.Injective e := by
    intro s t hst
    apply Sym.ext
    apply Multiset.map_injective (f := fun a : A ↦ (a : ℕ)) Subtype.val_injective
    exact hB (g s) (g t) (hgcard s) (hgcard t) (hgmem s) (hgmem t)
      (congrArg Subtype.val hst)
  have hc := Fintype.card_le_of_injective e he
  simpa [Sym.card_sym_eq_choose] using hc

end Erdos241.Bounds
