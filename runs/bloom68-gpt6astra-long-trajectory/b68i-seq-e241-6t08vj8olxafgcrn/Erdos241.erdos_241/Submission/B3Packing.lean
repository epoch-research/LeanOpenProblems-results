import FormalConjecturesUtil

/-!
# Strong B₃ sets: reduced signed sums and an elementary packing bound

`StrongB3` is exactly the multiset condition used for `r = 3` in
`Submission/Spec.lean`.  In particular, repeated summands are allowed.
This file is independent of that file and of its conjectural declarations.

The signed sums in this file are integer sums, never truncated natural
subtractions.  Unordered pairs retain their multiplicities.

## Main results

* `StrongB3.signed_sum_injective`: injectivity for `a ≤ b` and `c ∉ {a, b}`.
* `StrongB3.signedSum_injOn`: the corresponding map on unordered triples.
* `card_reducedTriples`: exactly `m²(m - 1)/2` triples, where `m = A.card`.
* `StrongB3.card_packedValues_exact`: adding `A` gives `m²(m - 1)/2 + m` values.
* `StrongB3.packing_bound`: for `A ⊆ Icc 1 N`,
  `m²(m - 1) + 2m ≤ 6N - 4` (with natural subtraction).
* `StrongB3.cubic_bound`: in particular, `m³ ≤ 6N + m²`.

These are elementary packing estimates.  They do not settle the unresolved
asymptotic conjecture in the specification.
-/

namespace B3Packing

open Finset

/-- The strong B₃ property, including multisets with repeated elements. -/
def StrongB3 (A : Finset ℕ) : Prop :=
  ∀ m₁ m₂ : Multiset ℕ,
    m₁.card = 3 → m₂.card = 3 →
    (∀ x ∈ m₁, x ∈ A) → (∀ x ∈ m₂, x ∈ A) →
    m₁.sum = m₂.sum → m₁ = m₂

/-- A reusable multiset version of reduced signed-sum injectivity.
The two positive summands can be equal, but the negative summand must not
occur in the positive multiset. -/
theorem StrongB3.reduced_signed_sum_eq {A : Finset ℕ} (hA : StrongB3 A)
    {p q : Multiset ℕ} {c d : ℕ}
    (hp : p.card = 2) (hq : q.card = 2)
    (hpA : ∀ x ∈ p, x ∈ A) (hqA : ∀ x ∈ q, x ∈ A)
    (hcA : c ∈ A) (hdA : d ∈ A)
    (hcp : c ∉ p) (hdq : d ∉ q)
    (hs : (p.sum : ℤ) - (c : ℤ) = (q.sum : ℤ) - (d : ℤ)) :
    p = q ∧ c = d := by
  have hsum : (d ::ₘ p).sum = (c ::ₘ q).sum := by
    simp only [Multiset.sum_cons]
    omega
  have heq : d ::ₘ p = c ::ₘ q := hA _ _ (by simp [hp]) (by simp [hq])
    (by intro x hx; rcases Multiset.mem_cons.mp hx with rfl | hx
        · exact hdA
        · exact hpA x hx)
    (by intro x hx; rcases Multiset.mem_cons.mp hx with rfl | hx
        · exact hcA
        · exact hqA x hx)
    hsum
  have hcd : c = d := by
    have hm : c ∈ d ::ₘ p := heq.symm ▸ Multiset.mem_cons_self c q
    exact (Multiset.mem_cons.mp hm).resolve_right hcp
  subst d
  exact ⟨(Multiset.cons_inj_right c).mp heq, rfl⟩

/-- Reduced signed sums cannot be elements of the original B₃ set. -/
theorem StrongB3.reduced_signed_sum_ne_mem {A : Finset ℕ} (hA : StrongB3 A)
    {p : Multiset ℕ} {c x : ℕ}
    (hp : p.card = 2) (hpA : ∀ y ∈ p, y ∈ A)
    (hcA : c ∈ A) (hcp : c ∉ p) (hxA : x ∈ A) :
    (p.sum : ℤ) - (c : ℤ) ≠ (x : ℤ) := by
  intro hs
  have hsum : (c ::ₘ p).sum = (c ::ₘ c ::ₘ x ::ₘ (0 : Multiset ℕ)).sum := by
    simp only [Multiset.sum_cons, Multiset.sum_zero]
    omega
  have heq : c ::ₘ p = c ::ₘ c ::ₘ x ::ₘ (0 : Multiset ℕ) :=
    hA _ _ (by simp [hp]) (by simp)
      (by intro y hy; rcases Multiset.mem_cons.mp hy with rfl | hy
          · exact hcA
          · exact hpA y hy)
      (by simpa using And.intro hcA (And.intro hcA hxA))
      hsum
  have hpq := (Multiset.cons_inj_right c).mp heq
  apply hcp
  rw [hpq]
  simp

/-- The concrete `a ≤ b` formulation of reduced signed-sum injectivity. -/
theorem StrongB3.signed_sum_injective {A : Finset ℕ} (hA : StrongB3 A)
    {a b c a' b' c' : ℕ}
    (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A)
    (ha' : a' ∈ A) (hb' : b' ∈ A) (hc' : c' ∈ A)
    (hab : a ≤ b) (hab' : a' ≤ b')
    (hca : c ≠ a) (hcb : c ≠ b) (hca' : c' ≠ a') (hcb' : c' ≠ b')
    (hs : (a : ℤ) + (b : ℤ) - (c : ℤ) =
      (a' : ℤ) + (b' : ℤ) - (c' : ℤ)) :
    a = a' ∧ b = b' ∧ c = c' := by
  have heq := hA.reduced_signed_sum_eq
    (p := a ::ₘ b ::ₘ (0 : Multiset ℕ))
    (q := a' ::ₘ b' ::ₘ (0 : Multiset ℕ))
    (by simp) (by simp)
    (by simpa using And.intro ha hb) (by simpa using And.intro ha' hb')
    hc hc' (by simp [hca, hcb]) (by simp [hca', hcb']) (by simpa using hs)
  have hsum : a + b = a' + b' := by
    simpa using congrArg Multiset.sum heq.1
  have hmem : a = a' ∨ a = b' := by
    have hm : a ∈ a' ::ₘ b' ::ₘ (0 : Multiset ℕ) :=
      heq.1 ▸ Multiset.mem_cons_self a (b ::ₘ 0)
    simpa using hm
  rcases hmem with h | h
  · exact ⟨h, by omega, heq.2⟩
  · have hmem' : a' = a ∨ a' = b := by
      have hm : a' ∈ a ::ₘ b ::ₘ (0 : Multiset ℕ) :=
        heq.1.symm ▸ Multiset.mem_cons_self a' (b' ::ₘ 0)
      simpa using hm
    exact ⟨by omega, by omega, heq.2⟩

/-- An unordered positive pair together with a negative summand.
The first coordinate is the negative summand; `Sym2` allows diagonal pairs. -/
abbrev SignedTriple := Σ _ : ℕ, Sym2 ℕ

/-- All reduced signed triples from `A`.  The positive pair lies in `A \ {c}`. -/
def reducedTriples (A : Finset ℕ) : Finset SignedTriple :=
  A.sigma fun c ↦ (A.erase c).sym2

/-- Integer-valued signed sum of an unordered pair minus one element. -/
def signedSum (t : SignedTriple) : ℤ :=
  (t.2.toMultiset.sum : ℤ) - (t.1 : ℤ)

@[simp]
theorem signedSum_mk (c a b : ℕ) :
    signedSum ⟨c, s(a, b)⟩ = (a : ℤ) + (b : ℤ) - (c : ℤ) := by
  simp [signedSum, Sym2.toMultiset]

@[simp]
theorem mem_reducedTriples {A : Finset ℕ} {t : SignedTriple} :
    t ∈ reducedTriples A ↔ t.1 ∈ A ∧ ∀ x ∈ t.2, x ≠ t.1 ∧ x ∈ A := by
  simp [reducedTriples]

private theorem pair_multiset_injective :
    Function.Injective (Sym2.toMultiset : Sym2 ℕ → Multiset ℕ) := by
  intro p q hpq
  induction p using Sym2.ind with | _ a b =>
    induction q using Sym2.ind with | _ d e =>
      apply Sym2.eq_iff.mpr
      have hsum : a + b = d + e := by
        simpa [Sym2.toMultiset] using congrArg Multiset.sum hpq
      have hmem : a = d ∨ a = e := by
        have hm : a ∈ s(a, b).toMultiset := by simp
        rw [hpq] at hm
        simpa using hm
      rcases hmem with h | h
      · exact Or.inl ⟨h, by omega⟩
      · exact Or.inr ⟨h, by omega⟩

/-- The integer signed-sum map is injective on all reduced unordered triples. -/
theorem StrongB3.signedSum_injOn {A : Finset ℕ} (hA : StrongB3 A) :
    Set.InjOn signedSum (reducedTriples A) := by
  rintro ⟨c, p⟩ ht ⟨d, q⟩ hu hs
  obtain ⟨hc, hp⟩ := mem_reducedTriples.mp ht
  obtain ⟨hd, hq⟩ := mem_reducedTriples.mp hu
  have heq := hA.reduced_signed_sum_eq p.card_toMultiset q.card_toMultiset
    (fun x hx ↦ (hp x (Sym2.mem_toMultiset.mp hx)).2)
    (fun x hx ↦ (hq x (Sym2.mem_toMultiset.mp hx)).2)
    hc hd
    (by intro hm; exact (hp c (Sym2.mem_toMultiset.mp hm)).1 rfl)
    (by intro hm; exact (hq d (Sym2.mem_toMultiset.mp hm)).1 rfl)
    hs
  have hpq := pair_multiset_injective heq.1
  rcases heq.2 with rfl
  rcases hpq with rfl
  rfl

/-- No reduced signed sum is an element of `A`, viewed in `ℤ`. -/
theorem StrongB3.signedSum_ne_mem {A : Finset ℕ} (hA : StrongB3 A)
    {t : SignedTriple} (ht : t ∈ reducedTriples A) {x : ℕ} (hx : x ∈ A) :
    signedSum t ≠ (x : ℤ) := by
  obtain ⟨hc, hp⟩ := mem_reducedTriples.mp ht
  exact hA.reduced_signed_sum_ne_mem t.2.card_toMultiset
    (fun y hy ↦ (hp y (Sym2.mem_toMultiset.mp hy)).2) hc
    (by intro hm; exact (hp t.1 (Sym2.mem_toMultiset.mp hm)).1 rfl) hx

/-- For each negative summand there are `m.choose 2` unordered positive
pairs with repetition from the remaining `m - 1` elements. -/
theorem card_reducedTriples_choose (A : Finset ℕ) :
    (reducedTriples A).card = A.card * A.card.choose 2 := by
  rw [reducedTriples, Finset.card_sigma]
  calc
    (∑ c ∈ A, ((A.erase c).sym2).card) = ∑ _c ∈ A, A.card.choose 2 := by
      apply Finset.sum_congr rfl
      intro c hc
      rw [Finset.card_sym2, Finset.card_erase_of_mem hc,
        Nat.sub_add_cancel (Finset.card_pos.mpr ⟨c, hc⟩)]
    _ = A.card * A.card.choose 2 := by simp

private theorem two_mul_choose_two (m : ℕ) :
    2 * m.choose 2 = m * (m - 1) := by
  cases m with
  | zero => simp
  | succ k =>
    simpa [Nat.succ_eq_add_one, mul_comm] using (Nat.add_one_mul_choose_eq k 1).symm

/-- The denominator-free exact count of reduced unordered signed triples. -/
theorem two_mul_card_reducedTriples (A : Finset ℕ) :
    2 * (reducedTriples A).card = A.card ^ 2 * (A.card - 1) := by
  rw [card_reducedTriples_choose]
  calc
    2 * (A.card * A.card.choose 2) = A.card * (2 * A.card.choose 2) := by ring
    _ = A.card ^ 2 * (A.card - 1) := by rw [two_mul_choose_two]; ring

/-- Exact count `m²(m - 1)/2`; natural division is exact here. -/
theorem card_reducedTriples (A : Finset ℕ) :
    (reducedTriples A).card = A.card ^ 2 * (A.card - 1) / 2 := by
  have h := two_mul_card_reducedTriples A
  omega

/-- The reduced signed sums together with the original set, all in `ℤ`. -/
def packedValues (A : Finset ℕ) : Finset ℤ :=
  (reducedTriples A).image signedSum ∪ A.image (fun x : ℕ ↦ (x : ℤ))

/-- The two parts of the packing are disjoint. -/
theorem StrongB3.signedSums_disjoint {A : Finset ℕ} (hA : StrongB3 A) :
    Disjoint ((reducedTriples A).image signedSum) (A.image (fun x : ℕ ↦ (x : ℤ))) := by
  apply Finset.disjoint_left.mpr
  intro z hz hx
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨x, hx, heq⟩ := Finset.mem_image.mp hx
  exact hA.signedSum_ne_mem ht hx heq.symm

/-- Injectivity and disjointness give the cardinality of the packing. -/
theorem StrongB3.card_packedValues {A : Finset ℕ} (hA : StrongB3 A) :
    (packedValues A).card = (reducedTriples A).card + A.card := by
  rw [packedValues, Finset.card_union_of_disjoint hA.signedSums_disjoint,
    Finset.card_image_of_injOn hA.signedSum_injOn,
    Finset.card_image_of_injective A (Nat.cast_injective (R := ℤ))]

/-- Exact cardinality of all the packed values, including `A`. -/
theorem StrongB3.card_packedValues_exact {A : Finset ℕ} (hA : StrongB3 A) :
    (packedValues A).card = A.card ^ 2 * (A.card - 1) / 2 + A.card := by
  rw [hA.card_packedValues, card_reducedTriples]

/-- Each reduced signed sum lies in the integer interval `[2 - N, 2N - 1]`. -/
theorem signedSum_mem_Icc {A : Finset ℕ} {N : ℕ} (hAN : A ⊆ Finset.Icc 1 N)
    {t : SignedTriple} (ht : t ∈ reducedTriples A) :
    signedSum t ∈ Finset.Icc (2 - (N : ℤ)) (2 * (N : ℤ) - 1) := by
  rcases t with ⟨c, p⟩
  induction p using Sym2.ind with | _ a b =>
    obtain ⟨hc, hp⟩ := mem_reducedTriples.mp ht
    have haN := Finset.mem_Icc.mp (hAN (hp a (by simp)).2)
    have hbN := Finset.mem_Icc.mp (hAN (hp b (by simp)).2)
    have hcN := Finset.mem_Icc.mp (hAN hc)
    dsimp only at hcN
    simp only [signedSum_mk, Finset.mem_Icc]
    constructor <;> omega

/-- Both the reduced signed sums and the elements of `A` fit in the same
integer interval.  This also covers `N = 0`, when `A` is empty. -/
theorem packedValues_subset_Icc {A : Finset ℕ} {N : ℕ}
    (hAN : A ⊆ Finset.Icc 1 N) :
    packedValues A ⊆ Finset.Icc (2 - (N : ℤ)) (2 * (N : ℤ) - 1) := by
  intro z hz
  rcases Finset.mem_union.mp hz with hzS | hzA
  · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hzS
    exact signedSum_mem_Icc hAN ht
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hzA
    have hxN := Finset.mem_Icc.mp (hAN hx)
    simp only [Finset.mem_Icc]
    constructor <;> omega

/-- The basic packing count: `m²(m - 1)/2 + m ≤ 3N - 2`.
Subtraction on the right is natural subtraction, so the statement includes `N = 0`. -/
theorem StrongB3.packing_count {A : Finset ℕ} (hA : StrongB3 A)
    {N : ℕ} (hAN : A ⊆ Finset.Icc 1 N) :
    (reducedTriples A).card + A.card ≤ 3 * N - 2 := by
  have h := Finset.card_le_card (packedValues_subset_Icc hAN)
  rw [hA.card_packedValues, Int.card_Icc] at h
  have hi : (2 * (N : ℤ) - 1 + 1 - (2 - (N : ℤ))).toNat = 3 * N - 2 := by omega
  rwa [hi] at h

/-- The exact-count packing inequality, without reference to the triple domain. -/
theorem StrongB3.packing_count_exact {A : Finset ℕ} (hA : StrongB3 A)
    {N : ℕ} (hAN : A ⊆ Finset.Icc 1 N) :
    A.card ^ 2 * (A.card - 1) / 2 + A.card ≤ 3 * N - 2 := by
  simpa only [card_reducedTriples] using hA.packing_count hAN

/-- An explicit constant-6 packing bound, valid even for `N = 0`. -/
theorem StrongB3.packing_bound {A : Finset ℕ} (hA : StrongB3 A)
    {N : ℕ} (hAN : A ⊆ Finset.Icc 1 N) :
    A.card ^ 2 * (A.card - 1) + 2 * A.card ≤ 6 * N - 4 := by
  have hc := hA.packing_count hAN
  have ht := two_mul_card_reducedTriples A
  omega

/-- In particular, `|A|³ ≤ 6N + |A|²`: an elementary packing estimate,
not the unresolved asymptotic conjecture. -/
theorem StrongB3.cubic_bound {A : Finset ℕ} (hA : StrongB3 A)
    {N : ℕ} (hAN : A ⊆ Finset.Icc 1 N) :
    A.card ^ 3 ≤ 6 * N + A.card ^ 2 := by
  have h := hA.packing_bound hAN
  have hid : A.card ^ 3 = A.card ^ 2 * (A.card - 1) + A.card ^ 2 := by
    cases hm : A.card with
    | zero => simp
    | succ m => simp only [Nat.succ_sub_one]; ring
  omega

end B3Packing
