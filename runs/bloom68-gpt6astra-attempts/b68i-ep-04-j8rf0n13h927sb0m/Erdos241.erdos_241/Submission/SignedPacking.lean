import Submission.BoseChowla

/-!
# Signed packing for finite strong B₃ sets

This is an auxiliary finite upper bound, independent of `Submission.Spec` and
without any asymptotic or solution claim. The main results are `card_bound`,
`polynomial_bound` (subtraction-free), and `cubic_bound`.

Unordered pairs in `A.erase c` include diagonal pairs, so repetitions are allowed.
Their translated signed values, together with the translated points of `A`,
are distinct and lie in `[2, 3 * N - 1]`.
-/

namespace BoseChowla
namespace SignedPacking

private lemma pair_mem_erase {A : Finset ℕ} {c x : ℕ} {p : Sym2 ℕ}
    (hp : p ∈ (A.erase c).sym2) (hx : x ∈ p.toMultiset) : x ∈ A.erase c :=
  Finset.mem_sym2_iff.mp hp x (Sym2.mem_toMultiset.mp hx)

private lemma toMultiset_injective : Function.Injective (Sym2.toMultiset (α := ℕ)) := by
  intro p q hpq
  apply Sym2.ext
  intro x
  rw [← Sym2.mem_toMultiset, ← Sym2.mem_toMultiset, hpq]

private def indices (A : Finset ℕ) : Finset (Σ _ : ℕ, Sym2 ℕ) :=
  A.sigma fun c ↦ (A.erase c).sym2

private def value (N : ℕ) (x : Σ _ : ℕ, Sym2 ℕ) : ℕ :=
  x.2.toMultiset.sum + (N - x.1)

/-- Equality of translated signed values forces equality of their canonical indices. -/
private lemma value_injOn {A : Finset ℕ} {N : ℕ}
    (hA : A ⊆ Finset.Icc 1 N) (hB : StrongB 3 A) :
    Set.InjOn (value N) (indices A) := by
  rintro ⟨c, p⟩ hx ⟨d, q⟩ hy heq
  obtain ⟨hc, hp⟩ : c ∈ A ∧ p ∈ (A.erase c).sym2 := Finset.mem_sigma.mp hx
  obtain ⟨hd, hq⟩ : d ∈ A ∧ q ∈ (A.erase d).sym2 := Finset.mem_sigma.mp hy
  have hcN := (Finset.mem_Icc.mp (hA hc)).2
  have hdN := (Finset.mem_Icc.mp (hA hd)).2
  change p.toMultiset.sum + (N - c) = q.toMultiset.sum + (N - d) at heq
  -- Rearrange the signed equality into an equality of three-term sums.
  have hm : d ::ₘ p.toMultiset = c ::ₘ q.toMultiset := by
    apply hB
    · simp [Sym2.card_toMultiset]
    · simp [Sym2.card_toMultiset]
    · intro a ha
      rcases Multiset.mem_cons.mp ha with rfl | ha
      · exact hd
      · exact Finset.mem_of_mem_erase (pair_mem_erase hp ha)
    · intro a ha
      rcases Multiset.mem_cons.mp ha with rfl | ha
      · exact hc
      · exact Finset.mem_of_mem_erase (pair_mem_erase hq ha)
    · simp only [Multiset.sum_cons]
      omega
  -- Since `c` is excluded from `p`, it must be the singleton on the left.
  have hcd : c = d := by
    have hmem : c ∈ d ::ₘ p.toMultiset := by rw [hm]; simp
    rcases Multiset.mem_cons.mp hmem with h | h
    · exact h
    · exact False.elim ((Finset.mem_erase.mp (pair_mem_erase hp h)).1 rfl)
  subst d
  have hpq := toMultiset_injective ((Multiset.cons_inj_right c).mp hm)
  subst q
  rfl

/-- A signed value cannot equal a translated point; pad the two-term equality by `c`. -/
private lemma value_ne_point {A : Finset ℕ} {N c a : ℕ} {p : Sym2 ℕ}
    (hA : A ⊆ Finset.Icc 1 N) (hB : StrongB 3 A)
    (hc : c ∈ A) (hp : p ∈ (A.erase c).sym2) (ha : a ∈ A) :
    value N ⟨c, p⟩ ≠ N + a := by
  intro heq
  have hcN := (Finset.mem_Icc.mp (hA hc)).2
  change p.toMultiset.sum + (N - c) = N + a at heq
  have hm : c ::ₘ p.toMultiset = c ::ₘ a ::ₘ {c} := by
    apply hB
    · simp [Sym2.card_toMultiset]
    · simp
    · intro x hx
      rcases Multiset.mem_cons.mp hx with rfl | hx
      · exact hc
      · exact Finset.mem_of_mem_erase (pair_mem_erase hp hx)
    · simpa only [Multiset.mem_cons, Multiset.mem_singleton, forall_eq_or_imp,
        forall_eq] using And.intro hc (And.intro ha hc)
    · simp only [Multiset.sum_cons, Multiset.sum_singleton]
      omega
  have hpair := (Multiset.cons_inj_right c).mp hm
  have hmem : c ∈ p.toMultiset := by rw [hpair]; simp
  exact (Finset.mem_erase.mp (pair_mem_erase hp hmem)).1 rfl

private lemma value_mem_Icc {A : Finset ℕ} {N : ℕ}
    (hA : A ⊆ Finset.Icc 1 N) {x : Σ _ : ℕ, Sym2 ℕ}
    (hx : x ∈ indices A) : value N x ∈ Finset.Icc 2 (3 * N - 1) := by
  rcases x with ⟨c, p⟩
  obtain ⟨hc, hp⟩ : c ∈ A ∧ p ∈ (A.erase c).sym2 := Finset.mem_sigma.mp hx
  obtain ⟨hc1, hcN⟩ := Finset.mem_Icc.mp (hA hc)
  induction p using Sym2.inductionOn with
  | _ a b =>
    obtain ⟨ha, hb⟩ := Finset.mk_mem_sym2_iff.mp hp
    obtain ⟨ha1, haN⟩ := Finset.mem_Icc.mp (hA (Finset.mem_of_mem_erase ha))
    obtain ⟨hb1, hbN⟩ := Finset.mem_Icc.mp (hA (Finset.mem_of_mem_erase hb))
    simp only [value, Sym2.toMultiset, Sym2.lift_mk, Multiset.sum_coe,
      List.sum_cons, List.sum_nil, add_zero, Finset.mem_Icc]
    omega

/-- The canonical signed expressions and the single points fit into an interval
of length `3 * N - 2`. No nonemptiness assumption on `A` is needed. -/
theorem card_bound {A : Finset ℕ} {N : ℕ}
    (hN : 1 ≤ N) (hA : A ⊆ Finset.Icc 1 N) (hB : StrongB 3 A) :
    A.card + A.card * Nat.choose A.card 2 ≤ 3 * N - 2 := by
  classical
  let S := A.image (fun a ↦ N + a)
  let T := (indices A).image (value N)
  have hScard : S.card = A.card := by
    apply Finset.card_image_of_injective
    intro a b hab
    exact Nat.add_left_cancel hab
  have hIcard : (indices A).card = A.card * Nat.choose A.card 2 := by
    rw [indices, Finset.card_sigma]
    apply Finset.sum_const_nat
    intro c hc
    rw [Finset.card_sym2, Finset.card_erase_add_one hc]
  have hTcard : T.card = A.card * Nat.choose A.card 2 := by
    rw [Finset.card_image_of_injOn (value_injOn hA hB), hIcard]
  have hdis : Disjoint S T := by
    apply Finset.disjoint_left.mpr
    intro z hz hz'
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨⟨c, p⟩, hx, heq⟩ := Finset.mem_image.mp hz'
    obtain ⟨hc, hp⟩ : c ∈ A ∧ p ∈ (A.erase c).sym2 := Finset.mem_sigma.mp hx
    exact value_ne_point hA hB hc hp ha heq
  have hsub : S ∪ T ⊆ Finset.Icc 2 (3 * N - 1) := by
    intro z hz
    rcases Finset.mem_union.mp hz with hz | hz
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨ha1, haN⟩ := Finset.mem_Icc.mp (hA ha)
      apply Finset.mem_Icc.mpr
      omega
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
      exact value_mem_Icc hA hx
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdis, hScard, hTcard, Nat.card_Icc] at hcard
  omega

private lemma two_mul_choose_two (m : ℕ) : 2 * Nat.choose m 2 + m = m ^ 2 := by
  cases m with
  | zero => simp
  | succ k =>
    have h := Nat.add_one_mul_choose_eq k 1
    simp only [Nat.choose_one_right] at h
    change 2 * Nat.choose (k + 1) 2 + (k + 1) = (k + 1) ^ 2
    nlinarith

/-- A subtraction-free finite strong B₃ bound, also valid for the empty set.
This is an auxiliary inequality, not an assertion resolving an asymptotic conjecture. -/
theorem polynomial_bound {A : Finset ℕ} {N : ℕ}
    (hN : 1 ≤ N) (hA : A ⊆ Finset.Icc 1 N) (hB : StrongB 3 A) :
    A.card ^ 3 + 2 * A.card + 4 ≤ 6 * N + A.card ^ 2 := by
  have h := card_bound hN hA hB
  have htwice : 2 * (A.card + A.card * Nat.choose A.card 2) + 4 ≤ 6 * N := by
    omega
  have hid := congrArg (fun k : ℕ ↦ A.card * k) (two_mul_choose_two A.card)
  nlinarith

/-- The same finite bound in the natural-subtraction formulation. -/
theorem cubic_bound {A : Finset ℕ} {N : ℕ}
    (hN : 1 ≤ N) (hA : A ⊆ Finset.Icc 1 N) (hB : StrongB 3 A) :
    A.card ^ 3 - A.card ^ 2 + 2 * A.card ≤ 6 * N - 4 := by
  have h := polynomial_bound hN hA hB
  have hpow : A.card ^ 2 ≤ A.card ^ 3 := by
    by_cases hm : A.card = 0
    · simp [hm]
    · calc
        A.card ^ 2 = A.card ^ 2 * 1 := by simp
        _ ≤ A.card ^ 2 * A.card := Nat.mul_le_mul_left _ (by omega)
        _ = A.card ^ 3 := by ring
  omega

end SignedPacking
end BoseChowla
