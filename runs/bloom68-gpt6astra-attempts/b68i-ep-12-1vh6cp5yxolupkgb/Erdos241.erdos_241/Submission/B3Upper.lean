import FormalConjecturesUtil

/-!
# A finite upper bound for strict B₃ sets

For a strict B₃ set `A ⊆ {1, …, N}`, the integers `a + b - c`, where
`{a, b}` is an unordered pair from `A` and `c ∈ A` is in neither position,
are all distinct and lie outside `A`. Repeated positive summands `a = b`
are included. For each `c`, there are `choose A.card 2` such unordered pairs.
Together with `A`, their values lie in the integer interval `[2 - N, 2*N - 1]`.
This gives the exact finite bound

`A.card + A.card^2 * (A.card - 1) / 2 ≤ 3*N - 2`.

Only the strict multiset-sum hypothesis is used; no asymptotic assertion is made.
-/

namespace B3Upper

/-- The strict B₃ convention used in the definition of `Erdos241.f`:
three-element multisets, with repetitions allowed, are determined by their sum. -/
def StrictB3 (A : Finset ℕ) : Prop :=
  ∀ u v : Multiset ℕ, u.card = 3 → v.card = 3 →
    (∀ x ∈ u, x ∈ A) → (∀ x ∈ v, x ∈ A) → u.sum = v.sum → u = v

/-- Strict B₃ implies the corresponding two-summand uniqueness statement. -/
theorem StrictB3.two_sum_injective {A : Finset ℕ} (hB : StrictB3 A)
    {u v : Multiset ℕ} (hu : u.card = 2) (hv : v.card = 2)
    (hmu : ∀ x ∈ u, x ∈ A) (hmv : ∀ x ∈ v, x ∈ A)
    (hs : u.sum = v.sum) : u = v := by
  obtain ⟨c, hc⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < u.card)
  have h : u + {c} = v + {c} := by
    apply hB
    · simp [hu]
    · simp [hv]
    · intro x hx
      simp only [Multiset.mem_add, Multiset.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact hmu x hx
      · exact hmu _ hc
    · intro x hx
      simp only [Multiset.mem_add, Multiset.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact hmv x hx
      · exact hmu _ hc
    · simpa using congrArg (fun x : ℕ => x + c) hs
  exact add_right_cancel h

/-- The off-diagonal two-minus-one map is injective. In fact, excluding the
subtracted element from the positive pair on just one side already suffices. -/
theorem StrictB3.two_sub_one_injective {A : Finset ℕ} (hB : StrictB3 A)
    {u v : Multiset ℕ} {c d : ℕ}
    (hu : u.card = 2) (hv : v.card = 2)
    (hmu : ∀ x ∈ u, x ∈ A) (hmv : ∀ x ∈ v, x ∈ A)
    (hc : c ∈ A) (hd : d ∈ A) (hcu : c ∉ u)
    (hs : (u.sum : ℤ) - c = (v.sum : ℤ) - d) : u = v ∧ c = d := by
  have hsum : u.sum + d = v.sum + c := by
    exact_mod_cast (show (u.sum : ℤ) + d = (v.sum : ℤ) + c by omega)
  have h : u + {d} = v + {c} := by
    apply hB
    · simp [hu]
    · simp [hv]
    · intro x hx
      simp only [Multiset.mem_add, Multiset.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact hmu x hx
      · exact hd
    · intro x hx
      simp only [Multiset.mem_add, Multiset.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact hmv x hx
      · exact hc
    · simpa using hsum
  have hc' : c ∈ u + {d} := by rw [h]; simp
  have hcd : c = d := by
    simp only [Multiset.mem_add, Multiset.mem_singleton] at hc'
    exact hc'.resolve_left hcu
  subst d
  exact ⟨add_right_cancel h, rfl⟩

/-- An off-diagonal two-minus-one value cannot be an element of `A`. -/
theorem StrictB3.two_sub_one_ne {A : Finset ℕ} (hB : StrictB3 A)
    {u : Multiset ℕ} {c d : ℕ} (hu : u.card = 2)
    (hmu : ∀ x ∈ u, x ∈ A) (hc : c ∈ A) (hd : d ∈ A) (hcu : c ∉ u) :
    (u.sum : ℤ) - c ≠ (d : ℤ) := by
  intro hs
  have hsum : u.sum = c + d := by
    exact_mod_cast (show (u.sum : ℤ) = (c : ℤ) + d by omega)
  have heq : u = ({c, d} : Multiset ℕ) := by
    apply hB.two_sum_injective hu
    · simp
    · exact hmu
    · intro x hx
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hc
      · exact hd
    · simpa using hsum
  exact hcu (heq ▸ (by simp))

/-- Representations consist of a subtracted element `c ∈ A` and an unordered
positive pair from `A.erase c`. `sym2` includes pairs with equal entries. -/
def representations (A : Finset ℕ) : Finset (Σ _ : ℕ, Sym2 ℕ) :=
  A.sigma fun c => (A.erase c).sym2

/-- The integer represented by an unordered pair and a subtracted element. -/
def value (p : Σ _ : ℕ, Sym2 ℕ) : ℤ :=
  (p.2.toMultiset.sum : ℤ) - p.1

theorem mem_representations {A : Finset ℕ} {p : Σ _ : ℕ, Sym2 ℕ} :
    p ∈ representations A ↔ p.1 ∈ A ∧
      (∀ x ∈ p.2.toMultiset, x ∈ A) ∧ p.1 ∉ p.2.toMultiset := by
  simp only [representations, Finset.mem_sigma, Finset.mem_sym2_iff, Finset.mem_erase]
  constructor
  · rintro ⟨hc, hp⟩
    refine ⟨hc, fun x hx => (hp x (Sym2.mem_toMultiset.mp hx)).2, ?_⟩
    intro hcp
    exact (hp _ (Sym2.mem_toMultiset.mp hcp)).1 rfl
  · rintro ⟨hc, hp, hcp⟩
    refine ⟨hc, fun x hx => ⟨?_, hp x (Sym2.mem_toMultiset.mpr hx)⟩⟩
    intro hxc
    subst x
    exact hcp (Sym2.mem_toMultiset.mpr hx)

private theorem pair_multiset_injective {α : Type*} {u v : Sym2 α}
    (h : u.toMultiset = v.toMultiset) : u = v := by
  apply (Sym2.equivMultiset α).injective
  apply Subtype.ext
  have hu : ((Sym2.equivMultiset α) u).val = u.toMultiset := by
    induction u using Sym2.ind
    rfl
  have hv : ((Sym2.equivMultiset α) v).val = v.toMultiset := by
    induction v using Sym2.ind
    rfl
  simpa only [hu, hv] using h

/-- Injectivity on the finite set of off-diagonal representations. -/
theorem value_injective {A : Finset ℕ} (hB : StrictB3 A) :
    Set.InjOn value (representations A) := by
  intro p hp q hq heq
  obtain ⟨hc, hu, hcu⟩ := mem_representations.mp hp
  obtain ⟨hd, hv, _⟩ := mem_representations.mp hq
  have h := hB.two_sub_one_injective p.2.card_toMultiset q.2.card_toMultiset
    hu hv hc hd hcu heq
  exact Sigma.ext h.2 (heq_of_eq (pair_multiset_injective h.1))

/-- The represented integers and the original set are disjoint. -/
theorem values_disjoint {A : Finset ℕ} (hB : StrictB3 A) :
    Disjoint (A.image fun a : ℕ => (a : ℤ)) ((representations A).image value) := by
  classical
  apply Finset.disjoint_left.mpr
  intro x hx hy
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨d, hd, hdeq⟩ := Finset.mem_image.mp hx
  obtain ⟨hc, hu, hcu⟩ := mem_representations.mp hp
  exact hB.two_sub_one_ne p.2.card_toMultiset hu hc hd hcu hdeq.symm

/-- Count the unordered positive pairs separately for every subtracted element. -/
theorem card_representations (A : Finset ℕ) :
    (representations A).card = A.card * A.card.choose 2 := by
  rw [representations, Finset.card_sigma]
  apply Finset.sum_const_nat
  intro c hc
  rw [Finset.card_sym2, Finset.card_erase_add_one hc]

private theorem twice_choose_two (m : ℕ) : 2 * m.choose 2 = m * (m - 1) := by
  simpa [Nat.descFactorial_succ, Nat.mul_comm] using
    (Nat.descFactorial_eq_factorial_mul_choose m 2).symm

private theorem mul_choose_two (m : ℕ) : m * m.choose 2 = m ^ 2 * (m - 1) / 2 := by
  apply Nat.eq_div_of_mul_eq_left (by decide : 2 ≠ 0)
  have h := twice_choose_two m
  nlinarith

/-- The exact number of original elements and off-diagonal two-minus-one values. -/
theorem card_values {A : Finset ℕ} (hB : StrictB3 A) :
    (A.image (fun a : ℕ => (a : ℤ)) ∪ (representations A).image value).card =
      A.card + A.card ^ 2 * (A.card - 1) / 2 := by
  classical
  have hcast : Function.Injective (fun a : ℕ => (a : ℤ)) := by
    intro a b h
    exact Int.natCast_inj.mp h
  rw [Finset.card_union_of_disjoint (values_disjoint hB),
    Finset.card_image_of_injective _ hcast,
    Finset.card_image_of_injOn (value_injective hB), card_representations, mul_choose_two]

/-- All represented integers belong to the interval with `3*N - 2` integer points. -/
theorem value_mem_Icc {N : ℕ} {A : Finset ℕ} (hA : A ⊆ Finset.Icc 1 N)
    {p : Σ _ : ℕ, Sym2 ℕ} (hp : p ∈ representations A) :
    value p ∈ Finset.Icc (2 - (N : ℤ)) (2 * (N : ℤ) - 1) := by
  obtain ⟨hc, hu, _⟩ := mem_representations.mp hp
  obtain ⟨a, b, hab⟩ := Multiset.card_eq_two.mp p.2.card_toMultiset
  have ha := Finset.mem_Icc.mp (hA (hu a (by rw [hab]; simp)))
  have hb := Finset.mem_Icc.mp (hA (hu b (by rw [hab]; simp)))
  have hc' := Finset.mem_Icc.mp (hA hc)
  have hsum : p.2.toMultiset.sum = a + b := by rw [hab]; simp
  simp only [value, hsum, Nat.cast_add, Finset.mem_Icc]
  omega

/-- Both the original set and the off-diagonal values lie in `[2-N, 2*N-1]`. -/
theorem values_subset_Icc {N : ℕ} {A : Finset ℕ} (hA : A ⊆ Finset.Icc 1 N) :
    A.image (fun a : ℕ => (a : ℤ)) ∪ (representations A).image value ⊆
      Finset.Icc (2 - (N : ℤ)) (2 * (N : ℤ) - 1) := by
  intro x hx
  rcases Finset.mem_union.mp hx with hx | hx
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    have ha' := Finset.mem_Icc.mp (hA ha)
    apply Finset.mem_Icc.mpr
    omega
  · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    exact value_mem_Icc hA hp

/-- Exact finite upper bound for a strict B₃ subset of `{1, …, N}`.
The division and subtraction in the conclusion are natural-number operations. -/
theorem card_upper_bound {N : ℕ} {A : Finset ℕ} (hN : 1 ≤ N)
    (hA : A ⊆ Finset.Icc 1 N) (hB : StrictB3 A) :
    A.card + A.card ^ 2 * (A.card - 1) / 2 ≤ 3 * N - 2 := by
  have h := Finset.card_le_card (values_subset_Icc hA)
  rw [card_values hB, Int.card_Icc] at h
  have hcard : (2 * (N : ℤ) - 1 + 1 - (2 - (N : ℤ))).toNat = 3 * N - 2 := by
    omega
  simpa only [hcard] using h

/-- The denominator-free form of the exact finite upper bound. -/
theorem card_upper_bound_polynomial {N : ℕ} {A : Finset ℕ} (hN : 1 ≤ N)
    (hA : A ⊆ Finset.Icc 1 N) (hB : StrictB3 A) :
    2 * A.card + A.card ^ 2 * (A.card - 1) ≤ 6 * N - 4 := by
  have h := card_upper_bound hN hA hB
  rw [← mul_choose_two] at h
  have hchoose := twice_choose_two A.card
  have hN' : 2 * (3 * N - 2) = 6 * N - 4 := by omega
  nlinarith

end B3Upper
