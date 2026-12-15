import Submission.Partial

/-!
# Erdős 41: structural difference-set lemmas

All differences in this file are taken in `ℤ`; in particular, natural-number
subtraction never truncates a negative difference. The results use the B₃
hypothesis with repetitions and do not use either admitted statement in the
specification.
-/

open Set
open scoped Pointwise

namespace Erdos41.DifferencePartial

/-- All signed differences of elements of `A`, including zero when `A` is nonempty. -/
def differences (A : Set ℕ) : Set ℤ :=
  {z | ∃ a ∈ A, ∃ b ∈ A, z = (a : ℤ) - b}

/-- The strictly positive signed differences. -/
def positiveDifferences (A : Set ℕ) : Set ℤ :=
  {z | ∃ a ∈ A, ∃ b ∈ A, b < a ∧ z = (a : ℤ) - b}

/-- Four-term differences with no cancellation across the two pairs. Repetition
within either pair is allowed. -/
def reducedFourDifferences (A : Set ℕ) : Set ℤ :=
  {z | ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, ∃ d ∈ A,
    a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ z = (a : ℤ) + b - c - d}

/-- The set of signed differences is precisely the pointwise difference of the
integer cast of `A` with itself. -/
theorem differences_eq_pointwise (A : Set ℕ) :
    differences A = (fun a : ℕ => (a : ℤ)) '' A - (fun a : ℕ => (a : ℤ)) '' A := by
  ext z
  simp only [differences, Set.mem_ofPred_eq, Set.mem_sub, Set.mem_image]
  constructor
  · rintro ⟨a, ha, b, hb, he⟩
    exact ⟨a, ⟨a, ha, rfl⟩, b, ⟨b, hb, rfl⟩, he.symm⟩
  · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, he⟩
    exact ⟨a, ha, b, hb, he.symm⟩

/-- The signed B₃ uniqueness lemma, in exact if-and-only-if form. Only the
left-hand signed sum needs to be noncancelling. -/
theorem signed_sum_eq_iff (A : Set ℕ) (hA : NtupleCondition A 3)
    (a b c d e f : ℕ)
    (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A)
    (hd : d ∈ A) (he : e ∈ A) (hf : f ∈ A)
    (hca : c ≠ a) (hcb : c ≠ b) :
    (a : ℤ) + b - c = (d : ℤ) + e - f ↔
      c = f ∧ ((a = d ∧ b = e) ∨ (a = e ∧ b = d)) := by
  constructor
  · exact Partial.signed_unique_B3 A hA a b c d e f ha hb hc hd he hf hca hcb
  · rintro ⟨rfl, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩ <;> ring

/-- A nonzero signed difference has unique ordered endpoints. The other
representation is not separately required to be nonzero or positive. -/
theorem difference_unique (A : Set ℕ) (hA : NtupleCondition A 3)
    (a b c d : ℕ) (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (hd : d ∈ A)
    (hab : a ≠ b) (h : (a : ℤ) - b = (c : ℤ) - d) : a = c ∧ b = d := by
  have hs : (a : ℤ) + a - b = (c : ℤ) + a - d := by omega
  have hu := Partial.signed_unique_B3 A hA a a b c a d ha ha hb hc ha hd
    (Ne.symm hab) (Ne.symm hab) hs
  rcases hu.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact ⟨by omega, hu.1⟩

/-- Exact injectivity of signed differences away from the diagonal. -/
theorem difference_eq_iff (A : Set ℕ) (hA : NtupleCondition A 3)
    (a b c d : ℕ) (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (hd : d ∈ A)
    (hab : a ≠ b) :
    (a : ℤ) - b = (c : ℤ) - d ↔ a = c ∧ b = d := by
  constructor
  · exact difference_unique A hA a b c d ha hb hc hd hab
  · rintro ⟨rfl, rfl⟩
    rfl

/-- The only collision of two signed differences not coming from identical
ordered endpoints is the unavoidable collision of two diagonal zero differences. -/
theorem difference_eq_iff_eq_or_diagonal (A : Set ℕ) (hA : NtupleCondition A 3)
    (a b c d : ℕ) (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (hd : d ∈ A) :
    (a : ℤ) - b = (c : ℤ) - d ↔
      (a = c ∧ b = d) ∨ (a = b ∧ c = d) := by
  constructor
  · intro he
    by_cases hab : a = b
    · right
      exact ⟨hab, by omega⟩
    · exact Or.inl (difference_unique A hA a b c d ha hb hc hd hab he)
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> ring

/-- A noncancelling B₃ signed triple never lands back in the cast of `A`. -/
theorem signed_sum_not_in_A (A : Set ℕ) (hA : NtupleCondition A 3)
    (a b c : ℕ) (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A)
    (hca : c ≠ a) (hcb : c ≠ b) :
    (a : ℤ) + b - c ∉ (fun n : ℕ => (n : ℤ)) '' A := by
  rintro ⟨t, ht, h⟩
  change (t : ℤ) = (a : ℤ) + b - c at h
  have hs : (a : ℤ) + b - c = (t : ℤ) + t - t := by omega
  have hu := Partial.signed_unique_B3 A hA a b c t t t ha hb hc ht ht ht hca hcb hs
  rcases hu.2 with h | h <;> omega

/-- The positive differences are exactly the positive part of all signed differences. -/
theorem positiveDifferences_eq (A : Set ℕ) :
    positiveDifferences A = differences A ∩ Set.Ioi 0 := by
  ext z
  constructor
  · rintro ⟨a, ha, b, hb, hab, rfl⟩
    exact ⟨⟨a, ha, b, hb, rfl⟩, by simp only [Set.mem_Ioi]; omega⟩
  · rintro ⟨⟨a, ha, b, hb, rfl⟩, hz⟩
    refine ⟨a, ha, b, hb, ?_, rfl⟩
    simp only [Set.mem_Ioi] at hz
    omega

/-- A reduced four-difference cannot equal *any* difference of two elements
of a B₃ set. This includes zero, and is stronger than disjointness merely from
`(A-A) \ {0}`. -/
theorem reduced_disjoint_differences (A : Set ℕ) (hA : NtupleCondition A 3) :
    Disjoint (reducedFourDifferences A) (differences A) := by
  apply Set.disjoint_left.mpr
  intro z hz hdiff
  obtain ⟨a, ha, b, hb, c, hc, d, hd, hac, had, hbc, hbd, hz⟩ := hz
  obtain ⟨u, hu, v, hv, he⟩ := hdiff
  have hs : (a : ℤ) + b - c = (u : ℤ) + d - v := by omega
  have h := Partial.signed_unique_B3 A hA a b c u d v ha hb hc hu hd hv
    (Ne.symm hac) (Ne.symm hbc) hs
  rcases h.2 with ⟨_, hbd'⟩ | ⟨had', _⟩
  · exact hbd hbd'
  · exact had had'

/-- If zero is a reduced difference, repetition within a pair turns it into
an intersection with a *nonzero* ordinary difference. -/
theorem zero_reduced_forces_nonzero_intersection (A : Set ℕ)
    (hzero : (0 : ℤ) ∈ reducedFourDifferences A) :
    ∃ z ∈ reducedFourDifferences A, z ∈ differences A ∧ z ≠ 0 := by
  obtain ⟨a, ha, b, hb, c, hc, d, hd, hac, had, hbc, hbd, he⟩ := hzero
  by_cases hab : a = b
  · have hcd : c ≠ d := by omega
    refine ⟨(c : ℤ) - d, ⟨c, hc, c, hc, a, ha, b, hb,
      Ne.symm hac, Ne.symm hbc, Ne.symm hac, Ne.symm hbc, ?_⟩,
      ⟨c, hc, d, hd, rfl⟩, ?_⟩ <;> omega
  · refine ⟨(a : ℤ) - b, ⟨a, ha, a, ha, c, hc, d, hd,
      hac, had, hac, had, ?_⟩, ⟨a, ha, b, hb, rfl⟩, ?_⟩ <;> omega

/-- Avoiding nonzero differences is equivalent to avoiding all differences;
the case of zero uses the repetitions allowed in the definition of B₃. -/
theorem reduced_disjoint_all_iff_nonzero (A : Set ℕ) :
    Disjoint (reducedFourDifferences A) (differences A) ↔
      Disjoint (reducedFourDifferences A) (differences A \ ({0} : Set ℤ)) := by
  constructor
  · intro h
    exact h.mono_right Set.sdiff_subset
  · intro h
    apply Set.disjoint_left.mpr
    intro z hz hd
    by_cases hz0 : z = 0
    · subst z
      obtain ⟨w, hw, hwd, hw0⟩ := zero_reduced_forces_nonzero_intersection A hz
      apply (Set.disjoint_left.mp h) hw
      exact ⟨hwd, by simpa using hw0⟩
    · apply (Set.disjoint_left.mp h) hz
      exact ⟨hd, by simpa using hz0⟩

/-- The difference-set disjointness condition already forces ordered
injectivity of all nonzero signed differences. -/
theorem difference_unique_of_reduced_disjoint (A : Set ℕ)
    (hdisj : Disjoint (reducedFourDifferences A) (differences A))
    (a b c d : ℕ) (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (hd : d ∈ A)
    (hab : a ≠ b) (he : (a : ℤ) - b = (c : ℤ) - d) : a = c ∧ b = d := by
  by_contra hn
  have hac : a ≠ c := by omega
  have hdb : d ≠ b := by omega
  have hdc : d ≠ c := by omega
  have hr : (0 : ℤ) ∈ reducedFourDifferences A :=
    ⟨a, ha, d, hd, b, hb, c, hc, hab, hac, hdb, hdc, by omega⟩
  have hz : (0 : ℤ) ∈ differences A := ⟨a, ha, a, ha, by simp⟩
  exact (Set.disjoint_left.mp hdisj) hr hz

/-- Disjointness of reduced four-differences and ordinary differences implies B₂. -/
theorem B2_of_reduced_disjoint (A : Set ℕ)
    (hdisj : Disjoint (reducedFourDifferences A) (differences A)) :
    NtupleCondition A 2 := by
  intro I J hI hJ hci hcj hs
  obtain ⟨a, b, rfl⟩ := Multiset.card_eq_two.mp hci
  obtain ⟨c, d, rfl⟩ := Multiset.card_eq_two.mp hcj
  have ha : a ∈ A := hI a (by simp)
  have hb : b ∈ A := hI b (by simp)
  have hc : c ∈ A := hJ c (by simp)
  have hd : d ∈ A := hJ d (by simp)
  have hsum : a + b = c + d := by
    simpa [Multiset.insert_eq_cons] using hs
  by_cases hac : a = c
  · have hbd : b = d := by omega
    subst c
    subst d
    rfl
  · have he : (a : ℤ) - c = (d : ℤ) - b := by omega
    obtain ⟨had, hcb⟩ := difference_unique_of_reduced_disjoint A hdisj
      a c d b ha hc hd hb hac he
    subst d
    subst c
    exact Multiset.pair_comm _ _

/-- Disjoint reduced four-differences already imply B₃. If the two triple
multisets have a common term, cancel it using B₂; otherwise the two triples
give a forbidden reduced four-difference. -/
theorem B3_of_reduced_disjoint (A : Set ℕ)
    (hdisj : Disjoint (reducedFourDifferences A) (differences A)) :
    NtupleCondition A 3 := by
  have hB2 := B2_of_reduced_disjoint A hdisj
  intro I J hI hJ hci hcj hs
  by_cases hcommon : ∃ x, x ∈ I ∧ x ∈ J
  · obtain ⟨x, hxI, hxJ⟩ := hcommon
    have hIe := Multiset.cons_erase hxI
    have hJe := Multiset.cons_erase hxJ
    have hcardI : (I.erase x).card = 2 := by
      have hh := congrArg Multiset.card hIe
      simp only [Multiset.card_cons] at hh
      omega
    have hcardJ : (J.erase x).card = 2 := by
      have hh := congrArg Multiset.card hJe
      simp only [Multiset.card_cons] at hh
      omega
    have hsum : (I.erase x).sum = (J.erase x).sum := by
      rw [← hIe, ← hJe, Multiset.sum_cons, Multiset.sum_cons] at hs
      omega
    have hr := hB2 (I.erase x) (J.erase x)
      (fun y hy => hI y (Multiset.erase_subset _ _ hy))
      (fun y hy => hJ y (Multiset.erase_subset _ _ hy)) hcardI hcardJ hsum
    calc
      I = x ::ₘ I.erase x := hIe.symm
      _ = x ::ₘ J.erase x := congrArg (Multiset.cons x) hr
      _ = J := hJe
  · obtain ⟨a, b, c, rfl⟩ := Multiset.card_eq_three.mp hci
    obtain ⟨d, e, f, rfl⟩ := Multiset.card_eq_three.mp hcj
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton,
      forall_eq_or_imp, forall_eq] at hI hJ
    have had : a ≠ d := by
      intro he
      apply hcommon
      exact ⟨a, by simp, by simp [he]⟩
    have hae : a ≠ e := by
      intro he
      apply hcommon
      exact ⟨a, by simp, by simp [he]⟩
    have hbd : b ≠ d := by
      intro he
      apply hcommon
      exact ⟨b, by simp, by simp [he]⟩
    have hbe : b ≠ e := by
      intro he
      apply hcommon
      exact ⟨b, by simp, by simp [he]⟩
    have he : (f : ℤ) - c = (a : ℤ) + b - d - e := by
      simp only [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton] at hs
      omega
    have hr : (f : ℤ) - c ∈ reducedFourDifferences A :=
      ⟨a, hI.1, b, hI.2.1, d, hJ.1, e, hJ.2.1, had, hae, hbd, hbe, he⟩
    have hd : (f : ℤ) - c ∈ differences A := ⟨f, hJ.2.2, c, hI.2.2, rfl⟩
    exact False.elim ((Set.disjoint_left.mp hdisj) hr hd)

/-- Exact equivalence: the B₃ property is characterized by the disjointness
of reduced four-differences and nonzero ordinary signed differences. -/
theorem B3_iff_reduced_disjoint_nonzero (A : Set ℕ) :
    NtupleCondition A 3 ↔
      Disjoint (reducedFourDifferences A) (differences A \ ({0} : Set ℤ)) := by
  constructor
  · intro h
    exact (reduced_disjoint_all_iff_nonzero A).mp (reduced_disjoint_differences A h)
  · intro h
    exact B3_of_reduced_disjoint A ((reduced_disjoint_all_iff_nonzero A).mpr h)

/-- In particular, zero is not a reduced four-difference. -/
theorem zero_not_mem_reduced (A : Set ℕ) (hA : NtupleCondition A 3) :
    (0 : ℤ) ∉ reducedFourDifferences A := by
  intro hz
  obtain ⟨a, ha, b, hb, c, hc, d, hd, hac, had, hbc, hbd, he⟩ := hz
  have hzero : (0 : ℤ) ∈ differences A := ⟨a, ha, a, ha, by simp⟩
  exact Set.disjoint_left.mp (reduced_disjoint_differences A hA)
    ⟨a, ha, b, hb, c, hc, d, hd, hac, had, hbc, hbd, he⟩ hzero

/-- The exact Schur-triple classification in terms of the endpoints. The two
short differences must be the consecutive edges of the same three-point chain,
in either order. -/
theorem positive_difference_add_eq_iff (A : Set ℕ) (hA : NtupleCondition A 3)
    (a b c d e f : ℕ)
    (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A)
    (hd : d ∈ A) (he : e ∈ A) (hf : f ∈ A)
    (hab : b < a) (hcd : d < c) (hef : f < e) :
    (a : ℤ) - b + ((c : ℤ) - d) = (e : ℤ) - f ↔
      (b = c ∧ a = e ∧ d = f) ∨ (d = a ∧ c = e ∧ b = f) := by
  constructor
  · intro hs
    by_cases hbc : b = c
    · have had : a ≠ d := by omega
      have heq : (a : ℤ) - d = (e : ℤ) - f := by omega
      obtain ⟨hae, hdf⟩ := difference_unique A hA a d e f ha hd he hf had heq
      exact Or.inl ⟨hbc, hae, hdf⟩
    · have hs' : (a : ℤ) + c - b = (e : ℤ) + d - f := by omega
      have hu := Partial.signed_unique_B3 A hA a c b e d f ha hc hb he hd hf
        (by omega) hbc hs'
      rcases hu.2 with ⟨hae, hcd'⟩ | ⟨had, hce⟩
      · omega
      · exact Or.inr ⟨had.symm, hce, hu.1⟩
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) <;> ring

/-- A positive difference and its double cannot both be differences. -/
theorem no_doubling_positiveDifferences (A : Set ℕ) (hA : NtupleCondition A 3)
    (z : ℤ) (hz : z ∈ positiveDifferences A) : z + z ∉ positiveDifferences A := by
  obtain ⟨a, ha, b, hb, hab, rfl⟩ := hz
  rintro ⟨c, hc, d, hd, hcd, he⟩
  have h := (positive_difference_add_eq_iff A hA a b a b c d
    ha hb ha hb hc hd hab hab hcd).mp he
  rcases h with h | h <;> omega

/-- For a fixed positive difference, all ordered decompositions into two
positive differences are obtained by choosing one intermediate element. -/
theorem positive_difference_decomposition_iff (A : Set ℕ) (hA : NtupleCondition A 3)
    (u l : ℕ) (hu : u ∈ A) (hl : l ∈ A) (hlu : l < u)
    (x y : ℤ) (hx : x ∈ positiveDifferences A) (hy : y ∈ positiveDifferences A) :
    x + y = (u : ℤ) - l ↔
      ∃ m ∈ A, l < m ∧ m < u ∧
        ((x = (u : ℤ) - m ∧ y = (m : ℤ) - l) ∨
         (x = (m : ℤ) - l ∧ y = (u : ℤ) - m)) := by
  constructor
  · intro hxy
    obtain ⟨a, ha, b, hb, hab, rfl⟩ := hx
    obtain ⟨c, hc, d, hd, hcd, rfl⟩ := hy
    have h := (positive_difference_add_eq_iff A hA a b c d u l
      ha hb hc hd hu hl hab hcd hlu).mp hxy
    rcases h with ⟨hbc, hau, hdl⟩ | ⟨hda, hcu, hbl⟩
    · refine ⟨b, hb, by omega, by omega, Or.inl ⟨?_, ?_⟩⟩ <;> omega
    · refine ⟨a, ha, by omega, by omega, Or.inr ⟨?_, ?_⟩⟩ <;> omega
  · rintro ⟨m, hm, hlm, hmu, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩ <;> ring

/-- Ordered pairs of positive differences whose sum is `z`.  This definition
also applies when `A` itself is infinite. -/
def schurRepresentations (A : Set ℕ) (z : ℤ) : Set (ℤ × ℤ) :=
  {p | p.1 ∈ positiveDifferences A ∧ p.2 ∈ positiveDifferences A ∧ p.1 + p.2 = z}

/-- The number of ordered representations of any integer as a sum of positive
differences is finite, even for an infinite `A`. -/
theorem schurRepresentations_finite (A : Set ℕ) (z : ℤ) :
    (schurRepresentations A z).Finite := by
  apply ((Set.finite_Icc 1 z).prod (Set.finite_Icc 1 z)).subset
  intro p hp
  obtain ⟨hx, hy, he⟩ := hp
  have hxpos : 0 < p.1 := by
    obtain ⟨a, ha, b, hb, hab, hh⟩ := hx
    omega
  have hypos : 0 < p.2 := by
    obtain ⟨a, ha, b, hb, hab, hh⟩ := hy
    omega
  simp only [Set.mem_prod, Set.mem_Icc]
  omega

/-- The two oriented edge-pairs attached to an intermediate element. The two
families are disjoint, and the representation count is valid even for an
infinite B₃ set because the intermediate interval is finite. -/
theorem schur_representations_card (A : Set ℕ) (hA : NtupleCondition A 3)
    (u l : ℕ) (hu : u ∈ A) (hl : l ∈ A) (hlu : l < u) :
    (schurRepresentations A ((u : ℤ) - l)).ncard =
      2 * (A ∩ Set.Ioo l u).ncard := by
  let I : Set ℕ := A ∩ Set.Ioo l u
  let f : ℕ → ℤ × ℤ := fun m => ((u : ℤ) - m, (m : ℤ) - l)
  let g : ℕ → ℤ × ℤ := fun m => ((m : ℤ) - l, (u : ℤ) - m)
  have hI : I.Finite := (Set.finite_Ioo l u).subset inter_subset_right
  have hf : Function.Injective f := by
    intro m n h
    have hh := congrArg Prod.fst h
    dsimp [f] at hh
    omega
  have hg : Function.Injective g := by
    intro m n h
    have hh := congrArg Prod.fst h
    dsimp [g] at hh
    omega
  have hdisj : Disjoint (f '' I) (g '' I) := by
    apply Set.disjoint_left.mpr
    intro z hz1 hz2
    obtain ⟨m, hm, he1⟩ := hz1
    obtain ⟨n, hn, he2⟩ := hz2
    have hmA : m ∈ A := hm.1
    have hnA : n ∈ A := hn.1
    have hml : l < m := hm.2.1
    have hmu : m < u := hm.2.2
    have hnl : l < n := hn.2.1
    have hnu : n < u := hn.2.2
    have hh : (u : ℤ) - m = (n : ℤ) - l := by
      have hh' := congrArg Prod.fst (he1.trans he2.symm)
      simpa only [f, g] using hh'
    have hu_ne : u ≠ m := by omega
    have heq := difference_unique A hA u m n l hu hmA hnA hl hu_ne hh
    omega
  have hreps : schurRepresentations A ((u : ℤ) - l) = f '' I ∪ g '' I := by
    ext ⟨x, y⟩
    constructor
    · rintro ⟨hx, hy, hxy⟩
      obtain ⟨m, hmA, hlm, hmu, hcases⟩ :=
        (positive_difference_decomposition_iff A hA u l hu hl hlu x y hx hy).mp hxy
      rcases hcases with ⟨hx', hy'⟩ | ⟨hx', hy'⟩
      · left
        refine ⟨m, ⟨hmA, hlm, hmu⟩, ?_⟩
        exact Prod.ext hx'.symm hy'.symm
      · right
        refine ⟨m, ⟨hmA, hlm, hmu⟩, ?_⟩
        exact Prod.ext hx'.symm hy'.symm
    · rintro (⟨m, hm, he⟩ | ⟨m, hm, he⟩)
      · rw [← he]
        exact ⟨⟨u, hu, m, hm.1, hm.2.2, rfl⟩,
          ⟨m, hm.1, l, hl, hm.2.1, rfl⟩, by dsimp [f]; ring⟩
      · rw [← he]
        exact ⟨⟨m, hm.1, l, hl, hm.2.1, rfl⟩,
          ⟨u, hu, m, hm.1, hm.2.2, rfl⟩, by dsimp [g]; ring⟩
  rw [hreps, Set.ncard_union_eq hdisj (hI.image f) (hI.image g),
    Set.ncard_image_of_injective I hf, Set.ncard_image_of_injective I hg]
  change I.ncard + I.ncard = 2 * I.ncard
  omega

/-- Positive differences of a finite set, retaining their values in `ℤ`. -/
def finitePositiveDifferences (S : Finset ℕ) : Finset ℤ :=
  ((S ×ˢ S).filter fun p => p.1 < p.2).image fun p => (p.2 : ℤ) - p.1

/-- Nonzero differences of a finite set, in both signs. -/
def finiteNonzeroDifferences (S : Finset ℕ) : Finset ℤ :=
  S.offDiag.image fun p => (p.1 : ℤ) - p.2

/-- Finite and set-level positive difference notions agree. -/
@[simp] theorem mem_finitePositiveDifferences (S : Finset ℕ) (z : ℤ) :
    z ∈ finitePositiveDifferences S ↔ z ∈ positiveDifferences (S : Set ℕ) := by
  simp only [finitePositiveDifferences, Finset.mem_image, Finset.mem_filter,
    Finset.mem_product, positiveDifferences, Set.mem_ofPred_eq, Finset.mem_coe]
  constructor
  · rintro ⟨⟨b, a⟩, ⟨⟨hb, ha⟩, hab⟩, rfl⟩
    exact ⟨a, ha, b, hb, hab, rfl⟩
  · rintro ⟨a, ha, b, hb, hab, rfl⟩
    exact ⟨(b, a), ⟨⟨hb, ha⟩, hab⟩, rfl⟩

/-- A finite B₃ set has exactly `n choose 2` distinct positive differences. -/
theorem card_finitePositiveDifferences (S : Finset ℕ)
    (hS : NtupleCondition (S : Set ℕ) 3) :
    (finitePositiveDifferences S).card = Nat.choose S.card 2 := by
  unfold finitePositiveDifferences
  rw [Finset.card_image_iff.mpr ?_, Finset.card_product_filter_lt]
  intro p hp q hq he
  have hp' := Finset.mem_filter.mp hp
  have hq' := Finset.mem_filter.mp hq
  have hpS := Finset.mem_product.mp hp'.1
  have hqS := Finset.mem_product.mp hq'.1
  have h := difference_unique (S : Set ℕ) hS p.2 p.1 q.2 q.1
    hpS.2 hpS.1 hqS.2 hqS.1 (by omega) he
  exact Prod.ext h.2 h.1

/-- Both signs together give exactly `n(n-1)` nonzero differences, written
without natural-number subtraction inside the product. -/
theorem card_finiteNonzeroDifferences (S : Finset ℕ)
    (hS : NtupleCondition (S : Set ℕ) 3) :
    (finiteNonzeroDifferences S).card = S.card * S.card - S.card := by
  unfold finiteNonzeroDifferences
  rw [Finset.card_image_iff.mpr ?_, Finset.offDiag_card]
  intro p hp q hq he
  have hp' := Finset.mem_offDiag.mp hp
  have hq' := Finset.mem_offDiag.mp hq
  have h := difference_unique (S : Set ℕ) hS p.1 p.2 q.1 q.2
    hp'.1 hp'.2.1 hq'.1 hq'.2.1 hp'.2.2 he
  exact Prod.ext h.1 h.2

/-- The membership predicate for both signs of finite nonzero differences. -/
@[simp] theorem mem_finiteNonzeroDifferences (S : Finset ℕ) (z : ℤ) :
    z ∈ finiteNonzeroDifferences S ↔ z ∈ differences (S : Set ℕ) ∧ z ≠ 0 := by
  constructor
  · intro hz
    obtain ⟨⟨a, b⟩, hab, he⟩ := Finset.mem_image.mp hz
    have hm := Finset.mem_offDiag.mp hab
    refine ⟨⟨a, hm.1, b, hm.2.1, he.symm⟩, ?_⟩
    omega
  · rintro ⟨⟨a, ha, b, hb, he⟩, hz⟩
    refine Finset.mem_image.mpr ⟨(a, b), ?_, he.symm⟩
    exact Finset.mem_offDiag.mpr ⟨ha, hb, by omega⟩

/-- All signed differences of a finite set, including zero when it is nonempty. -/
def finiteDifferences (S : Finset ℕ) : Finset ℤ :=
  (S ×ˢ S).image fun p => (p.1 : ℤ) - p.2

@[simp] theorem mem_finiteDifferences (S : Finset ℕ) (z : ℤ) :
    z ∈ finiteDifferences S ↔ z ∈ differences (S : Set ℕ) := by
  constructor
  · intro hz
    obtain ⟨⟨a, b⟩, hab, he⟩ := Finset.mem_image.mp hz
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
    exact ⟨a, ha, b, hb, he.symm⟩
  · rintro ⟨a, ha, b, hb, he⟩
    exact Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, he.symm⟩

/-- Zero is the only repeated difference; the total count includes it once. -/
theorem card_finiteDifferences (S : Finset ℕ) (hS : NtupleCondition (S : Set ℕ) 3)
    (hne : S.Nonempty) :
    (finiteDifferences S).card = S.card * S.card - S.card + 1 := by
  obtain ⟨a, ha⟩ := hne
  have hz : (0 : ℤ) ∈ differences (S : Set ℕ) := ⟨a, ha, a, ha, by simp⟩
  have heq : finiteDifferences S = insert 0 (finiteNonzeroDifferences S) := by
    ext z
    simp only [mem_finiteDifferences, Finset.mem_insert, mem_finiteNonzeroDifferences]
    constructor
    · intro h
      by_cases h0 : z = 0
      · exact Or.inl h0
      · exact Or.inr ⟨h, h0⟩
    · rintro (rfl | ⟨h, _⟩)
      · exact hz
      · exact h
  rw [heq, Finset.card_insert_of_notMem, card_finiteNonzeroDifferences S hS]
  simp

/-- Strictly increasing triples of elements in a finite set, ordered low to high. -/
def increasingTriples (S : Finset ℕ) : Finset ((ℕ × ℕ) × ℕ) :=
  ((S ×ˢ S) ×ˢ S).filter fun p => p.1.1 < p.1.2 ∧ p.1.2 < p.2

@[simp] theorem mem_increasingTriples (S : Finset ℕ) (l m u : ℕ) :
    ((l, m), u) ∈ increasingTriples S ↔
      l ∈ S ∧ m ∈ S ∧ u ∈ S ∧ l < m ∧ m < u := by
  simp [increasingTriples, and_assoc]

/-- There is exactly one increasing ordering of each three-element subset. -/
theorem card_increasingTriples (S : Finset ℕ) :
    (increasingTriples S).card = Nat.choose S.card 3 := by
  calc
    (increasingTriples S).card = (S.powersetCard 3).card := by
      apply Finset.card_bij (fun p _ => ({p.1.1, p.1.2, p.2} : Finset ℕ))
      · rintro ⟨⟨l, m⟩, u⟩ hp
        simp only [mem_increasingTriples] at hp
        apply Finset.mem_powersetCard.mpr
        refine ⟨?_, Finset.card_eq_three.mpr ⟨l, m, u, by omega, by omega, by omega, rfl⟩⟩
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> tauto
      · rintro ⟨⟨l, m⟩, u⟩ hp ⟨⟨l', m'⟩, u'⟩ hq he
        simp only [mem_increasingTriples] at hp hq
        change ({l, m, u} : Finset ℕ) = {l', m', u'} at he
        have hl : l ∈ ({l', m', u'} : Finset ℕ) := by rw [← he]; simp
        have hl' : l' ∈ ({l, m, u} : Finset ℕ) := by rw [he]; simp
        have hm : m ∈ ({l', m', u'} : Finset ℕ) := by rw [← he]; simp
        have hu : u ∈ ({l', m', u'} : Finset ℕ) := by rw [← he]; simp
        have hu' : u' ∈ ({l, m, u} : Finset ℕ) := by rw [he]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hl hl' hm hu hu'
        have hll : l = l' := by omega
        have huu : u = u' := by omega
        have hmm : m = m' := by omega
        simp [hll, hmm, huu]
      · intro t ht
        obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp ht
        obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hcard
        have ha : a ∈ S := hsub (by simp)
        have hb : b ∈ S := hsub (by simp)
        have hc : c ∈ S := hsub (by simp)
        rcases lt_or_gt_of_ne hab with hab' | hba'
        · by_cases hbc' : b < c
          · refine ⟨((a, b), c), ?_, rfl⟩
            simp [ha, hb, hc, hab', hbc']
          · have hcb : c < b := by omega
            by_cases hac' : a < c
            · refine ⟨((a, c), b), ?_, ?_⟩
              · simp [ha, hb, hc, hac', hcb]
              · ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
            · have hca : c < a := by omega
              refine ⟨((c, a), b), ?_, ?_⟩
              · simp [ha, hb, hc, hca, hab']
              · ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
        · by_cases hac' : a < c
          · refine ⟨((b, a), c), ?_, ?_⟩
            · simp [ha, hb, hc, hba', hac']
            · ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
          · have hca : c < a := by omega
            by_cases hbc' : b < c
            · refine ⟨((b, c), a), ?_, ?_⟩
              · simp [ha, hb, hc, hbc', hca]
              · ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
            · have hcb : c < b := by omega
              refine ⟨((c, b), a), ?_, ?_⟩
              · simp [ha, hb, hc, hcb, hba']
              · ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    _ = Nat.choose S.card 3 := Finset.card_powersetCard 3 S

/-- Ordered pairs of finite positive differences whose sum is again a positive difference. -/
def finiteSchurPairs (S : Finset ℕ) : Finset (ℤ × ℤ) :=
  ((finitePositiveDifferences S) ×ˢ (finitePositiveDifferences S)).filter
    fun p => p.1 + p.2 ∈ finitePositiveDifferences S

@[simp] theorem mem_finiteSchurPairs (S : Finset ℕ) (x y : ℤ) :
    (x, y) ∈ finiteSchurPairs S ↔
      x ∈ finitePositiveDifferences S ∧ y ∈ finitePositiveDifferences S ∧
        x + y ∈ finitePositiveDifferences S := by
  simp [finiteSchurPairs, and_assoc]

/-- A finite B₃ set has exactly two ordered Schur pairs per three-element subset. -/
theorem card_finiteSchurPairs (S : Finset ℕ)
    (hS : NtupleCondition (S : Set ℕ) 3) :
    (finiteSchurPairs S).card = 2 * Nat.choose S.card 3 := by
  let C := increasingTriples S
  let f : (ℕ × ℕ) × ℕ → ℤ × ℤ := fun p =>
    ((p.2 : ℤ) - p.1.2, (p.1.2 : ℤ) - p.1.1)
  let g : (ℕ × ℕ) × ℕ → ℤ × ℤ := fun p => (f p).swap
  have hf : Set.InjOn f C := by
    rintro ⟨⟨l, m⟩, u⟩ hp ⟨⟨l', m'⟩, u'⟩ hq he
    have hp' := (mem_increasingTriples S l m u).mp hp
    have hq' := (mem_increasingTriples S l' m' u').mp hq
    have hfirst : (u : ℤ) - m = (u' : ℤ) - m' := by
      simpa only [f] using congrArg Prod.fst he
    have hsecond : (m : ℤ) - l = (m' : ℤ) - l' := by
      simpa only [f] using congrArg Prod.snd he
    have h1 := difference_unique (S : Set ℕ) hS u m u' m'
      hp'.2.2.1 hp'.2.1 hq'.2.2.1 hq'.2.1 (by omega) hfirst
    have h2 := difference_unique (S : Set ℕ) hS m l m' l'
      hp'.2.1 hp'.1 hq'.2.1 hq'.1 (by omega) hsecond
    simp [h1.1, h1.2, h2.2]
  have hg : Set.InjOn g C := by
    intro p hp q hq he
    apply hf hp hq
    simpa only [g, Prod.swap_swap] using congrArg Prod.swap he
  have hdisj : Disjoint (C.image f) (C.image g) := by
    apply Finset.disjoint_left.mpr
    intro z hz1 hz2
    obtain ⟨⟨⟨l, m⟩, u⟩, hp, he1⟩ := Finset.mem_image.mp hz1
    obtain ⟨⟨⟨l', m'⟩, u'⟩, hq, he2⟩ := Finset.mem_image.mp hz2
    have hp' := (mem_increasingTriples S l m u).mp hp
    have hq' := (mem_increasingTriples S l' m' u').mp hq
    have he := he1.trans he2.symm
    have hfirst : (u : ℤ) - m = (m' : ℤ) - l' := by
      simpa only [f, g, Prod.fst_swap] using congrArg Prod.fst he
    have hsecond : (m : ℤ) - l = (u' : ℤ) - m' := by
      simpa only [f, g, Prod.snd_swap] using congrArg Prod.snd he
    have h1 := difference_unique (S : Set ℕ) hS u m m' l'
      hp'.2.2.1 hp'.2.1 hq'.2.1 hq'.1 (by omega) hfirst
    have h2 := difference_unique (S : Set ℕ) hS m l u' m'
      hp'.2.1 hp'.1 hq'.2.2.1 hq'.2.1 (by omega) hsecond
    omega
  have hfmem : ∀ p ∈ C, f p ∈ finiteSchurPairs S := by
    rintro ⟨⟨l, m⟩, u⟩ hp
    have hp' := (mem_increasingTriples S l m u).mp hp
    have hx : (u : ℤ) - m ∈ finitePositiveDifferences S :=
      (mem_finitePositiveDifferences S _).mpr ⟨u, hp'.2.2.1, m, hp'.2.1, hp'.2.2.2.2, rfl⟩
    have hy : (m : ℤ) - l ∈ finitePositiveDifferences S :=
      (mem_finitePositiveDifferences S _).mpr ⟨m, hp'.2.1, l, hp'.1, hp'.2.2.2.1, rfl⟩
    have hz : (u : ℤ) - l ∈ finitePositiveDifferences S :=
      (mem_finitePositiveDifferences S _).mpr ⟨u, hp'.2.2.1, l, hp'.1, by omega, rfl⟩
    apply (mem_finiteSchurPairs S _ _).mpr
    refine ⟨hx, hy, ?_⟩
    have he : (u : ℤ) - m + ((m : ℤ) - l) = (u : ℤ) - l := by ring
    rwa [he]
  have hgmem : ∀ p ∈ C, g p ∈ finiteSchurPairs S := by
    intro p hp
    have hh := (mem_finiteSchurPairs S (f p).1 (f p).2).mp (hfmem p hp)
    apply (mem_finiteSchurPairs S _ _).mpr
    simpa [g, add_comm] using And.intro hh.2.1 (And.intro hh.1 hh.2.2)
  have hmatch : finiteSchurPairs S = C.image f ∪ C.image g := by
    ext z
    constructor
    · intro hz
      have hz' := (mem_finiteSchurPairs S z.1 z.2).mp (by simpa using hz)
      have hx : z.1 ∈ positiveDifferences (S : Set ℕ) :=
        (mem_finitePositiveDifferences S _).mp hz'.1
      have hy : z.2 ∈ positiveDifferences (S : Set ℕ) :=
        (mem_finitePositiveDifferences S _).mp hz'.2.1
      obtain ⟨u, hu, l, hl, hlu, hsum⟩ :=
        (mem_finitePositiveDifferences S _).mp hz'.2.2
      obtain ⟨m, hm, hlm, hmu, hcases⟩ :=
        (positive_difference_decomposition_iff (S : Set ℕ) hS u l hu hl hlu z.1 z.2 hx hy).mp hsum
      have hp : ((l, m), u) ∈ C :=
        (mem_increasingTriples S l m u).mpr ⟨hl, hm, hu, hlm, hmu⟩
      rcases hcases with ⟨hfirst, hsecond⟩ | ⟨hfirst, hsecond⟩
      · apply Finset.mem_union_left
        apply Finset.mem_image.mpr
        refine ⟨((l, m), u), hp, ?_⟩
        exact Prod.ext hfirst.symm hsecond.symm
      · apply Finset.mem_union_right
        apply Finset.mem_image.mpr
        refine ⟨((l, m), u), hp, ?_⟩
        exact Prod.ext hfirst.symm hsecond.symm
    · intro hz
      rcases Finset.mem_union.mp hz with hz | hz
      · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hz
        exact hfmem p hp
      · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hz
        exact hgmem p hp
  rw [hmatch, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injOn hf, Finset.card_image_of_injOn hg]
  change (increasingTriples S).card + (increasingTriples S).card = _
  rw [card_increasingTriples]
  omega

/-- The finite positive part of `A` up to `N`. -/
noncomputable def positivePrefix (A : Set ℕ) (N : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 N).filter (· ∈ A)

@[simp] theorem mem_positivePrefix (A : Set ℕ) (N a : ℕ) :
    a ∈ positivePrefix A N ↔ a ∈ A ∧ 1 ≤ a ∧ a ≤ N := by
  classical
  simp [positivePrefix, and_comm, and_left_comm]

/-- The finite prefix has exactly the cardinality of the counting function. -/
theorem positivePrefix_card (A : Set ℕ) (N : ℕ) :
    (positivePrefix A N).card = (A ∩ Icc 1 N).ncard := by
  have he : (positivePrefix A N : Set ℕ) = A ∩ Icc 1 N := by
    ext a
    simp
  rw [← he, Set.ncard_coe_finset]

/-- Positive differences at most `N`; this set is finite even when `A` is infinite. -/
def boundedPositiveDifferences (A : Set ℕ) (N : ℕ) : Set ℤ :=
  positiveDifferences A ∩ Icc (1 : ℤ) (N : ℤ)

theorem boundedPositiveDifferences_finite (A : Set ℕ) (N : ℕ) :
    (boundedPositiveDifferences A N).Finite :=
  (Set.finite_Icc 1 (N : ℤ)).subset inter_subset_right

/-- Representations using only differences at most `N`. -/
def boundedSchurRepresentations (A : Set ℕ) (N : ℕ) (z : ℤ) : Set (ℤ × ℤ) :=
  {p | p.1 ∈ boundedPositiveDifferences A N ∧
    p.2 ∈ boundedPositiveDifferences A N ∧ p.1 + p.2 = z}

/-- If the sum is at most `N`, positivity makes the cutoff redundant. -/
theorem boundedSchurRepresentations_eq (A : Set ℕ) (N : ℕ) (z : ℤ)
    (hz : z ≤ N) :
    boundedSchurRepresentations A N z = schurRepresentations A z := by
  ext p
  constructor
  · rintro ⟨⟨hx, _⟩, ⟨hy, _⟩, he⟩
    exact ⟨hx, hy, he⟩
  · rintro ⟨hx, hy, he⟩
    have hxpos : 0 < p.1 := by
      obtain ⟨a, ha, b, hb, hab, hh⟩ := hx
      omega
    have hypos : 0 < p.2 := by
      obtain ⟨a, ha, b, hb, hab, hh⟩ := hy
      omega
    exact ⟨⟨hx, by simp only [Set.mem_Icc]; omega⟩,
      ⟨hy, by simp only [Set.mem_Icc]; omega⟩, he⟩

/-- The local chain count is unchanged when all differences are cut off at a
scale at least as large as the represented difference. -/
theorem bounded_schur_representations_card (A : Set ℕ) (hA : NtupleCondition A 3)
    (N u l : ℕ) (hu : u ∈ A) (hl : l ∈ A) (hlu : l < u)
    (hbound : (u : ℤ) - l ≤ N) :
    (boundedSchurRepresentations A N ((u : ℤ) - l)).ncard =
      2 * (A ∩ Ioo l u).ncard := by
  rw [boundedSchurRepresentations_eq A N _ hbound]
  exact schur_representations_card A hA u l hu hl hlu

/-- The trivial lattice bound, valid for every set, finite or infinite. -/
theorem boundedPositiveDifferences_card_le (A : Set ℕ) (N : ℕ) :
    (boundedPositiveDifferences A N).ncard ≤ N := by
  have hh := Set.ncard_le_ncard
    (show boundedPositiveDifferences A N ⊆ Icc (1 : ℤ) (N : ℤ) from inter_subset_right)
    (Set.finite_Icc 1 (N : ℤ))
  have hc : (Icc (1 : ℤ) (N : ℤ)).ncard = N := by
    rw [← Finset.coe_Icc, Set.ncard_coe_finset, Int.card_Icc]
    simp
  omega

/-- All differences formed inside the initial segment are globally present at scale `N`. -/
theorem prefix_differences_subset (A : Set ℕ) (N : ℕ) :
    (finitePositiveDifferences (positivePrefix A N) : Set ℤ) ⊆
      boundedPositiveDifferences A N := by
  intro z hz
  obtain ⟨u, hu, l, hl, hlu, rfl⟩ :=
    (mem_finitePositiveDifferences _ _).mp hz
  have hu' := (mem_positivePrefix A N u).mp hu
  have hl' := (mem_positivePrefix A N l).mp hl
  refine ⟨⟨u, hu'.1, l, hl'.1, hlu, rfl⟩, ?_⟩
  simp only [Set.mem_Icc]
  omega

/-- The globally available bounded positive differences contain one per pair
of points in the initial segment. -/
theorem choose_le_bounded_positiveDifferences (A : Set ℕ)
    (hA : NtupleCondition A 3) (N : ℕ) :
    Nat.choose (A ∩ Icc 1 N).ncard 2 ≤ (boundedPositiveDifferences A N).ncard := by
  have hSA : (positivePrefix A N : Set ℕ) ⊆ A := by
    intro a ha
    exact ((mem_positivePrefix A N a).mp ha).1
  have hS := Partial.subset_preserves_ntuple A (positivePrefix A N : Set ℕ) hSA hA
  have hh := Set.ncard_le_ncard (prefix_differences_subset A N)
    (boundedPositiveDifferences_finite A N)
  rw [Set.ncard_coe_finset, card_finitePositiveDifferences _ hS,
    positivePrefix_card] at hh
  exact hh

/-- Packing of bounded differences with a large upper endpoint. Every such
difference, paired with each prefix point except its own lower endpoint, gives
a distinct integer in `[2,2N]`. -/
theorem large_endpoint_difference_packing_with_diagonal (A : Set ℕ) (hA : NtupleCondition A 3)
    (N : ℕ) (hN : 1 ≤ N) (S : Finset ℕ) (T : Finset ℤ)
    (hS : ∀ t ∈ S, t ∈ A ∧ 1 ≤ t ∧ t ≤ N)
    (hT : ∀ z ∈ T, z ∈ Icc (1 : ℤ) (N : ℤ) ∧
      ∃ u ∈ A, ∃ v ∈ A, v < u ∧ z = (u : ℤ) - v ∧ N < u) :
    T.card * (S.card - 1) + (A ∩ Icc 2 (2 * N)).ncard ≤ 2 * N - 1 := by
  classical
  let D := {z : ℤ // z ∈ T}
  let : Fintype D := Finset.fintypeCoeSort T
  have hex (z : D) : ∃ u ∈ A, ∃ v ∈ A,
      v < u ∧ z.1 = (u : ℤ) - v ∧ N < u := (hT z.1 z.2).2
  choose U hUA V hVA hVU hEq hLarge using hex
  let Y (z : D) := {t : ℕ // t ∈ S.erase (V z)}
  let (z : D) : Fintype (Y z) := Finset.fintypeCoeSort (S.erase (V z))
  let R := Σ z : D, Y z
  let : Fintype R := inferInstanceAs (Fintype (Σ z : D, Y z))
  let W := {w : ℤ // w ∈ Finset.Icc (2 : ℤ) (2 * (N : ℤ))}
  let : Fintype W := by dsimp [W]; infer_instance
  let F : R → W := fun ⟨z, t⟩ => ⟨(t.1 : ℤ) + z.1, by
    have ht := hS t.1 (Finset.mem_of_mem_erase t.2)
    have hz := (hT z.1 z.2).1
    simp only [Set.mem_Icc] at hz
    simp only [Finset.mem_Icc]
    omega⟩
  have hF : Function.Injective F := by
    rintro ⟨z, t⟩ ⟨z', t'⟩ he
    have he' : (t.1 : ℤ) + z.1 = (t'.1 : ℤ) + z'.1 := congrArg Subtype.val he
    have ht := hS t.1 (Finset.mem_of_mem_erase t.2)
    have ht' := hS t'.1 (Finset.mem_of_mem_erase t'.2)
    have htv : V z ≠ t.1 := by
      exact (Finset.mem_erase.mp t.2).1.symm
    have hvu : V z ≠ U z := by have := hVU z; omega
    have hs : (t.1 : ℤ) + U z - V z = (t'.1 : ℤ) + U z' - V z' := by
      have h1 := hEq z
      have h2 := hEq z'
      omega
    have h := Partial.signed_unique_B3 A hA t.1 (U z) (V z) t'.1 (U z') (V z')
      ht.1 (hUA z) (hVA z) ht'.1 (hUA z') (hVA z') htv hvu hs
    have htueq : t.1 = t'.1 ∧ U z = U z' := by
      rcases h.2 with h | h
      · exact h
      · have hlarge := hLarge z'
        omega
    have hzz : z = z' := by
      apply Subtype.ext
      have h1 := hEq z
      have h2 := hEq z'
      omega
    subst z'
    have htt : t = t' := Subtype.ext htueq.1
    subst t'
    rfl
  let X := {x : ℕ // x ∈ A ∩ Icc 2 (2 * N)}
  have hXfin : (A ∩ Icc 2 (2 * N)).Finite :=
    (Set.finite_Icc 2 (2 * N)).subset inter_subset_right
  let : Finite X := hXfin.to_subtype
  let : Fintype X := Fintype.ofFinite X
  let F0 : X → W := fun x => ⟨(x.1 : ℤ), by
    simp only [Finset.mem_Icc]
    have hx := x.property
    have hlo : (2 : ℤ) ≤ x.1 := by exact_mod_cast hx.2.1
    have hhi : (x.1 : ℤ) ≤ 2 * (N : ℤ) := by exact_mod_cast hx.2.2
    exact ⟨hlo, hhi⟩⟩
  have hF0 : Function.Injective F0 := by
    intro x y he
    apply Subtype.ext
    have hv : (x.1 : ℤ) = y.1 := congrArg Subtype.val he
    exact_mod_cast hv
  have hdisj (r : R) (x : X) : F r ≠ F0 x := by
    obtain ⟨z, t⟩ := r
    intro he
    have hv : (t.1 : ℤ) + z.1 = (x.1 : ℤ) := congrArg Subtype.val he
    have ht := hS t.1 (Finset.mem_of_mem_erase t.2)
    have htv : V z ≠ t.1 := (Finset.mem_erase.mp t.2).1.symm
    have hvu : V z ≠ U z := by have := hVU z; omega
    have heq : (t.1 : ℤ) + U z - V z = (x.1 : ℤ) := by
      have := hEq z
      omega
    apply signed_sum_not_in_A A hA t.1 (U z) (V z)
      ht.1 (hUA z) (hVA z) htv hvu
    exact ⟨x.1, x.property.1, heq.symm⟩
  let both : R ⊕ X → W := Sum.elim F F0
  have hboth : Function.Injective both := by
    intro a b he
    cases a with
    | inl r =>
      cases b with
      | inl s => exact congrArg Sum.inl (hF he)
      | inr x => exact False.elim (hdisj r x he)
    | inr x =>
      cases b with
      | inl r => exact False.elim (hdisj r x he.symm)
      | inr y => exact congrArg Sum.inr (hF0 he)
  have htotal : Fintype.card R + Fintype.card X ≤ Fintype.card W := by
    have hh := Fintype.card_le_of_injective both hboth
    simpa only [Fintype.card_sum] using hh
  have hXcard : Fintype.card X = (A ∩ Icc 2 (2 * N)).ncard := by
    rw [← Nat.card_eq_fintype_card]
    exact Nat.card_coe_set_eq _
  have hdom : Fintype.card D * (S.card - 1) ≤ Fintype.card R := by
    change Fintype.card D * (S.card - 1) ≤ Fintype.card (Σ z : D, Y z)
    rw [Fintype.card_sigma]
    have hpoint (z : D) : S.card - 1 ≤ Fintype.card (Y z) := by
      simpa [Y, Fintype.card_coe] using
        (Finset.pred_card_le_card_erase (s := S) (a := V z))
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun z _ => hpoint z)
    simpa using hsum
  have hcod : Fintype.card W = 2 * N - 1 := by
    change Fintype.card {w : ℤ // w ∈ Finset.Icc (2 : ℤ) (2 * (N : ℤ))} = _
    rw [Fintype.card_coe, Int.card_Icc]
    have he : 2 * (N : ℤ) + 1 - 2 = ((2 * N - 1 : ℕ) : ℤ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ 2 * N)]
      push_cast
      ring
    rw [he, Int.toNat_natCast]
  calc
    T.card * (S.card - 1) + (A ∩ Icc 2 (2 * N)).ncard =
        Fintype.card D * (S.card - 1) + Fintype.card X := by simp [D, hXcard]
    _ ≤ Fintype.card R + Fintype.card X := Nat.add_le_add_right hdom _
    _ ≤ Fintype.card W := htotal
    _ = 2 * N - 1 := hcod

/-- The basic packing inequality, without the extra diagonal contribution. -/
theorem large_endpoint_difference_packing (A : Set ℕ) (hA : NtupleCondition A 3)
    (N : ℕ) (hN : 1 ≤ N) (S : Finset ℕ) (T : Finset ℤ)
    (hS : ∀ t ∈ S, t ∈ A ∧ 1 ≤ t ∧ t ≤ N)
    (hT : ∀ z ∈ T, z ∈ Icc (1 : ℤ) (N : ℤ) ∧
      ∃ u ∈ A, ∃ v ∈ A, v < u ∧ z = (u : ℤ) - v ∧ N < u) :
    T.card * (S.card - 1) ≤ 2 * N - 1 := by
  have hh := large_endpoint_difference_packing_with_diagonal A hA N hN S T hS hT
  omega

/-- A uniform global packing inequality for a positive-integer B₃ set. It
applies even when the set is infinite and includes the small-count cases. -/
theorem bounded_positiveDifferences_packing_with_diagonal (A : Set ℕ) (hA : NtupleCondition A 3)
    (h0 : 0 ∉ A) (N : ℕ) (hN : 1 ≤ N) :
    ((boundedPositiveDifferences A N).ncard - Nat.choose (A ∩ Icc 1 N).ncard 2) *
      ((A ∩ Icc 1 N).ncard - 1) + (A ∩ Icc 2 (2 * N)).ncard ≤ 2 * N - 1 := by
  classical
  let S := positivePrefix A N
  let Q : Set ℤ := (finitePositiveDifferences S : Set ℤ)
  let D := boundedPositiveDifferences A N
  have hDQ : Q ⊆ D := prefix_differences_subset A N
  have hDfin : D.Finite := boundedPositiveDifferences_finite A N
  have hQfin : Q.Finite := Finset.finite_toSet _
  have hTfin : (D \ Q).Finite := hDfin.sdiff
  let T := hTfin.toFinset
  have hSA : (S : Set ℕ) ⊆ A := by
    intro t ht
    exact ((mem_positivePrefix A N t).mp ht).1
  have hS3 : NtupleCondition (S : Set ℕ) 3 :=
    Partial.subset_preserves_ntuple A (S : Set ℕ) hSA hA
  have hScard : S.card = (A ∩ Icc 1 N).ncard := positivePrefix_card A N
  have hTcard : T.card = D.ncard - Nat.choose S.card 2 := by
    calc
      T.card = (D \ Q).ncard := (Set.ncard_eq_toFinset_card _ hTfin).symm
      _ = D.ncard - Q.ncard := Set.ncard_sdiff hDQ hQfin
      _ = D.ncard - Nat.choose S.card 2 := by
        rw [show Q.ncard = (finitePositiveDifferences S).card from Set.ncard_coe_finset _,
          card_finitePositiveDifferences S hS3]
  have hT : ∀ z ∈ T, z ∈ Icc (1 : ℤ) (N : ℤ) ∧
      ∃ u ∈ A, ∃ v ∈ A, v < u ∧ z = (u : ℤ) - v ∧ N < u := by
    intro z hz
    have hz' : z ∈ D \ Q := (Set.Finite.mem_toFinset hTfin).mp hz
    have hzD : z ∈ boundedPositiveDifferences A N := hz'.1
    obtain ⟨⟨u, hu, v, hv, hvu, heq⟩, hzbound⟩ := hzD
    have hvpos : 1 ≤ v := by
      by_contra h
      have hv0 : v = 0 := by omega
      exact h0 (hv0 ▸ hv)
    have hlarge : N < u := by
      by_contra h
      have huN : u ≤ N := by omega
      have hvN : v ≤ N := by omega
      have huS : u ∈ S := (mem_positivePrefix A N u).mpr ⟨hu, by omega, huN⟩
      have hvS : v ∈ S := (mem_positivePrefix A N v).mpr ⟨hv, hvpos, hvN⟩
      have hzQ : z ∈ Q := (mem_finitePositiveDifferences S z).mpr
        ⟨u, huS, v, hvS, hvu, heq⟩
      exact hz'.2 hzQ
    exact ⟨hzbound, u, hu, v, hv, hvu, heq, hlarge⟩
  have hS : ∀ t ∈ S, t ∈ A ∧ 1 ≤ t ∧ t ≤ N := by
    intro t ht
    exact (mem_positivePrefix A N t).mp ht
  have hb := large_endpoint_difference_packing_with_diagonal A hA N hN S T hS hT
  rw [hTcard, hScard] at hb
  exact hb

/-- The global packing inequality without the extra diagonal term. -/
theorem bounded_positiveDifferences_packing (A : Set ℕ) (hA : NtupleCondition A 3)
    (h0 : 0 ∉ A) (N : ℕ) (hN : 1 ≤ N) :
    ((boundedPositiveDifferences A N).ncard - Nat.choose (A ∩ Icc 1 N).ncard 2) *
      ((A ∩ Icc 1 N).ncard - 1) ≤ 2 * N - 1 := by
  have hh := bounded_positiveDifferences_packing_with_diagonal A hA h0 N hN
  omega

/-- A sharpened global upper bound which also accounts for the elements of
`A` in the packing interval. -/
theorem bounded_positiveDifferences_card_upper_with_diagonal
    (A : Set ℕ) (hA : NtupleCondition A 3) (h0 : 0 ∉ A) (N : ℕ) (hN : 1 ≤ N)
    (hm : 2 ≤ (A ∩ Icc 1 N).ncard) :
    (boundedPositiveDifferences A N).ncard ≤
      Nat.choose (A ∩ Icc 1 N).ncard 2 +
        (2 * N - 1 - (A ∩ Icc 2 (2 * N)).ncard) /
          ((A ∩ Icc 1 N).ncard - 1) := by
  have hlow := choose_le_bounded_positiveDifferences A hA N
  have hpacking := bounded_positiveDifferences_packing_with_diagonal A hA h0 N hN
  have hpos : 0 < (A ∩ Icc 1 N).ncard - 1 := by omega
  have hprod : ((boundedPositiveDifferences A N).ncard -
      Nat.choose (A ∩ Icc 1 N).ncard 2) * ((A ∩ Icc 1 N).ncard - 1) ≤
      2 * N - 1 - (A ∩ Icc 2 (2 * N)).ncard := by omega
  have hdiv := (Nat.le_div_iff_mul_le hpos).mpr hprod
  omega

/-- The explicit global upper bound obtained from the packing inequality. -/
theorem bounded_positiveDifferences_card_upper (A : Set ℕ) (hA : NtupleCondition A 3)
    (h0 : 0 ∉ A) (N : ℕ) (hN : 1 ≤ N)
    (hm : 2 ≤ (A ∩ Icc 1 N).ncard) :
    (boundedPositiveDifferences A N).ncard ≤
      Nat.choose (A ∩ Icc 1 N).ncard 2 +
        (2 * N - 1) / ((A ∩ Icc 1 N).ncard - 1) := by
  have hlow := choose_le_bounded_positiveDifferences A hA N
  have hpacking := bounded_positiveDifferences_packing A hA h0 N hN
  have hpos : 0 < (A ∩ Icc 1 N).ncard - 1 := by omega
  have hdiv := (Nat.le_div_iff_mul_le hpos).mpr hpacking
  omega

/- Kernel dependency audit: no declaration below depends on the placeholders in Spec. -/
#print axioms differences
#print axioms positiveDifferences
#print axioms reducedFourDifferences
#print axioms differences_eq_pointwise
#print axioms signed_sum_eq_iff
#print axioms difference_unique
#print axioms difference_eq_iff
#print axioms difference_eq_iff_eq_or_diagonal
#print axioms signed_sum_not_in_A
#print axioms positiveDifferences_eq
#print axioms reduced_disjoint_differences
#print axioms zero_reduced_forces_nonzero_intersection
#print axioms reduced_disjoint_all_iff_nonzero
#print axioms difference_unique_of_reduced_disjoint
#print axioms B2_of_reduced_disjoint
#print axioms B3_of_reduced_disjoint
#print axioms B3_iff_reduced_disjoint_nonzero
#print axioms zero_not_mem_reduced
#print axioms positive_difference_add_eq_iff
#print axioms no_doubling_positiveDifferences
#print axioms positive_difference_decomposition_iff
#print axioms schurRepresentations
#print axioms schurRepresentations_finite
#print axioms schur_representations_card
#print axioms finitePositiveDifferences
#print axioms finiteNonzeroDifferences
#print axioms mem_finitePositiveDifferences
#print axioms card_finitePositiveDifferences
#print axioms card_finiteNonzeroDifferences
#print axioms mem_finiteNonzeroDifferences
#print axioms finiteDifferences
#print axioms mem_finiteDifferences
#print axioms card_finiteDifferences
#print axioms increasingTriples
#print axioms mem_increasingTriples
#print axioms card_increasingTriples
#print axioms finiteSchurPairs
#print axioms mem_finiteSchurPairs
#print axioms card_finiteSchurPairs
#print axioms positivePrefix
#print axioms mem_positivePrefix
#print axioms positivePrefix_card
#print axioms boundedPositiveDifferences
#print axioms boundedPositiveDifferences_finite
#print axioms boundedSchurRepresentations
#print axioms boundedSchurRepresentations_eq
#print axioms bounded_schur_representations_card
#print axioms boundedPositiveDifferences_card_le
#print axioms prefix_differences_subset
#print axioms choose_le_bounded_positiveDifferences
#print axioms large_endpoint_difference_packing_with_diagonal
#print axioms large_endpoint_difference_packing
#print axioms bounded_positiveDifferences_packing_with_diagonal
#print axioms bounded_positiveDifferences_packing
#print axioms bounded_positiveDifferences_card_upper_with_diagonal
#print axioms bounded_positiveDifferences_card_upper

end Erdos41.DifferencePartial
