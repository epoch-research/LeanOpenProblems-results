import Submission.PairSumUpper

set_option autoImplicit false

/-!
# Restricted pair-difference upper bound for strong B₃ sets

Restricted unordered pairs are two-element finsets, so repeated pairs are
excluded. All differences of sums are in `ℤ`. This file imports no specification
or conjectural upper bound.

For `k = |A|` and `m = choose k 2`, the nonzero difference fibers have size at
most `k`; outside `A-A` their positive endpoints form a matching, giving twice
the fiber size at most `k`. There are at most `k²` exceptional differences.
Sliding `u` translates and Cauchy--Schwarz give
`2*m²*u² ≤ (2*N+u)*(2*m*u+k*u²+2*k³*u)`. Taking `u=t*k²` yields
`t*k³ ≤ (4*t+12)*N + 2*t*(t+4)*k²`, and then the eventual cubic constant 4.

The constant-4 upper bound is fully proved here. The sharp constant-1
conjecture is not proved or disproved.
-/

namespace Erdos241Research
namespace PairDifference

open Finset

/-- The sum of a finite set, viewed in the integers. -/
def pairSum (s : Finset ℕ) : ℤ := (s.val.sum : ℤ)

/-- Restricted unordered pair sums. -/
def sums (A : Finset ℕ) : Finset ℤ := (A.powersetCard 2).image pairSum

/-- The original difference set, including zero when `A` is nonempty. -/
def differences (A : Finset ℕ) : Finset ℤ :=
  (A ×ˢ A).image (fun p ↦ (p.1 : ℤ) - (p.2 : ℤ))

/-- Ordered representations of a difference by two restricted unordered pairs. -/
def fiber (A : Finset ℕ) (d : ℤ) : Finset (Finset ℕ × Finset ℕ) :=
  ((A.powersetCard 2) ×ˢ (A.powersetCard 2)).filter
    (fun p ↦ pairSum p.1 - pairSum p.2 = d)

/-- Number of representations; for B₃ sets it is also the difference count of `sums A`. -/
def count (A : Finset ℕ) (d : ℤ) : ℕ := (fiber A d).card

lemma mem_fiber {A s t : Finset ℕ} {d : ℤ} :
    (s, t) ∈ fiber A d ↔
      (s ⊆ A ∧ s.card = 2) ∧ (t ⊆ A ∧ t.card = 2) ∧
        pairSum s - pairSum t = d := by
  simp [fiber, and_assoc]

lemma mem_differences {A : Finset ℕ} {d : ℤ} :
    d ∈ differences A ↔ ∃ a ∈ A, ∃ b ∈ A, (a : ℤ) - (b : ℤ) = d := by
  simp only [differences, Finset.mem_image, Finset.mem_product, Prod.exists]
  aesop

lemma card_differences_le (A : Finset ℕ) : (differences A).card ≤ A.card ^ 2 := by
  exact (Finset.card_image_le).trans_eq (by simp [sq])

lemma pairSum_pair {a b : ℕ} (hab : a ≠ b) :
    pairSum {a, b} = (a : ℤ) + (b : ℤ) := by
  change ((({a, b} : Finset ℕ).val.sum : ℕ) : ℤ) = _
  rw [Finset.insert_val_of_notMem (by simp [hab]), Finset.singleton_val]
  simp

/-- A two-element finset with a specified endpoint. -/
lemma pair_eq_of_mem {s : Finset ℕ} (hs : s.card = 2) {a : ℕ} (ha : a ∈ s) :
    ∃ b, a ≠ b ∧ s = {a, b} := by
  obtain ⟨b, hb⟩ := Finset.card_eq_one.mp
    (show (s.erase a).card = 1 by rw [Finset.card_erase_of_mem ha, hs])
  have hab : a ≠ b := by
    have := s.notMem_erase a
    simpa [hb] using this
  exact ⟨b, hab, by rw [← Finset.insert_erase ha, hb]⟩

/-- Strong B₃ implies that the restricted pair-sum map is injective. -/
lemma pairSum_injOn {A : Finset ℕ} (hA : IsBh 3 A) :
    Set.InjOn pairSum (A.powersetCard 2) := by
  intro s hs t ht heq
  obtain ⟨hsA, hs2⟩ := Finset.mem_powersetCard.mp hs
  obtain ⟨htA, ht2⟩ := Finset.mem_powersetCard.mp ht
  apply Finset.val_injective
  apply isBh_of_le (by decide : 2 ≤ 3) hA s.val t.val hs2 ht2 hsA htA
  dsimp [pairSum] at heq
  exact_mod_cast heq

lemma card_sums {A : Finset ℕ} (hA : IsBh 3 A) :
    (sums A).card = A.card.choose 2 := by
  rw [sums, Finset.card_image_of_injOn (pairSum_injOn hA), Finset.card_powersetCard]

/-- An overlap between the positive and negative pair forces an original
single-element difference. No B₃ hypothesis is needed for this implication. -/
lemma difference_mem_of_overlap {A s t : Finset ℕ} {d : ℤ}
    (h : (s, t) ∈ fiber A d) {a : ℕ} (has : a ∈ s) (hat : a ∈ t) :
    d ∈ differences A := by
  obtain ⟨hs, ht, heq⟩ := mem_fiber.mp h
  obtain ⟨b, hab, rfl⟩ := pair_eq_of_mem hs.2 has
  obtain ⟨c, hac, rfl⟩ := pair_eq_of_mem ht.2 hat
  apply mem_differences.mpr
  refine ⟨b, hs.1 (by simp), c, ht.1 (by simp), ?_⟩
  rw [pairSum_pair hab, pairSum_pair hac] at heq
  omega

lemma disjoint_of_notMem_differences {A s t : Finset ℕ} {d : ℤ}
    (hd : d ∉ differences A) (h : (s, t) ∈ fiber A d) : Disjoint s t := by
  exact Finset.disjoint_left.mpr fun _ has hat ↦ hd (difference_mem_of_overlap h has hat)

/-- Outside `A-A`, positive endpoint pairs of distinct representations form a
matching. The reduced signed-sum uniqueness theorem supplies the B₃ step. -/
theorem positive_pairs_matching {A : Finset ℕ} (hA : IsBh 3 A) {d : ℤ}
    (hd : d ∉ differences A) :
    (fiber A d : Set (Finset ℕ × Finset ℕ)).PairwiseDisjoint Prod.fst := by
  rintro ⟨s, t⟩ hx ⟨u, v⟩ hy hxy
  apply Finset.disjoint_left.mpr
  intro a has hau
  obtain ⟨hs, ht, hxv⟩ := mem_fiber.mp hx
  obtain ⟨hu, hv, hyv⟩ := mem_fiber.mp hy
  have hdis := disjoint_of_notMem_differences hd hx
  obtain ⟨b, hab, hsb⟩ := pair_eq_of_mem hs.2 has
  obtain ⟨c, hac, huc⟩ := pair_eq_of_mem hu.2 hau
  have hb : b ∈ s := by simp [hsb]
  have hc : c ∈ u := by simp [huc]
  have heq : (t.val.sum : ℤ) - (b : ℤ) = (v.val.sum : ℤ) - (c : ℤ) := by
    rw [hsb, pairSum_pair hab] at hxv
    rw [huc, pairSum_pair hac] at hyv
    dsimp [pairSum] at hxv hyv
    omega
  have h := reduced_signed_sum_unique hA ht.2 hv.2 ht.1 hv.1
    (hs.1 hb) (hu.1 hc) (Finset.disjoint_left.mp hdis hb) heq
  apply hxy
  apply Prod.ext
  · simp [hsb, huc, h.1]
  · exact Finset.val_injective h.2

/-- Twice the number of nonexceptional representations fits into `A`. -/
theorem two_mul_count_le {A : Finset ℕ} (hA : IsBh 3 A) {d : ℤ}
    (hd : d ∉ differences A) : 2 * count A d ≤ A.card := by
  have hsub : (fiber A d).biUnion Prod.fst ⊆ A := by
    intro a ha
    obtain ⟨p, hp, ha⟩ := Finset.mem_biUnion.mp ha
    exact (mem_fiber.mp hp).1.1 ha
  have hcard : ((fiber A d).biUnion Prod.fst).card = 2 * count A d := by
    rw [Finset.card_biUnion (positive_pairs_matching hA hd)]
    calc
      _ = ∑ _p ∈ fiber A d, 2 := Finset.sum_congr rfl fun p hp ↦ (mem_fiber.mp hp).1.2
      _ = _ := by simp [count, mul_comm]
  rw [← hcard]
  exact Finset.card_le_card hsub

/-- At an original nonzero difference `a-b`, every representation cancels
exactly one common endpoint; the two pairs are `{a,c}` and `{b,c}`. -/
theorem exceptional_fiber_iff {A : Finset ℕ} (hA : IsBh 3 A)
    {a b : ℕ} (ha : a ∈ A) (hb : b ∈ A) (hab : a ≠ b) {s t : Finset ℕ} :
    (s, t) ∈ fiber A ((a : ℤ) - (b : ℤ)) ↔
      ∃ c ∈ A, c ≠ a ∧ c ≠ b ∧ s = {a, c} ∧ t = {b, c} := by
  constructor
  · intro h
    obtain ⟨hs, ht, heq⟩ := mem_fiber.mp h
    have hst : s.val + {b} = t.val + {a} := by
      apply hA _ _ (by simp [hs.2])
        (by simp [ht.2])
      · simpa only [Multiset.mem_add, Multiset.mem_singleton, or_imp,
          forall_and, forall_eq] using And.intro (show ∀ x ∈ s.val, x ∈ A from hs.1) hb
      · simpa only [Multiset.mem_add, Multiset.mem_singleton, or_imp,
          forall_and, forall_eq] using And.intro (show ∀ x ∈ t.val, x ∈ A from ht.1) ha
      · simp only [Multiset.sum_add, Multiset.sum_singleton]
        dsimp [pairSum] at heq
        omega
    have has : a ∈ s := by
      have : a ∈ s.val + {b} := by rw [hst]; simp
      simpa [hab] using this
    have hbt : b ∈ t := by
      have : b ∈ t.val + {a} := by rw [← hst]; simp
      simpa [hab.symm] using this
    obtain ⟨c, hac, rfl⟩ := pair_eq_of_mem hs.2 has
    obtain ⟨e, hbe, rfl⟩ := pair_eq_of_mem ht.2 hbt
    rw [pairSum_pair hac, pairSum_pair hbe] at heq
    have hce : c = e := by omega
    subst e
    exact ⟨c, hs.1 (by simp), hac.symm, hbe.symm, rfl, rfl⟩
  · rintro ⟨c, hc, hca, hcb, rfl, rfl⟩
    apply mem_fiber.mpr
    refine ⟨⟨by simp [Finset.insert_subset_iff, ha, hc], by simp [hca.symm]⟩,
      ⟨by simp [Finset.insert_subset_iff, hb, hc], by simp [hcb.symm]⟩, ?_⟩
    rw [pairSum_pair hca.symm, pairSum_pair hcb.symm]
    omega

/-- Exact count on the nonzero original difference set. -/
theorem count_of_difference {A : Finset ℕ} (hA : IsBh 3 A)
    {a b : ℕ} (ha : a ∈ A) (hb : b ∈ A) (hab : a ≠ b) :
    count A ((a : ℤ) - (b : ℤ)) = A.card - 2 := by
  have hcard : ((A.erase a).erase b).card = (fiber A ((a : ℤ) - (b : ℤ))).card := by
    apply Finset.card_bij (fun c _ ↦ ({a, c}, {b, c}))
    · intro c hc
      obtain ⟨hcb, hc⟩ := Finset.mem_erase.mp hc
      obtain ⟨hca, hc⟩ := Finset.mem_erase.mp hc
      exact (exceptional_fiber_iff hA ha hb hab).mpr ⟨c, hc, hca, hcb, rfl, rfl⟩
    · intro c hc e _ heq
      have hca : c ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1
      have hsets : ({a, c} : Finset ℕ) = {a, e} := congrArg Prod.fst heq
      have : c ∈ ({a, e} : Finset ℕ) := by rw [← hsets]; simp
      simpa [hca] using this
    · rintro ⟨s, t⟩ hp
      obtain ⟨c, hc, hca, hcb, rfl, rfl⟩ :=
        (exceptional_fiber_iff hA ha hb hab).mp hp
      exact ⟨c, by simp [hc, hca, hcb], rfl⟩
  rw [count, ← hcard, Finset.card_erase_of_mem (by simp [hb, hab.symm]),
    Finset.card_erase_of_mem ha]
  omega

/-- Every nonzero difference has at most `k` restricted representations. -/
theorem count_le {A : Finset ℕ} (hA : IsBh 3 A) {d : ℤ} (hd : d ≠ 0) :
    count A d ≤ A.card := by
  by_cases hm : d ∈ differences A
  · obtain ⟨a, ha, b, hb, rfl⟩ := mem_differences.mp hm
    have hab : a ≠ b := by intro h; subst b; simp at hd
    rw [count_of_difference hA ha hb hab]
    exact Nat.sub_le _ _
  · have := two_mul_count_le hA hm
    omega

/-- The zero fiber consists of the diagonal restricted pairs. -/
lemma count_zero {A : Finset ℕ} (hA : IsBh 3 A) :
    count A 0 = A.card.choose 2 := by
  have hcard : (A.powersetCard 2).card = (fiber A 0).card := by
    apply Finset.card_bij (fun s _ ↦ (s, s))
    · intro s hs
      exact mem_fiber.mpr ⟨Finset.mem_powersetCard.mp hs, Finset.mem_powersetCard.mp hs, by simp⟩
    · intro s _ t _ h
      exact congrArg Prod.fst h
    · rintro ⟨s, t⟩ hp
      obtain ⟨hs, ht, heq⟩ := mem_fiber.mp hp
      have hst := pairSum_injOn hA (Finset.mem_powersetCard.mpr hs)
        (Finset.mem_powersetCard.mpr ht) (sub_eq_zero.mp heq)
      exact ⟨s, Finset.mem_powersetCard.mpr hs, by simp [hst]⟩
  rw [count, ← hcard, Finset.card_powersetCard]

/-- Difference multiplicity of an arbitrary finite integer set. -/
def reprCount (B : Finset ℤ) (d : ℤ) : ℕ :=
  ((B ×ˢ B).filter (fun p ↦ p.1 - p.2 = d)).card

/-- The pair representation count equals the actual difference count of the
restricted sumset: no multiplicity from colliding pair sums is hidden. -/
lemma count_eq_reprCount {A : Finset ℕ} (hA : IsBh 3 A) (d : ℤ) :
    count A d = reprCount (sums A) d := by
  apply Finset.card_bij (fun p _ ↦ (pairSum p.1, pairSum p.2))
  · rintro ⟨s, t⟩ hp
    obtain ⟨hs, ht, heq⟩ := mem_fiber.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨s, Finset.mem_powersetCard.mpr hs, rfl⟩,
      Finset.mem_image.mpr ⟨t, Finset.mem_powersetCard.mpr ht, rfl⟩⟩, heq⟩
  · rintro ⟨s, t⟩ hp ⟨u, v⟩ hq heq
    obtain ⟨hs, ht, _⟩ := mem_fiber.mp hp
    obtain ⟨hu, hv, _⟩ := mem_fiber.mp hq
    exact Prod.ext (pairSum_injOn hA (Finset.mem_powersetCard.mpr hs)
      (Finset.mem_powersetCard.mpr hu) (congrArg Prod.fst heq))
      (pairSum_injOn hA (Finset.mem_powersetCard.mpr ht)
      (Finset.mem_powersetCard.mpr hv) (congrArg Prod.snd heq))
  · rintro ⟨x, y⟩ hp
    obtain ⟨hxy, heq⟩ := Finset.mem_filter.mp hp
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp (Finset.mem_product.mp hxy).1
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp (Finset.mem_product.mp hxy).2
    exact ⟨(s, t), mem_fiber.mpr ⟨Finset.mem_powersetCard.mp hs,
      Finset.mem_powersetCard.mp ht, heq⟩, rfl⟩

/-- The difference form of the additive energy of two finite integer sets. -/
lemma addEnergy_eq_sum_reprCount (B I : Finset ℤ) :
    Finset.addEnergy B I = ∑ p ∈ I ×ˢ I, reprCount B (p.2 - p.1) := by
  unfold Finset.addEnergy reprCount
  simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [Finset.sum_product, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro q _
  congr 1
  apply propext
  dsimp only
  omega

/-- There are at most `|I| * |D|` ordered translate pairs whose difference
lies in `D`: the first translate and its difference determine the second. -/
lemma exceptional_translate_count_le (I D : Finset ℤ) :
    ((I ×ˢ I).filter (fun p ↦ p.2 - p.1 ∈ D)).card ≤ I.card * D.card := by
  calc
    _ ≤ (I ×ˢ D).card := Finset.card_le_card_of_injOn
      (fun p ↦ (p.1, p.2 - p.1))
      (by
        intro p hp
        obtain ⟨hp, hd⟩ := Finset.mem_filter.mp hp
        exact Finset.mem_product.mpr ⟨(Finset.mem_product.mp hp).1, hd⟩)
      (by
        intro p _ q _ h
        have h1 := congrArg Prod.fst h
        have h2 := congrArg Prod.snd h
        apply Prod.ext <;> dsimp at * <;> omega)
    _ = _ := Finset.card_product _ _

lemma two_mul_count_le_indicator {A : Finset ℕ} (hA : IsBh 3 A) (d : ℤ) :
    2 * count A d ≤ (if d = 0 then 2 * A.card.choose 2 else 0) + A.card +
      (if d ∈ differences A then 2 * A.card else 0) := by
  by_cases hd : d = 0
  · subst d
    rw [count_zero hA]
    simp only [ite_true]
    omega
  · by_cases hm : d ∈ differences A
    · have := count_le hA hd
      simp only [hd, hm, ite_false, ite_true, zero_add]
      omega
    · simpa [hd, hm] using two_mul_count_le hA hm

/-- Localization/energy bound for an arbitrary finite set of integer translates.
The matching contribution is `k*u²/2`, with at most `k²` exceptional differences. -/
theorem energy_le {A : Finset ℕ} (hA : IsBh 3 A) (I : Finset ℤ) :
    2 * Finset.addEnergy (sums A) I ≤
      2 * A.card.choose 2 * I.card + A.card * I.card ^ 2 + 2 * A.card ^ 3 * I.card := by
  have hdiag : ((I ×ˢ I).filter (fun p ↦ p.2 - p.1 = 0)).card = I.card := by
    simp only [sub_eq_zero, eq_comm, ← Finset.diag_eq_filter]
    simp [Finset.diag]
  let C := (I ×ˢ I).filter (fun p ↦ p.2 - p.1 ∈ differences A)
  have hC : C.card ≤ I.card * A.card ^ 2 :=
    (exceptional_translate_count_le I (differences A)).trans
      (Nat.mul_le_mul_left _ (card_differences_le A))
  rw [addEnergy_eq_sum_reprCount, Finset.mul_sum]
  simp_rw [← count_eq_reprCount hA]
  calc
    _ ≤ ∑ p ∈ I ×ˢ I, ((if p.2 - p.1 = 0 then 2 * A.card.choose 2 else 0) +
        A.card + (if p.2 - p.1 ∈ differences A then 2 * A.card else 0)) :=
      Finset.sum_le_sum fun p _ ↦ two_mul_count_le_indicator hA (p.2 - p.1)
    _ = 2 * A.card.choose 2 * I.card + A.card * I.card ^ 2 + 2 * A.card * C.card := by
      simp only [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const,
        smul_eq_mul, Finset.card_product, hdiag]
      dsimp [C]
      ring
    _ ≤ _ := by
      have := Nat.mul_le_mul_left (2 * A.card) hC
      nlinarith

/-- Restricted sumsets are supported on the expected integer interval. -/
lemma sums_subset_interval {N : ℕ} {A : Finset ℕ} (hAN : A ⊆ Icc 1 N) :
    sums A ⊆ Icc (2 : ℤ) (2 * (N : ℤ)) := by
  intro x hx
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨hsA, hs2⟩ := Finset.mem_powersetCard.mp hs
  have hlow : 2 ≤ s.val.sum := by
    have := Multiset.card_nsmul_le_sum (s := s.val) (a := 1)
      (fun a ha ↦ (Finset.mem_Icc.mp (hAN (hsA ha))).1)
    simpa [← Finset.card_def, hs2] using this
  have hupp : s.val.sum ≤ 2 * N := by
    have := Multiset.sum_le_card_nsmul s.val N
      (fun a ha ↦ (Finset.mem_Icc.mp (hAN (hsA ha))).2)
    simpa [← Finset.card_def, hs2] using this
  apply Finset.mem_Icc.mpr
  dsimp [pairSum]
  constructor <;> omega

/-- Sliding `u` consecutive integer translates and Cauchy--Schwarz give the
finite inequality underlying the constant-4 upper bound. It is valid for `u=0`
and for the empty set as well. -/
theorem localized_energy_bound {N : ℕ} {A : Finset ℕ}
    (hAN : A ⊆ Icc 1 N) (hA : IsBh 3 A) (u : ℕ) :
    2 * (A.card.choose 2) ^ 2 * u ^ 2 ≤
      (2 * N + u) * (2 * A.card.choose 2 * u + A.card * u ^ 2 + 2 * A.card ^ 3 * u) := by
  let I := Icc (1 : ℤ) (u : ℤ)
  let J := Icc (1 : ℤ) (2 * (N : ℤ) + (u : ℤ))
  have hI : I.card = u := by simp [I, Int.card_Icc]
  have hJ : J.card = 2 * N + u := by
    rw [Int.card_Icc]
    omega
  have hsupport : ((sums A ×ˢ I).filter (fun p ↦ p.1 + p.2 ∈ J)) = sums A ×ˢ I := by
    apply Finset.filter_eq_self.mpr
    intro p hp
    have hx := Finset.mem_Icc.mp (sums_subset_interval hAN (Finset.mem_product.mp hp).1)
    have hi := Finset.mem_Icc.mp (Finset.mem_product.mp hp).2
    apply Finset.mem_Icc.mpr
    dsimp [J, I] at *
    constructor <;> omega
  have hl := Finset.card_sq_le_card_mul_addEnergy (sums A) I J
  rw [hsupport, Finset.card_product, hI, card_sums hA, hJ, mul_pow] at hl
  have hu := energy_le hA I
  rw [hI] at hu
  calc
    _ ≤ (2 * N + u) * (2 * Finset.addEnergy (sums A) I) := by
      nlinarith only [hl]
    _ ≤ _ := Nat.mul_le_mul_left _ hu

/-- A convenient real, polynomial consequence of localization with `u=t*k²`.
The coefficient of `N`, after dividing by `t`, is `4 + 12/t`. -/
theorem parameter_cubic_bound {N : ℕ} {A : Finset ℕ}
    (hAN : A ⊆ Icc 1 N) (hA : IsBh 3 A) {t : ℕ} (ht : 0 < t) :
    (t : ℝ) * (A.card : ℝ) ^ 3 ≤
      (4 * (t : ℝ) + 12) * (N : ℝ) +
        2 * (t : ℝ) * ((t : ℝ) + 4) * (A.card : ℝ) ^ 2 := by
  let k : ℝ := A.card
  let T : ℝ := t
  have hk0 : 0 ≤ k := Nat.cast_nonneg _
  have ht0 : 0 < T := by dsimp [T]; exact_mod_cast ht
  have hN : 0 ≤ (N : ℝ) := Nat.cast_nonneg _
  change T * k ^ 3 ≤ (4 * T + 12) * (N : ℝ) + 2 * T * (T + 4) * k ^ 2
  by_cases hk : A.card = 0
  · simp only [k, hk, Nat.cast_zero, zero_pow (by decide : 3 ≠ 0),
      zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero]
    positivity
  have hk1 : 1 ≤ k := by dsimp [k]; exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk
  have hchoose : (A.card.choose 2 : ℝ) = k * (k - 1) / 2 := Nat.cast_choose_two ℝ _
  have he : 2 * (A.card.choose 2 : ℝ) ^ 2 * (T * k ^ 2) ^ 2 ≤
      (2 * (N : ℝ) + T * k ^ 2) *
        (2 * (A.card.choose 2 : ℝ) * (T * k ^ 2) + k * (T * k ^ 2) ^ 2 +
          2 * k ^ 3 * (T * k ^ 2)) := by
    dsimp [T, k]
    exact_mod_cast localized_energy_bound hAN hA (t * A.card ^ 2)
  rw [hchoose] at he
  have hm : 2 * (k * (k - 1) / 2) ≤ k ^ 3 := by
    nlinarith [mul_le_mul_of_nonneg_right hk1 (sq_nonneg k)]
  have hinner : 2 * (k * (k - 1) / 2) * (T * k ^ 2) + k * (T * k ^ 2) ^ 2 +
      2 * k ^ 3 * (T * k ^ 2) ≤ (T * k ^ 5) * (T + 3) := by
    calc
      _ ≤ k ^ 3 * (T * k ^ 2) + k * (T * k ^ 2) ^ 2 +
          2 * k ^ 3 * (T * k ^ 2) := by gcongr
      _ = _ := by ring
  have he' := he.trans (mul_le_mul_of_nonneg_left hinner
    (show 0 ≤ 2 * (N : ℝ) + T * k ^ 2 by positivity))
  have hmul : (T * k * (k - 1) ^ 2) * (T * k ^ 5) ≤
      (2 * (2 * (N : ℝ) + T * k ^ 2) * (T + 3)) * (T * k ^ 5) := by
    nlinarith only [he']
  have hcancel := (mul_le_mul_iff_left₀ (show 0 < T * k ^ 5 by positivity)).mp hmul
  nlinarith only [hcancel, mul_nonneg ht0.le hk0]

/-- The same parameterized finite cubic bound, entirely over the naturals. -/
theorem parameter_cubic_bound_nat {N : ℕ} {A : Finset ℕ}
    (hAN : A ⊆ Icc 1 N) (hA : IsBh 3 A) {t : ℕ} (ht : 0 < t) :
    t * A.card ^ 3 ≤ (4 * t + 12) * N + 2 * t * (t + 4) * A.card ^ 2 := by
  exact_mod_cast parameter_cubic_bound hAN hA ht

end PairDifference

open Finset Filter

/-- Uniform eventual cubic constant 4 for strong B₃ sets. Small cardinalities
are handled separately, so there is no hypothesis that the cardinalities grow. -/
theorem eventually_card_three_cubic_le_four_add {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ A : Finset ℕ,
      A ⊆ Icc 1 N → IsBh 3 A →
      (A.card : ℝ) ^ 3 ≤ (4 + ε) * (N : ℝ) := by
  obtain ⟨t, ht⟩ := exists_nat_gt (24 / ε)
  let T : ℝ := t
  have htpos : 0 < T := lt_trans (div_pos (by norm_num) hε) ht
  have htNat : 0 < t := by dsimp [T] at htpos; exact_mod_cast htpos
  have hT : 24 ≤ ε * T := by
    have := (div_lt_iff₀ hε).mp ht
    dsimp [T]
    nlinarith only [this]
  let b : ℝ := 2 * T + 8
  let K : ℝ := ((4 + ε) * b) / (ε / 2)
  have hδ : 0 < ε / 2 := by positivity
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop (K ^ 3))] with N hN
  intro A hAN hA
  let k : ℝ := A.card
  have hk : 0 ≤ k := Nat.cast_nonneg _
  have hN0 : 0 ≤ (N : ℝ) := Nat.cast_nonneg _
  have hp := PairDifference.parameter_cubic_bound hAN hA htNat
  change T * k ^ 3 ≤ (4 * T + 12) * (N : ℝ) + 2 * T * (T + 4) * k ^ 2 at hp
  have hcoef : 4 * T + 12 ≤ T * (4 + ε / 2) := by nlinarith only [hT]
  have hmulN := mul_le_mul_of_nonneg_right hcoef hN0
  have hpoly : T * k ^ 3 ≤ T * ((4 + ε / 2) * (N : ℝ) + b * k ^ 2) := by
    dsimp [b]
    nlinarith only [hp, hmulN]
  have hp' : k ^ 3 ≤ (4 + ε / 2) * (N : ℝ) + b * k ^ 2 :=
    (mul_le_mul_iff_right₀ htpos).mp hpoly
  by_cases hsmall : k ≤ K
  · calc
      k ^ 3 ≤ K ^ 3 := pow_le_pow_left₀ hk hsmall 3
      _ ≤ (N : ℝ) := hN
      _ ≤ (4 + ε) * (N : ℝ) := by nlinarith only [hN0, hε]
  · have hlarge : (4 + ε) * b ≤ (ε / 2) * k := by
      have := (div_le_iff₀ hδ).mp (show ((4 + ε) * b) / (ε / 2) ≤ k from
        le_of_lt (lt_of_not_ge hsmall))
      simpa only [mul_comm] using this
    have hm := mul_le_mul_of_nonneg_right hlarge (sq_nonneg k)
    have hb := mul_le_mul_of_nonneg_left hp' (show 0 ≤ 4 + ε by linarith)
    have hout : (4 + ε / 2) * k ^ 3 ≤ (4 + ε / 2) * ((4 + ε) * (N : ℝ)) := by
      nlinarith only [hm, hb]
    exact (mul_le_mul_iff_right₀ (show 0 < 4 + ε / 2 by linarith)).mp hout

/-- The extremal function has eventual cubic upper constant 4. This improves
constant 6, but is NOT the sharp constant 1 conjecture. -/
theorem eventually_f_three_cubic_le_four_add {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, (f N 3 : ℝ) ^ 3 ≤ (4 + ε) * (N : ℝ) := by
  filter_upwards [eventually_card_three_cubic_le_four_add hε] with N hN
  obtain ⟨A, hAN, hA, hcard⟩ := f_attained N 3
  simpa [hcard] using hN A hAN hA

end Erdos241Research
