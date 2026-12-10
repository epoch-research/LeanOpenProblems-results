import FormalConjecturesUtil

/-!
# Elementary extremal and counting lemmas for B_h sets

These lemmas concern precisely the multiset uniqueness property in `Erdos241.f`.
-/

open Finset

namespace Erdos241Bounds

/-- The B_h condition, including sums with repeated summands. -/
def IsBh (A : Finset ℕ) (r : ℕ) : Prop :=
  ∀ m₁ m₂ : Multiset ℕ,
    m₁.card = r → m₂.card = r →
    (∀ x ∈ m₁, x ∈ A) → (∀ x ∈ m₂, x ∈ A) →
    m₁.sum = m₂.sum → m₁ = m₂

/-- The maximum cardinality with the same definition as `Erdos241.f`. -/
noncomputable def maxBh (N r : ℕ) : ℕ :=
  open scoped Classical in
  ((Icc 1 N).powerset.filter (fun A ↦ IsBh A r)).sup card

lemma isBh_empty (r : ℕ) : IsBh ∅ r := by
  intro m₁ m₂ _ _ h₁ h₂ _
  have hzero {m : Multiset ℕ} (h : ∀ x ∈ m, x ∈ (∅ : Finset ℕ)) : m = 0 :=
    Multiset.eq_zero_iff_forall_notMem.mpr (fun x hx ↦ notMem_empty x (h x hx))
  rw [hzero h₁, hzero h₂]

lemma IsBh.subset {A B : Finset ℕ} {r : ℕ} (hA : IsBh A r) (hBA : B ⊆ A) :
    IsBh B r := by
  intro m₁ m₂ hm₁ hm₂ h₁ h₂ hs
  exact hA m₁ m₂ hm₁ hm₂ (fun x hx ↦ hBA (h₁ x hx))
    (fun x hx ↦ hBA (h₂ x hx)) hs

lemma IsBh.of_le {A : Finset ℕ} {r s : ℕ} (hA : IsBh A s) (hrs : r ≤ s) :
    IsBh A r := by
  classical
  rcases A.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · exact isBh_empty r
  intro m₁ m₂ hm₁ hm₂ h₁ h₂ heq
  let pad := Multiset.replicate (s - r) a
  have hpad : ∀ x ∈ pad, x ∈ A := by
    intro x hx
    exact (Multiset.mem_replicate.mp hx).2 ▸ ha
  apply add_right_cancel (b := pad)
  apply hA (m₁ + pad) (m₂ + pad)
  · simp [pad, hm₁, Nat.add_sub_of_le hrs]
  · simp [pad, hm₂, Nat.add_sub_of_le hrs]
  · intro x hx
    exact (Multiset.mem_add.mp hx).elim (h₁ x) (hpad x)
  · intro x hx
    exact (Multiset.mem_add.mp hx).elim (h₂ x) (hpad x)
  · simp [heq]

lemma isBh_singleton (a r : ℕ) : IsBh {a} r := by
  intro m₁ m₂ hm₁ hm₂ h₁ h₂ _
  have h₁' : m₁ = Multiset.replicate r a :=
    Multiset.eq_replicate.mpr ⟨hm₁, fun x hx ↦ mem_singleton.mp (h₁ x hx)⟩
  have h₂' : m₂ = Multiset.replicate r a :=
    Multiset.eq_replicate.mpr ⟨hm₂, fun x hx ↦ mem_singleton.mp (h₂ x hx)⟩
  exact h₁'.trans h₂'.symm

lemma card_le_maxBh {N r : ℕ} {A : Finset ℕ} (hAN : A ⊆ Icc 1 N)
    (hA : IsBh A r) : A.card ≤ maxBh N r := by
  classical
  exact Finset.le_sup (f := card) (mem_filter.mpr ⟨mem_powerset.mpr hAN, hA⟩)

lemma exists_maxBh (N r : ℕ) :
    ∃ A : Finset ℕ, A ⊆ Icc 1 N ∧ IsBh A r ∧ A.card = maxBh N r := by
  classical
  let candidates := (Icc 1 N).powerset.filter (fun A ↦ IsBh A r)
  have hne : candidates.Nonempty :=
    ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), isBh_empty r⟩⟩
  obtain ⟨A, hA, hcard⟩ := Finset.exists_mem_eq_sup candidates hne card
  obtain ⟨hAN, hBh⟩ := mem_filter.mp hA
  exact ⟨A, mem_powerset.mp hAN, hBh, hcard.symm⟩

lemma maxBh_mono {r : ℕ} : Monotone (fun N ↦ maxBh N r) := by
  intro N M hNM
  dsimp only
  obtain ⟨A, hAN, hA, hcard⟩ := exists_maxBh N r
  rw [← hcard]
  exact card_le_maxBh (hAN.trans (Icc_subset_Icc_right hNM)) hA

lemma maxBh_antitone_order (N : ℕ) : Antitone (fun r ↦ maxBh N r) := by
  intro r s hrs
  dsimp only
  obtain ⟨A, hAN, hA, hcard⟩ := exists_maxBh N s
  rw [← hcard]
  exact card_le_maxBh hAN (hA.of_le hrs)

lemma one_le_maxBh {N r : ℕ} (hN : 1 ≤ N) : 1 ≤ maxBh N r := by
  have h := card_le_maxBh (A := {1})
    (singleton_subset_iff.mpr (mem_Icc.mpr ⟨le_rfl, hN⟩)) (isBh_singleton 1 r)
  simpa using h

lemma maxBh_le (N r : ℕ) : maxBh N r ≤ N := by
  obtain ⟨A, hAN, _, hcard⟩ := exists_maxBh N r
  rw [← hcard]
  simpa using card_le_card hAN

lemma maxBh_zero (r : ℕ) : maxBh 0 r = 0 := Nat.eq_zero_of_le_zero (maxBh_le 0 r)

/-- All multisets of size `r` have distinct sums in `[r,r*N]`. -/
lemma IsBh.multichoose_le {A : Finset ℕ} {N r : ℕ}
    (hA : IsBh A r) (hAN : A ⊆ Icc 1 N) :
    Nat.multichoose A.card r ≤ r * N + 1 - r := by
  classical
  let sumNat : Sym A r → ℕ := fun m ↦ (m.val.map Subtype.val).sum
  have hmem (m : Sym A r) (x : ℕ) (hx : x ∈ m.val.map Subtype.val) : x ∈ A := by
    obtain ⟨a, _, rfl⟩ := Multiset.mem_map.mp hx
    exact a.property
  have hcard (m : Sym A r) : (m.val.map Subtype.val).card = r := by
    simp
  have hsum (m : Sym A r) : sumNat m ∈ Icc r (r * N) := by
    apply mem_Icc.mpr
    constructor
    · have h := Multiset.card_nsmul_le_sum (s := m.val.map Subtype.val) (a := 1)
        (fun x hx ↦ (mem_Icc.mp (hAN (hmem m x hx))).1)
      simpa [sumNat, hcard] using h
    · have h := Multiset.sum_le_card_nsmul (m.val.map Subtype.val) N
        (fun x hx ↦ (mem_Icc.mp (hAN (hmem m x hx))).2)
      simpa [sumNat, hcard] using h
  let embed : Sym A r → (Icc r (r * N) : Finset ℕ) := fun m ↦ ⟨sumNat m, hsum m⟩
  have hinj : Function.Injective embed := by
    intro m₁ m₂ heq
    apply Sym.ext
    apply Multiset.map_injective (f := (Subtype.val : A → ℕ)) Subtype.val_injective
    apply hA _ _ (hcard m₁) (hcard m₂) (hmem m₁) (hmem m₂)
    exact congrArg Subtype.val heq
  simpa [Sym.card_sym_eq_multichoose, Fintype.card_coe, Nat.card_Icc] using
    Fintype.card_le_of_injective embed hinj

lemma maxBh_multichoose_le (N r : ℕ) :
    Nat.multichoose (maxBh N r) r ≤ r * N + 1 - r := by
  obtain ⟨A, hAN, hA, hcard⟩ := exists_maxBh N r
  rw [← hcard]
  exact hA.multichoose_le hAN

lemma six_mul_multichoose_three (k : ℕ) :
    6 * Nat.multichoose k 3 = k * (k + 1) * (k + 2) := by
  have h := Nat.ascFactorial_eq_factorial_mul_choose' k 3
  norm_num [Nat.ascFactorial_succ] at h
  rw [Nat.multichoose_eq]
  have hk : k + 3 - 1 = k + 2 := by omega
  rw [hk]
  nlinarith [h]

lemma maxBh_three_polynomial_le (N : ℕ) :
    maxBh N 3 * (maxBh N 3 + 1) * (maxBh N 3 + 2) ≤ 6 * (3 * N + 1 - 3) := by
  rw [← six_mul_multichoose_three]
  exact Nat.mul_le_mul_left 6 (maxBh_multichoose_le N 3)

lemma maxBh_three_cube_le (N : ℕ) : (maxBh N 3) ^ 3 ≤ 18 * N := by
  by_cases hN : N = 0
  · simp [hN, maxBh_zero]
  have h := maxBh_three_polynomial_le N
  have hb : 3 * N + 1 - 3 ≤ 3 * N := by omega
  have hk : 0 ≤ maxBh N 3 := Nat.zero_le _
  nlinarith [Nat.mul_le_mul_left 6 hb]

end Erdos241Bounds
