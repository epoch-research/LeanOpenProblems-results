import FormalConjecturesUtil

/-!
# From a signed row to positive weights with distinct subset sums

Choose a height `H` above the entire absolute span of the row, in the same
residue class as its entries. A ternary relation for the weights `(H - a i) / M`
would give a signed sum of the original entries divisible by `H`. Its absolute
value is less than `H`, so the original ternary independence applies.
-/

namespace SumDistinctCycle
open Finset

private def TernaryIndependent {ι : Type*} (I : Finset ι) (a : ι → ℤ) : Prop :=
  ∀ z : ι → ℤ, (∀ i ∈ I, |z i| ≤ 1) → (∑ i ∈ I, z i * a i) = 0 → ∀ i ∈ I, z i = 0

private theorem independent_shift {ι : Type*} {I : Finset ι} {a b : ι → ℤ} {H m : ℤ}
    (ha : TernaryIndependent I a) (hH : (∑ i ∈ I, |a i|) < H)
    (hb : ∀ i ∈ I, m * b i = H - a i) : TernaryIndependent I b := by
  intro z hz hzb
  apply ha z hz
  have heq : (∑ i ∈ I, z i * a i) = H * (∑ i ∈ I, z i) - m * (∑ i ∈ I, z i * b i) := by
    rw [mul_sum, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun i hi => ?_
    linear_combination z i * hb i hi
  apply Int.eq_zero_of_abs_lt_dvd (m := H)
  · exact ⟨∑ i ∈ I, z i, by simpa only [hzb, mul_zero, sub_zero] using heq⟩
  · calc
      |∑ i ∈ I, z i * a i| ≤ ∑ i ∈ I, |z i * a i| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ I, |a i| := by
        refine sum_le_sum fun i hi => ?_
        rw [abs_mul]
        simpa only [one_mul] using mul_le_mul_of_nonneg_right (hz i hi) (abs_nonneg (a i))
      _ < H := hH

/-- Construct the positive row, keeping a uniform bound on each scaled entry. -/
private theorem make_positive {ι : Type*} (I : Finset ι) (a : ι → ℤ) (m : ℤ)
    (hm : 0 < m) (hmod : ∀ i ∈ I, m ∣ a i - 1) (ha : TernaryIndependent I a) :
    ∃ c : ι → ℕ, TernaryIndependent I (fun i => (c i : ℤ)) ∧
      ∀ i ∈ I, 0 < c i ∧ m * (c i : ℤ) ≤ 2 * (∑ j ∈ I, |a j|) + m + 1 := by
  let W := ∑ i ∈ I, |a i|
  let H := m * (W / m + 1) + 1
  have hrem := Int.emod_add_mul_ediv W m
  have hWH : W < H := by
    dsimp only [H]
    linarith only [hrem, Int.emod_lt_of_pos W hm]
  have hHle : H ≤ W + m + 1 := by
    dsimp only [H]
    linarith only [hrem, Int.emod_nonneg W hm.ne']
  have hHmod : m ∣ H - 1 := ⟨W / m + 1, by simp [H]⟩
  have hw (i : ι) (hi : i ∈ I) : |a i| ≤ W := single_le_sum (fun j _ => abs_nonneg (a j)) hi
  let c (i : ι) := ((H - a i) / m).toNat
  have hc (i : ι) (hi : i ∈ I) : 0 < c i ∧ m * (c i : ℤ) = H - a i := by
    have hdvd : m ∣ H - a i := by
      rw [show H - a i = (H - 1) - (a i - 1) by ring]
      exact dvd_sub hHmod (hmod i hi)
    have hdiff : 0 < H - a i := sub_pos.mpr (((le_abs_self _).trans (hw i hi)).trans_lt hWH)
    have hq := Int.ediv_pos_of_pos_of_dvd hdiff hm.le hdvd
    refine ⟨Int.pos_iff_toNat_pos.mp hq, ?_⟩
    dsimp only [c]
    rw [Int.toNat_of_nonneg hq.le, Int.mul_ediv_cancel' hdvd]
  refine ⟨c, independent_shift ha hWH (fun i hi => (hc i hi).2), ?_⟩
  intro i hi
  refine ⟨(hc i hi).1, ?_⟩
  rw [(hc i hi).2]
  change H - a i ≤ 2 * W + m + 1
  linarith only [hHle, hw i hi, neg_abs_le (a i)]

/-- The difference of two subset indicators is a ternary relation whenever
those subsets have equal sums. -/
private theorem eq_of_subset_sums {ι : Type*} [DecidableEq ι] {I : Finset ι} {c : ι → ℕ}
    (hc : TernaryIndependent I (fun i => (c i : ℤ))) {S T : Finset ι}
    (hS : S ⊆ I) (hT : T ⊆ I) (he : (∑ i ∈ S, c i) = ∑ i ∈ T, c i) : S = T := by
  let z (i : ι) : ℤ := (if i ∈ S then 1 else 0) - (if i ∈ T then 1 else 0)
  have hz (i : ι) (_ : i ∈ I) : |z i| ≤ 1 := by
    dsimp only [z]
    split_ifs <;> decide
  have he' : (∑ i ∈ S, (c i : ℤ)) = ∑ i ∈ T, (c i : ℤ) := by exact_mod_cast he
  have hrel : (∑ i ∈ I, z i * (c i : ℤ)) = 0 := by
    simp only [z, sub_mul, ite_mul, one_mul, zero_mul, sum_sub_distrib, sum_ite_mem,
      inter_eq_right.mpr hS, inter_eq_right.mpr hT, he', sub_self]
  have hz0 := hc z hz hrel
  ext i
  constructor
  · intro hi
    by_contra hn
    simpa [z, hi, hn] using hz0 i (hS hi)
  · intro hi
    by_contra hn
    simpa [z, hi, hn] using hz0 i (hT hi)

/-- Singletons detect repeated entries. After excluding these, sums on an
image subset are exactly the sums on its lifted index subset. -/
private theorem image_of_independent {ι : Type*} [DecidableEq ι] {I : Finset ι} {c : ι → ℕ}
    (hc : TernaryIndependent I (fun i => (c i : ℤ))) :
    (I.image c).card = I.card ∧
      (fun (⟨S, _⟩ : (I.image c).powerset) => S.sum id).Injective := by
  have hci : Set.InjOn c (I : Set ι) := by
    intro i hi j hj hij
    apply singleton_inj.mp
    apply eq_of_subset_sums hc (singleton_subset_iff.mpr hi) (singleton_subset_iff.mpr hj)
    simpa only [sum_singleton] using hij
  refine ⟨card_image_of_injOn hci, ?_⟩
  intro ⟨S, hS⟩ ⟨T, hT⟩ he
  obtain ⟨J, hJ, rfl⟩ := subset_image_iff.mp (mem_powerset.mp hS)
  obtain ⟨K, hK, rfl⟩ := subset_image_iff.mp (mem_powerset.mp hT)
  apply Subtype.ext
  change J.image c = K.image c
  change (J.image c).sum id = (K.image c).sum id at he
  rw [sum_image (hci.mono (coe_subset.mpr hJ)), sum_image (hci.mono (coe_subset.mpr hK))] at he
  exact congrArg (Finset.image c) (eq_of_subset_sums hc hJ hK he)

/-- A bounded, ternary-independent signed row all of whose entries are `1` mod
`M` yields a positive finset of the same cardinality with distinct subset sums. -/
theorem positive_row {ι : Type*} [DecidableEq ι] (I : Finset ι) (a : ι → ℤ) (M : ℕ) (hM : 2 ≤ M)
    (hmN : M ≤ 2 ^ I.card)
    (hmod : ∀ i ∈ I, (M : ℤ) ∣ a i - 1)
    (hspan : (∑ i ∈ I, |a i|) ≤ (32 : ℤ) * 2 ^ I.card)
    (hinj : ∀ z : ι → ℤ, (∀ i ∈ I, |z i| ≤ 1) → (∑ i ∈ I, z i * a i) = 0 → ∀ i ∈ I, z i = 0) :
    ∃ (N : ℕ) (A : Finset ℕ), N ≠ 0 ∧ A.card = I.card ∧ A ⊆ Finset.Icc 1 N ∧
      (fun (⟨S, _⟩ : A.powerset) => S.sum id).Injective ∧ M * N ≤ 70 * 2 ^ I.card := by
  have hm : 0 < M := by omega
  obtain ⟨c, hc, hb⟩ := make_positive I a M (by exact_mod_cast hm) hmod hinj
  obtain ⟨hcard, hsums⟩ := image_of_independent hc
  have hmB : (M : ℤ) ≤ 2 ^ I.card := by exact_mod_cast hmN
  have hbound (i : ι) (hi : i ∈ I) : M * c i ≤ 66 * 2 ^ I.card := by
    have hzi : (M : ℤ) * (c i : ℤ) ≤ 66 * 2 ^ I.card := by
      linarith only [(hb i hi).2, hspan, hmB, (show (2 : ℤ) ≤ M by exact_mod_cast hM)]
    exact_mod_cast hzi
  let N := 66 * 2 ^ I.card / M
  have hnum : M ≤ 66 * 2 ^ I.card := hmN.trans (Nat.le_mul_of_pos_left _ (by decide))
  refine ⟨N, I.image c, (Nat.div_pos hnum hm).ne', hcard, ?_, hsums, ?_⟩
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    refine mem_Icc.mpr ⟨(hb i hi).1, (Nat.le_div_iff_mul_le hm).mpr ?_⟩
    simpa only [Nat.mul_comm (c i) M] using hbound i hi
  · calc
      M * N ≤ 66 * 2 ^ I.card := Nat.mul_div_le _ _
      _ ≤ 70 * 2 ^ I.card := Nat.mul_le_mul_right _ (by decide)

end SumDistinctCycle
