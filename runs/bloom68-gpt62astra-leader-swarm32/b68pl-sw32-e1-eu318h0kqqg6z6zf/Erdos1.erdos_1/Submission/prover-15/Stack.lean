import Submission.Core

/-! # Binary stacks of generators from an integer form with separated digits -/

namespace Erdos1Construction
open scoped BigOperators

variable {ι : Type} [Fintype ι] [DecidableEq ι] {m : ℕ}

/-- The positions of the binary digits selected in one coordinate. -/
private def stackBits (S : Finset (ι × Fin m)) (i : ι) : Finset ℕ :=
  ((Finset.univ : Finset (Fin m)).filter (fun j => (i,j) ∈ S)).map Fin.valEmbedding

private def stackCode (S : Finset (ι × Fin m)) (i : ι) : ℕ :=
  ∑ j ∈ stackBits S i, 2^j

omit [Fintype ι] in
private theorem stackCode_lt (S : Finset (ι × Fin m)) (i : ι) :
    stackCode S i < 2^m := by
  apply Nat.geomSum_lt (by decide : 2 ≤ 2)
  intro j hj
  obtain ⟨k, _, rfl⟩ := Finset.mem_map.mp hj
  exact k.isLt

omit [Fintype ι] in
private theorem stackCode_inj : Function.Injective (stackCode (ι := ι) (m := m)) := by
  intro S T h
  ext ⟨i,j⟩
  have hh := Finset.geomSum_injective (show 2 ≤ 2 by decide) (congrFun h i)
  have hmem := Finset.ext_iff.mp hh j.val
  simpa [stackBits, Fin.val_inj] using hmem

/-- Lifting binary digits does not create collisions among the indexed subset sums. -/
private theorem stack_sum_inj (a : ι → ℤ) (ha : ∀ i, 0 < a i) (hs : DigitSep m a) :
    Function.Injective (fun S : Finset (ι × Fin m) => ∑ p ∈ S, (a p.1).toNat * 2^p.2.val) := by
  classical
  have hsum (S : Finset (ι × Fin m)) :
      (∑ p ∈ S, (a p.1).toNat * 2^p.2.val) = ∑ i, (a i).toNat * stackCode S i := by
    let w := fun p : ι × Fin m => (a p.1).toNat * 2^p.2.val
    change S.sum w = _
    rw [← Finset.sum_ite_mem_eq S w, Fintype.sum_prod_type]
    simp [w, stackCode, stackBits, Finset.sum_filter, Finset.mul_sum, mul_ite]
  intro S T h
  dsimp only at h
  rw [hsum, hsum] at h
  have hi : (∑ i, a i * (stackCode S i : ℤ)) = ∑ i, a i * (stackCode T i : ℤ) := by
    have h' := congrArg (fun n : ℕ => (n : ℤ)) h
    push_cast at h'
    simpa only [Int.toNat_of_nonneg (le_of_lt (ha _))] using h'
  let z := fun i => (stackCode S i : ℤ) - (stackCode T i : ℤ)
  have hz : z = 0 := by
    apply hs
    · intro i
      have hS : (stackCode S i : ℤ) < (2:ℤ)^m := by exact_mod_cast stackCode_lt S i
      have hT : (stackCode T i : ℤ) < (2:ℤ)^m := by exact_mod_cast stackCode_lt T i
      dsimp [z]
      rw [abs_lt]
      omega
    · simpa [z, mul_sub, Finset.sum_sub_distrib] using sub_eq_zero.mpr hi
  apply stackCode_inj
  funext i
  have hzi := congrFun hz i
  change (stackCode S i : ℤ) - (stackCode T i : ℤ) = 0 at hzi
  omega

/-- Given a separated integer form, include `m` binary digits for each coefficient. -/
theorem digitStack (a : ι → ℤ) (ha : ∀ i, 0 < a i) (hs : DigitSep m a) :
    ∃ A : Finset ℕ, A.card = Fintype.card ι * m ∧
      (fun (⟨S, _⟩ : A.powerset) => S.sum id).Injective ∧
      ∀ n ∈ A, 0 < n ∧ ∃ i : ι, n ≤ (a i).toNat * 2^m := by
  classical
  let w := fun p : ι × Fin m => (a p.1).toNat * 2^p.2.val
  have hinj : Function.Injective (fun S : Finset (ι × Fin m) => S.sum w) := stack_sum_inj a ha hs
  have hw : Function.Injective w := by
    intro p q h
    apply Finset.singleton_inj.mp
    apply hinj
    simpa only [Finset.sum_singleton] using h
  refine ⟨Finset.univ.image w, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hw]
    simp
  · rintro ⟨S, hS⟩ ⟨T, hT⟩ h
    apply Subtype.ext
    rw [Finset.powerset_image] at hS hT
    obtain ⟨S', _, rfl⟩ := Finset.mem_image.mp hS
    obtain ⟨T', _, rfl⟩ := Finset.mem_image.mp hT
    change (S'.image w).sum id = (T'.image w).sum id at h
    rw [Finset.sum_image hw.injOn, Finset.sum_image hw.injOn] at h
    exact congrArg (Finset.image w) (hinj h)
  · intro n hn
    obtain ⟨⟨i,j⟩, _, rfl⟩ := Finset.mem_image.mp hn
    change 0 < (a i).toNat * 2^j.val ∧ _
    constructor
    · have hpos : 0 < (a i).toNat := by have := ha i; omega
      positivity
    · exact ⟨i, Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) j.isLt.le)⟩

end Erdos1Construction
