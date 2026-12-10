import Mathlib

namespace RootReset

private def digitSum {L : ℕ} (s : Finset (Fin L)) : ℕ :=
  ∑ j ∈ s, 2 ^ (j : ℕ)

private lemma digitSum_lt {L : ℕ} (s : Finset (Fin L)) : digitSum s < 2 ^ L := by
  have h : ∀ k ∈ s.map Fin.valEmbedding, k < L := by
    intro k hk
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hk
    exact j.isLt
  simpa [digitSum] using Nat.geomSum_lt (m := 2) le_rfl h

private lemma digitSum_injective (L : ℕ) : Function.Injective (digitSum (L := L)) := by
  intro s t h
  apply Finset.map_injective Fin.valEmbedding
  apply Finset.geomSum_injective (n := 2) le_rfl
  simpa [digitSum] using h

/-- Subset sums distinguish finsets of indices, before passing to the image of the weights. -/
private lemma indexedSum_injective {ι : Type} [Fintype ι] (a : ι → ℕ) (L : ℕ)
    (hf : ∀ e : ι → ℤ, (∀ i, |e i| < (2 : ℤ) ^ L) →
      (∑ i, (a i : ℤ) * e i) = 0 → ∀ i, e i = 0) :
    Function.Injective (fun S : Finset (ι × Fin L) ↦ ∑ p ∈ S, a p.1 * 2 ^ (p.2 : ℕ)) := by
  classical
  let bits (S : Finset (ι × Fin L)) (i : ι) : Finset (Fin L) :=
    Finset.univ.filter fun j ↦ (i, j) ∈ S
  have regroup (S : Finset (ι × Fin L)) :
      (∑ p ∈ S, a p.1 * 2 ^ (p.2 : ℕ)) = ∑ i, a i * digitSum (bits S i) := by
    simp only [digitSum, Finset.mul_sum]
    exact Finset.sum_finset_product S Finset.univ (bits S) (by simp [bits])
  intro S T h
  have hsum := (regroup S).symm.trans (h.trans (regroup T))
  let e (i : ι) : ℤ := (digitSum (bits S i) : ℤ) - digitSum (bits T i)
  have hbound (i : ι) : |e i| < (2 : ℤ) ^ L := by
    have ltBound (U : Finset (ι × Fin L)) : (digitSum (bits U i) : ℤ) < (2 : ℤ) ^ L := by
      exact_mod_cast digitSum_lt (bits U i)
    have hs := ltBound S
    have ht := ltBound T
    dsimp only [e]
    rw [abs_lt]
    omega
  have hrel : (∑ i, (a i : ℤ) * e i) = 0 := by
    simp only [e, mul_sub, Finset.sum_sub_distrib, sub_eq_zero]
    exact_mod_cast hsum
  have he := hf e hbound hrel
  ext ⟨i, j⟩
  have hi : (digitSum (bits S i) : ℤ) - digitSum (bits T i) = 0 := he i
  have hnat : digitSum (bits S i) = digitSum (bits T i) := by exact_mod_cast sub_eq_zero.mp hi
  simpa [bits] using Finset.ext_iff.mp (digitSum_injective L hnat) j

/-- Expand each weight into `L` binary places. The bounded relation hypothesis ensures
that all subset sums of the resulting finset are distinct. -/
lemma expandDigits {ι : Type} [Fintype ι] (a : ι → ℕ) (L N : ℕ)
    (ha_pos : ∀ i, 0 < a i) (ha_le : ∀ i, a i * 2 ^ L ≤ N)
    (hf : ∀ e : ι → ℤ, (∀ i, |e i| < (2 : ℤ) ^ L) →
      (∑ i, (a i : ℤ) * e i) = 0 → ∀ i, e i = 0) :
    ∃ A : Finset ℕ, A.card = Fintype.card ι * L ∧ A ⊆ Finset.Icc 1 N ∧
      (fun (⟨S, _⟩ : A.powerset) => S.sum id).Injective := by
  classical
  let w (p : ι × Fin L) : ℕ := a p.1 * 2 ^ (p.2 : ℕ)
  have hsums : Function.Injective (fun S : Finset (ι × Fin L) ↦ S.sum w) :=
    indexedSum_injective a L hf
  have hw : Function.Injective w := by
    intro p q hpq
    apply Finset.singleton_injective
    apply hsums
    simpa using hpq
  let f : (ι × Fin L) ↪ ℕ := ⟨w, hw⟩
  refine ⟨Finset.univ.map f, ?_, ?_, ?_⟩
  · simp
  · intro x hx
    obtain ⟨⟨i, j⟩, _, rfl⟩ := Finset.mem_map.mp hx
    apply Finset.mem_Icc.mpr
    change 1 ≤ a i * 2 ^ (j : ℕ) ∧ a i * 2 ^ (j : ℕ) ≤ N
    exact ⟨Nat.mul_pos (ha_pos i) (by positivity),
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) j.isLt.le)).trans (ha_le i)⟩
  · rintro ⟨S, hS⟩ ⟨T, hT⟩ h
    obtain ⟨s, _, rfl⟩ := Finset.subset_map_iff.mp (Finset.mem_powerset.mp hS)
    obtain ⟨t, _, rfl⟩ := Finset.subset_map_iff.mp (Finset.mem_powerset.mp hT)
    apply Subtype.ext
    apply congrArg (Finset.map f)
    apply hsums
    simpa [f] using h

end RootReset
