import Submission.LatticeDefs

/-! # Distinct subset sums from a bounded-relation-free row -/

namespace HaarCube

/-- Sign changes in the row can be absorbed into the relation coefficients. -/
private theorem rowFree_abs {ι : Type*} [Fintype ι] {b : ι → ℤ} {T : ℕ}
    (hf : RowFree b T) : RowFree (fun i => |b i|) T := by
  intro z hz hsum
  let z' (i : ι) := if 0 ≤ b i then z i else -z i
  have hz' : z' = 0 := by
    apply hf
    · intro i
      by_cases h : 0 ≤ b i <;> simpa [z', h] using hz i
    · refine (Finset.sum_congr rfl (g := fun i => |b i| * z i) ?_).trans hsum
      intro i _
      by_cases h : 0 ≤ b i
      · simp [z', h, abs_of_nonneg h]
      · simp [z', h, abs_of_neg (lt_of_not_ge h)]
  funext i
  have hi := congrFun hz' i
  by_cases h : 0 ≤ b i <;> simpa [z', h] using hi

/-- Group a set of labels by row coordinate. Each group's binary coefficient is
strictly below `2 ^ t`, so the row detects a difference between two coefficients. -/
private theorem binary_sum_injective {ι : Type*} [Fintype ι] {t : ℕ} (b : ι → ℤ)
    (hf : RowFree b (2 ^ t)) :
    Function.Injective (fun s : Finset (ι × Fin t) =>
      ∑ p ∈ s, 2 ^ p.2.val * (b p.1).natAbs) := by
  classical
  let digits (s : Finset (ι × Fin t)) (i : ι) := Finset.univ.filter fun j => (i, j) ∈ s
  let coeff (s : Finset (ι × Fin t)) (i : ι) := ∑ k ∈ (digits s i).map Fin.valEmbedding, 2 ^ k
  have bound (s : Finset (ι × Fin t)) (i : ι) : coeff s i < 2 ^ t := by
    apply Nat.geomSum_lt (by decide : 2 ≤ 2)
    intro k hk
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hk
    exact j.isLt
  have group (s : Finset (ι × Fin t)) : (∑ p ∈ s, 2 ^ p.2.val * (b p.1).natAbs) =
      ∑ i, coeff s i * (b i).natAbs := by
    simpa only [coeff, Finset.sum_map, Fin.valEmbedding_apply, Finset.sum_mul] using
      Finset.sum_finset_product' s Finset.univ (digits s) (by intro p; simp [digits])
        (f := fun i j => 2 ^ j.val * (b i).natAbs)
  intro s u h
  have hNat := (group s).symm.trans (h.trans (group u))
  have hInt : (∑ i, (coeff s i : ℤ) * |b i|) = ∑ i, (coeff u i : ℤ) * |b i| := by
    simpa only [Nat.cast_sum, Nat.cast_mul, Int.natCast_natAbs] using
      congrArg (fun n : ℕ => (n : ℤ)) hNat
  let d (i : ι) : ℤ := (coeff s i : ℤ) - (coeff u i : ℤ)
  have hd : d = 0 := by
    apply (rowFree_abs hf) d
    · intro i
      have hs := bound s i
      have hu := bound u i
      dsimp only [d]
      rw [abs_lt]
      omega
    · simp only [d, mul_sub, Finset.sum_sub_distrib, sub_eq_zero]
      simpa only [mul_comm] using hInt
  apply Finset.ext
  rintro ⟨i, j⟩
  have hi : coeff s i = coeff u i := by
    have hdi := congrFun hd i
    dsimp [d] at hdi
    omega
  have hdigits : digits s i = digits u i :=
    Finset.map_injective Fin.valEmbedding (Finset.geomSum_injective (n := 2) le_rfl hi)
  simpa [digits] using Finset.ext_iff.mp hdigits j

/-- The binary weights on a row give `card ι * t` positive integers with distinct subset sums. -/
theorem binary_witness {ι : Type*} [Fintype ι] [Nonempty ι] {t B : ℕ}
    (ht : 0 < t) (b : ι → ℤ) (hf : RowFree b (2^t)) (hb : ∀ i, (b i).natAbs ≤ B) :
    ∃ (N : ℕ) (A : Finset ℕ), A ⊆ Finset.Icc 1 N ∧
      (fun (S : A.powerset) => S.val.sum id).Injective ∧ N ≠ 0 ∧
      A.card = Fintype.card ι * t ∧ N ≤ 2^t * B := by
  classical
  let w (p : ι × Fin t) := 2 ^ p.2.val * (b p.1).natAbs
  have hsets : Function.Injective (fun s : Finset (ι × Fin t) => s.sum w) :=
    binary_sum_injective b hf
  have hinj : Function.Injective w := by
    intro p q hpq
    exact Finset.singleton_inj.mp (hsets (by simpa using hpq))
  have pos (p : ι × Fin t) : 0 < w p := by
    apply Nat.pos_of_ne_zero
    intro hp
    exact Finset.singleton_ne_empty p (hsets (by simpa using hp))
  have upper (p : ι × Fin t) : w p ≤ 2 ^ t * B :=
    Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 2) p.2.isLt.le) (hb p.1)
  let e : (ι × Fin t) ↪ ℕ := ⟨w, hinj⟩
  let A := Finset.univ.map e
  refine ⟨2 ^ t * B, A, ?_, ?_, ?_, ?_, le_rfl⟩
  · intro n hn
    obtain ⟨p, _, rfl⟩ := Finset.mem_map.mp hn
    exact Finset.mem_Icc.mpr ⟨pos p, upper p⟩
  · intro S T h
    obtain ⟨s, _, hs⟩ := Finset.subset_map_iff.mp (Finset.mem_powerset.mp S.property : S.val ⊆ A)
    obtain ⟨u, _, hu⟩ := Finset.subset_map_iff.mp (Finset.mem_powerset.mp T.property : T.val ⊆ A)
    change S.val.sum id = T.val.sum id at h
    rw [hs, hu] at h
    have hsu : s = u := hsets (by simpa [e] using h)
    exact Subtype.ext (by rw [hs, hu, hsu])
  · let p : ι × Fin t := (Classical.arbitrary ι, ⟨0, ht⟩)
    exact (lt_of_lt_of_le (pos p) (upper p)).ne'
  · simp [A, Fintype.card_prod]

end HaarCube
