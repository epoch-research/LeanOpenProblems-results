import Submission.AuxDefs

/-! Binary expansion of a row without short integral relations. -/

namespace DSS

/-- Changing the sign of a label can be absorbed into its relation coefficient. -/
private theorem noShort_natAbs {ι : Type*} [Fintype ι] {a : ι → ℤ} {q : ℕ}
    (ha : NoShort a q) : NoShort (fun i ↦ ((a i).natAbs : ℤ)) q := by
  intro z hrel hz
  let w (i : ι) := if 0 ≤ a i then z i else -z i
  have hw : w = 0 := by
    apply ha
    · calc
        ∑ i, a i * w i = ∑ i, ((a i).natAbs : ℤ) * z i := by
          apply Finset.sum_congr rfl
          intro i _
          by_cases hi : 0 ≤ a i
          · simp [w, hi, abs_of_nonneg hi]
          · simp [w, hi, abs_of_neg (lt_of_not_ge hi)]
        _ = 0 := hrel
    · intro i
      by_cases hi : 0 ≤ a i <;> simpa [w, hi] using hz i
  funext i
  have hi := congrFun hw i
  by_cases h : 0 ≤ a i <;> simpa [w, h] using hi

section Digits

variable {ι : Type*} [DecidableEq ι] {m : ℕ}

/-- Positions selected by `s` in the `i`th row. -/
private def rowBits (s : Finset (ι × Fin m)) (i : ι) : Finset ℕ :=
  (Finset.univ.filter (fun j : Fin m ↦ (i, j) ∈ s)).map Fin.valEmbedding

private theorem mem_rowBits (s : Finset (ι × Fin m)) (i : ι) (j : Fin m) :
    j.val ∈ rowBits s i ↔ (i, j) ∈ s := by
  change Fin.valEmbedding j ∈ Finset.map _ _ ↔ _
  rw [Finset.mem_map']
  simp

private def rowValue (s : Finset (ι × Fin m)) (i : ι) : ℕ :=
  ∑ j ∈ rowBits s i, 2 ^ j

private theorem rowValue_lt (s : Finset (ι × Fin m)) (i : ι) : rowValue s i < 2 ^ m := by
  apply Nat.geomSum_lt (by decide : 2 ≤ 2)
  intro k hk
  obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hk
  exact j.isLt

private def binaryLabel (a : ι → ℤ) (p : ι × Fin m) : ℕ :=
  2 ^ p.2.val * (a p.1).natAbs

variable [Fintype ι]

private theorem sum_binaryLabel (a : ι → ℤ) (s : Finset (ι × Fin m)) :
    s.sum (binaryLabel a) = ∑ i, (a i).natAbs * rowValue s i := by
  calc
    _ = ∑ p : ι × Fin m, if p ∈ s then binaryLabel a p else 0 := by
      simp only [Finset.sum_ite_mem, Finset.univ_inter]
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp [binaryLabel, rowValue, rowBits, Finset.mul_sum, Finset.sum_filter, mul_ite, mul_comm]

/-- Equal sums force every row's binary values to agree: their differences are
strictly smaller than `2 ^ m`, so they cannot give a nonzero relation. -/
private theorem indexedSum_injective (a : ι → ℤ) (ha : NoShort a (2 ^ m)) :
    Function.Injective (fun s : Finset (ι × Fin m) ↦ s.sum (binaryLabel a)) := by
  intro s t h
  have he : ∑ i, (a i).natAbs * rowValue s i = ∑ i, (a i).natAbs * rowValue t i :=
    (sum_binaryLabel a s).symm.trans (h.trans (sum_binaryLabel a t))
  have hz : (fun i ↦ (rowValue s i : ℤ) - (rowValue t i : ℤ)) = 0 := by
    apply noShort_natAbs ha
    · simp only [mul_sub, Finset.sum_sub_distrib, sub_eq_zero]
      exact_mod_cast he
    · intro i
      have hs := rowValue_lt s i
      have ht := rowValue_lt t i
      rw [abs_lt]
      omega
  ext ⟨i, j⟩
  have hi : rowValue s i = rowValue t i := by
    have h0 := congrFun hz i
    change (rowValue s i : ℤ) - (rowValue t i : ℤ) = 0 at h0
    omega
  have hb : rowBits s i = rowBits t i := Finset.geomSum_injective (le_refl 2) hi
  rw [← mem_rowBits s i j, hb, mem_rowBits]

end Digits

/-- A dyadic row with no short relation gives a set of distinct subset sums
by using all `m` binary places of each coordinate. -/
theorem binarySets {n m : ℕ} (a : Fin (n+1) → ℤ) (hm : 0 < m) (ha : NoShort a (2^m))
    (K : ℝ) (hB : ∀ i, |(a i : ℝ)| ≤ K * ((2 : ℝ)^m)^n) :
    ∃ (N : ℕ) (A : Finset ℕ),
      (A ⊆ Finset.Icc 1 N ∧ (fun (⟨S, _⟩ : A.powerset) => S.sum id).Injective) ∧
      N ≠ 0 ∧ (N : ℝ) ≤ K * 2 ^ A.card := by
  let f : Fin (n+1) × Fin m → ℕ := binaryLabel a
  have hsum : (fun s : Finset (Fin (n+1) × Fin m) ↦ s.sum f).Injective :=
    indexedSum_injective a ha
  have hf : f.Injective := by
    intro p q h
    apply Finset.singleton_injective
    apply hsum
    simpa using h
  let A := Finset.univ.image f
  have hcard : A.card = (n+1) * m := by
    simp [A, Finset.card_image_of_injective _ hf]
  have hpos (k : ℕ) (hk : k ∈ A) : 0 < k := by
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hk
    apply Nat.pos_of_ne_zero
    intro h
    apply Finset.singleton_ne_empty p
    apply hsum
    simpa using h
  have hA : A.Nonempty :=
    ⟨_, Finset.mem_image_of_mem f (Finset.mem_univ (0, ⟨0, hm⟩))⟩
  let N := A.max' hA
  have hN : N ∈ A := A.max'_mem hA
  refine ⟨N, A, ⟨?_, ?_⟩, (hpos N hN).ne', ?_⟩
  · intro k hk
    exact Finset.mem_Icc.mpr ⟨hpos k hk, A.le_max' k hk⟩
  · rintro ⟨s, hs⟩ ⟨t, ht⟩ h
    obtain ⟨u, rfl⟩ := Finset.subset_univ_image_iff.mp (Finset.mem_powerset.mp hs)
    obtain ⟨v, rfl⟩ := Finset.subset_univ_image_iff.mp (Finset.mem_powerset.mp ht)
    apply Subtype.ext
    change u.image f = v.image f
    apply congrArg (Finset.image f)
    apply hsum
    change (u.image f).sum id = (v.image f).sum id at h
    simpa only [Finset.sum_image hf.injOn, id_eq] using h
  · obtain ⟨p, _, hp⟩ := Finset.mem_image.mp hN
    calc
      (N : ℝ) = 2 ^ p.2.val * |(a p.1 : ℝ)| := by
        rw [← hp]
        simp [f, binaryLabel, Nat.cast_natAbs, Int.cast_abs]
      _ ≤ 2 ^ m * (K * ((2 : ℝ)^m)^n) :=
        mul_le_mul (pow_le_pow_right₀ (by norm_num) p.2.isLt.le) (hB p.1) (abs_nonneg _)
          (by positivity)
      _ = K * 2 ^ A.card := by
        rw [hcard, Nat.mul_comm (n+1) m, pow_mul, pow_succ]
        ring

end DSS
