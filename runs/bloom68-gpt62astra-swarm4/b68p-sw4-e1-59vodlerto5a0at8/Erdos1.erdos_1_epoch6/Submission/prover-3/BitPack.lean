import FormalConjecturesUtil

/-!
# Packing binary digits along an integer normal vector

If the open box of radius `2 ^ k` contains no nonzero integer relation for `w`,
the weights `2 ^ j * (w i).natAbs` for `j < k` have distinct subset sums.
-/

namespace DSSCounter

/-- Encode a set of bit positions by a natural number. -/
private def bitCode {k : ℕ} (s : Finset (Fin k)) : ℕ :=
  ∑ j ∈ s, 2 ^ (j : ℕ)

private theorem bitCode_lt {k : ℕ} (s : Finset (Fin k)) : bitCode s < 2 ^ k := by
  have hb : ∀ v ∈ s.map Fin.valEmbedding, v < k := by
    intro v hv
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hv
    exact j.isLt
  simpa [bitCode] using Nat.geomSum_lt (m := 2) (by decide) hb

private theorem bitCode_injective {k : ℕ} : Function.Injective (@bitCode k) := by
  intro s t h
  apply Finset.map_injective Fin.valEmbedding
  apply Finset.geomSum_injective (n := 2) (by decide)
  simpa only [Finset.sum_map, Fin.valEmbedding_apply, bitCode] using h

/-- The bit positions selected in row `i`. -/
private def bitRow {n k : ℕ} (s : Finset (Fin n × Fin k)) (i : Fin n) : Finset (Fin k) :=
  Finset.univ.filter fun j => (i, j) ∈ s

private def bitWeight {n k : ℕ} (w : Fin n → ℤ) (p : Fin n × Fin k) : ℕ :=
  2 ^ (p.2 : ℕ) * (w p.1).natAbs

private theorem sum_bitWeight {n k : ℕ} (w : Fin n → ℤ) (s : Finset (Fin n × Fin k)) :
    s.sum (bitWeight w) = ∑ i, bitCode (bitRow s i) * (w i).natAbs := by
  calc
    s.sum (bitWeight w) = ∑ p, if p ∈ s then bitWeight w p else 0 := by
      rw [Finset.sum_ite_mem, Finset.univ_inter]
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp only [bitCode, bitRow, Finset.sum_mul, Finset.sum_filter, bitWeight, ite_mul, zero_mul]

/-- Row digits are determined by the total: fold the signs of the normal into the
coordinate differences, then apply the bounded-kernel hypothesis. -/
private theorem digits_eq_of_dot_eq {n k : ℕ} (w : Fin n → ℤ)
    (H : ∀ z : Fin n → ℤ, (∀ i, |z i| < (2 : ℤ) ^ k) → ∑ i, z i * w i = 0 → z = 0)
    (a b : Fin n → ℕ) (ha : ∀ i, a i < 2 ^ k) (hb : ∀ i, b i < 2 ^ k)
    (he : ∑ i, a i * (w i).natAbs = ∑ i, b i * (w i).natAbs) : a = b := by
  let z (i : Fin n) : ℤ := if 0 ≤ w i then (a i : ℤ) - b i else (b i : ℤ) - a i
  have he' : ∑ i, (a i : ℤ) * |w i| = ∑ i, (b i : ℤ) * |w i| := by
    simpa only [Nat.cast_sum, Nat.cast_mul, Int.natCast_natAbs] using
      congrArg (fun m : ℕ => (m : ℤ)) he
  have hz : z = 0 := by
    apply H
    · intro i
      have ha' : (a i : ℤ) < (2 : ℤ) ^ k := by exact_mod_cast ha i
      have hb' : (b i : ℤ) < (2 : ℤ) ^ k := by exact_mod_cast hb i
      rw [abs_lt]
      dsimp [z]
      split <;> omega
    · have hprod (i) : z i * w i = (a i : ℤ) * |w i| - (b i : ℤ) * |w i| := by
        by_cases hi : 0 ≤ w i
        · simp [z, hi, abs_of_nonneg hi, sub_mul]
        · simp [z, hi, abs_of_neg (lt_of_not_ge hi), sub_mul]
          ring
      simp_rw [hprod]
      rw [Finset.sum_sub_distrib, he', sub_self]
  funext i
  have hi := congrFun hz i
  dsimp [z] at hi
  split at hi <;> omega

private theorem sum_bitWeight_injective {n k : ℕ} (w : Fin n → ℤ)
    (H : ∀ z : Fin n → ℤ, (∀ i, |z i| < (2 : ℤ) ^ k) → ∑ i, z i * w i = 0 → z = 0) :
    Function.Injective (fun s : Finset (Fin n × Fin k) => s.sum (bitWeight w)) := by
  intro s t he
  have h := digits_eq_of_dot_eq w H (fun i => bitCode (bitRow s i))
    (fun i => bitCode (bitRow t i)) (fun _ => bitCode_lt _) (fun _ => bitCode_lt _)
    (by simpa only [sum_bitWeight] using he)
  ext ⟨i, j⟩
  have hrow := bitCode_injective (congrFun h i)
  simpa only [bitRow, Finset.mem_filter, Finset.mem_univ, true_and] using
    (Finset.ext_iff.mp hrow j)

/-- The set of individual bit weights has the prescribed cardinality, lies in the
stated interval, and has pairwise distinct subset sums. -/
theorem exists_bitPack (d k : ℕ) (hk : 0 < k) (w : Fin (d + 1) → ℤ)
    (H : ∀ z : Fin (d + 1) → ℤ, (∀ i, |z i| < (2 : ℤ) ^ k) → ∑ i, z i * w i = 0 → z = 0)
    (W : ℤ) (hW : ∀ i, |w i| ≤ W) :
    ∃ A : Finset ℕ, A.card = (d + 1) * k ∧ A ⊆ Finset.Icc 1 (W.toNat * 2 ^ k) ∧
      (fun (⟨S, _⟩ : A.powerset) => S.sum id).Injective := by
  let f : Fin (d + 1) × Fin k → ℕ := bitWeight w
  have hsum : Function.Injective (fun s : Finset (Fin (d + 1) × Fin k) => s.sum f) :=
    sum_bitWeight_injective w H
  have hf : Function.Injective f := by
    intro p q h
    exact Finset.singleton_inj.mp (hsum (a₁ := {p}) (a₂ := {q}) (by simpa using h))
  have hpos (i : Fin (d + 1)) : 0 < (w i).natAbs := by
    by_contra! hi
    have hz : (w i).natAbs = 0 := Nat.eq_zero_of_le_zero hi
    let p : Fin (d + 1) × Fin k := (i, ⟨0, hk⟩)
    have hempty : ({p} : Finset _) = ∅ := hsum (by simp [p, f, bitWeight, hz])
    simp at hempty
  refine ⟨Finset.univ.image f, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hf]
    simp
  · intro a ha
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp ha
    apply Finset.mem_Icc.mpr
    refine ⟨Nat.mul_pos (pow_pos (by decide : 0 < (2 : ℕ)) _) (hpos p.1), ?_⟩
    have habs : (w p.1).natAbs ≤ W.toNat := by
      simpa only [← Int.natCast_natAbs, Int.toNat_natCast] using Int.toNat_le_toNat (hW p.1)
    calc
      f p ≤ 2 ^ k * W.toNat :=
        Nat.mul_le_mul (pow_le_pow_right₀ (by decide : 1 ≤ (2 : ℕ)) p.2.isLt.le) habs
      _ = _ := Nat.mul_comm _ _
  · rintro ⟨S, hS⟩ ⟨T, hT⟩ he
    change S.sum id = T.sum id at he
    apply Subtype.ext
    change S = T
    obtain ⟨s, rfl⟩ := Finset.subset_univ_image_iff.mp (Finset.mem_powerset.mp hS)
    obtain ⟨t, rfl⟩ := Finset.subset_univ_image_iff.mp (Finset.mem_powerset.mp hT)
    simp only [Finset.sum_image hf.injOn, id_eq] at he
    exact congrArg (Finset.image f) (hsum he)

/-- Normals with arbitrarily small `W / 2 ^ (d * k)` contradict a uniform
positive exponential lower bound for the maximum of sum-distinct sets. -/
theorem disproof_of_bitPack_bounds
    (h : ∀ ε > (0 : ℝ), ∃ (d k : ℕ) (w : Fin (d + 1) → ℤ) (W : ℤ),
      0 < k ∧
      (∀ z : Fin (d + 1) → ℤ, (∀ i, |z i| < (2 : ℤ) ^ k) → ∑ i, z i * w i = 0 → z = 0) ∧
      (∀ i, |w i| ≤ W) ∧ (W : ℝ) ≤ ε * 2 ^ (d * k)) :
    ¬ (∃ C > (0 : ℝ), ∀ (N : ℕ) (A : Finset ℕ)
      (_ : A ⊆ Finset.Icc 1 N ∧ (fun (⟨S, _⟩ : A.powerset) => S.sum id).Injective),
      N ≠ 0 → C * 2 ^ A.card < N) := by
  rintro ⟨C, hC, hall⟩
  obtain ⟨d, k, w, W, hk, H, hW, hgain⟩ := h C hC
  obtain ⟨A, hcard, hsub, hinj⟩ := exists_bitPack d k hk w H W hW
  have hN : W.toNat * 2 ^ k ≠ 0 := by
    have hcardpos : 0 < A.card := by rw [hcard]; exact Nat.mul_pos (Nat.succ_pos _) hk
    obtain ⟨a, ha⟩ := Finset.card_pos.mp hcardpos
    have ⟨h1, h2⟩ := Finset.mem_Icc.mp (hsub ha)
    exact Nat.ne_of_gt (h1.trans h2)
  have hw0 : 0 ≤ W := (abs_nonneg (w 0)).trans (hW 0)
  have hcast : (W.toNat : ℝ) = (W : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hw0
  have hbound : ((W.toNat * 2 ^ k : ℕ) : ℝ) ≤ C * 2 ^ A.card := by
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, hcast, hcard, Nat.add_mul,
      Nat.one_mul, pow_add, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hgain (by positivity)
  exact (not_lt_of_ge hbound) (hall _ A ⟨hsub, hinj⟩ hN)

/-- Natural gain version: it suffices that arbitrarily large natural multiples of
`W.toNat` fit under `2 ^ (d * k)`. -/
theorem disproof_of_bitPack_nat_gain
    (h : ∀ g : ℕ, 0 < g → ∃ (d k : ℕ) (w : Fin (d + 1) → ℤ) (W : ℤ),
      0 < k ∧
      (∀ z : Fin (d + 1) → ℤ, (∀ i, |z i| < (2 : ℤ) ^ k) → ∑ i, z i * w i = 0 → z = 0) ∧
      (∀ i, |w i| ≤ W) ∧ g * W.toNat ≤ 2 ^ (d * k)) :
    ¬ (∃ C > (0 : ℝ), ∀ (N : ℕ) (A : Finset ℕ)
      (_ : A ⊆ Finset.Icc 1 N ∧ (fun (⟨S, _⟩ : A.powerset) => S.sum id).Injective),
      N ≠ 0 → C * 2 ^ A.card < N) := by
  apply disproof_of_bitPack_bounds
  intro ε hε
  obtain ⟨g, hg⟩ := exists_nat_gt ε⁻¹
  have hgpos : 0 < g := by exact_mod_cast (inv_pos.mpr hε).trans hg
  obtain ⟨d, k, w, W, hk, H, hW, hgain⟩ := h g hgpos
  refine ⟨d, k, w, W, hk, H, hW, ?_⟩
  have hw0 : 0 ≤ W := (abs_nonneg (w 0)).trans (hW 0)
  have hcast : (W.toNat : ℝ) = (W : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hw0
  have hgain' : (g : ℝ) * (W.toNat : ℝ) ≤ (2 : ℝ) ^ (d * k) := by exact_mod_cast hgain
  rw [hcast] at hgain'
  have h1 : 1 ≤ ε * (g : ℝ) := by simpa [mul_comm] using (inv_le_iff_one_le_mul₀ hε).mp hg.le
  calc
    (W : ℝ) = 1 * W := (one_mul _).symm
    _ ≤ (ε * g) * W := mul_le_mul_of_nonneg_right h1 (by exact_mod_cast hw0)
    _ = ε * (g * W) := mul_assoc _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hgain' hε.le

end DSSCounter
