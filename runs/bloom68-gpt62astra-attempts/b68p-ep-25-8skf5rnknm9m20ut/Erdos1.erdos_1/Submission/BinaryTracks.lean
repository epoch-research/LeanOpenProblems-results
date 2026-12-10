import Submission.LatticeDefs

/-! Binary tracks turn a row with no short relations into distinct subset sums. -/

namespace Erdos1.Construction

open Finset

variable {m k : ℕ}

/-- The binary number whose set bits are indexed by `s`. -/
private def binaryCode (s : Finset (Fin k)) : ℕ :=
  ∑ j ∈ s.map Fin.valEmbedding, 2 ^ j

private theorem binaryCode_lt (s : Finset (Fin k)) : binaryCode s < 2 ^ k := by
  apply Nat.geomSum_lt (le_refl 2)
  intro j hj
  obtain ⟨t, _, rfl⟩ := mem_map.mp hj
  exact t.isLt

private theorem binaryCode_injective : Function.Injective (binaryCode (k := k)) :=
  (Finset.geomSum_injective (le_refl 2)).comp (Finset.map_injective Fin.valEmbedding)

private def rowBits (s : Finset (Fin m × Fin k)) (i : Fin m) : Finset (Fin k) :=
  univ.filter fun j => (i, j) ∈ s

private def track (a : Fin m → ℤ) (p : Fin m × Fin k) : ℕ :=
  2 ^ p.2.val * (a p.1).natAbs

/-- Group the selected labels by their row; each coefficient is a binary number. -/
private theorem sum_tracks (a : Fin m → ℤ) (s : Finset (Fin m × Fin k)) :
    s.sum (track a) = ∑ i, binaryCode (rowBits s i) * (a i).natAbs := by
  calc
    _ = ∑ p : Fin m × Fin k, if p ∈ s then track a p else 0 := by
      rw [← Finset.sum_filter]
      simp
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp [binaryCode, rowBits, Finset.sum_mul, Finset.sum_filter, ite_mul, track]

private theorem coord_ne_zero {a : Fin m → ℤ} (hk : 0 < k) (hfree : ShortFree a k)
    (i : Fin m) : a i ≠ 0 := by
  intro hi
  have h := hfree (fun j => if j = i then 1 else 0) (by
    intro j
    by_cases hj : j = i
    · simpa [hj] using one_lt_pow₀ (by decide : (1 : ℤ) < 2) hk.ne'
    · simp [hj, pow_pos]) (by simpa [ite_mul] using hi)
  simpa using congrFun h i

/-- Move coordinate signs into the coefficients of a putative short relation. -/
private theorem natAbs_shortFree {a : Fin m → ℤ} (hfree : ShortFree a k)
    (ha : ∀ i, a i ≠ 0) : ShortFree (fun i => ((a i).natAbs : ℤ)) k := by
  intro z hz hsum
  have h := hfree (fun i => z i * (a i).sign) (fun i => by
    simpa [abs_mul, Int.abs_sign_of_ne_zero (ha i)] using hz i) (by
    simpa only [mul_assoc, Int.sign_mul_self_eq_natAbs] using hsum)
  funext i
  simpa [mul_eq_zero, ha i] using congrFun h i

private theorem sum_tracks_injective {a : Fin m → ℤ} (hfree : ShortFree a k)
    (ha : ∀ i, a i ≠ 0) : Function.Injective (fun s : Finset (Fin m × Fin k) => s.sum (track a)) := by
  intro s t hst
  let u := fun i => binaryCode (rowBits s i)
  let v := fun i => binaryCode (rowBits t i)
  have hnat : ∑ i, u i * (a i).natAbs = ∑ i, v i * (a i).natAbs := by
    simpa only [sum_tracks, u, v] using hst
  have hint : ∑ i, (u i : ℤ) * (a i).natAbs = ∑ i, (v i : ℤ) * (a i).natAbs := by
    exact_mod_cast hnat
  have h := natAbs_shortFree hfree ha (fun i => (u i : ℤ) - (v i : ℤ)) (by
    intro i
    have hu : (u i : ℤ) < (2 : ℤ)^k := by exact_mod_cast binaryCode_lt (rowBits s i)
    have hv : (v i : ℤ) < (2 : ℤ)^k := by exact_mod_cast binaryCode_lt (rowBits t i)
    rw [abs_lt]
    omega) (by simpa only [sub_mul, sum_sub_distrib, sub_eq_zero] using hint)
  ext ⟨i, j⟩
  have huv : u i = v i := by simpa [sub_eq_zero] using congrFun h i
  simpa [rowBits] using (Finset.ext_iff.mp (binaryCode_injective huv) j)

/-- The `k` binary tracks on each coordinate of a short-relation-free row form a
sum-distinct set. Take its actual maximum as the endpoint of the interval. -/
theorem binary_tracks {m k : ℕ} (hm : 0 < m) (hk : 0 < k) (a : Fin m → ℤ)
    (hfree : ShortFree a k) (L : ℝ) (hL : ∀ i, |(a i : ℝ)| < L) :
    ∃ N : ℕ, ∃ A : Finset ℕ, N ≠ 0 ∧ A ⊆ Finset.Icc 1 N ∧
      (fun (⟨S, _⟩ : A.powerset) => S.sum id).Injective ∧ A.card = m * k ∧
      (N : ℝ) < (2 : ℝ)^k * L := by
  classical
  have ha := coord_ne_zero hk hfree
  have hsum := sum_tracks_injective hfree ha
  let e : (Fin m × Fin k) ↪ ℕ := ⟨track a, fun _ _ h =>
    Finset.singleton_injective (hsum (by simpa using h))⟩
  let A := univ.map e
  have hcard : A.card = m * k := by simp [A]
  have hA : A.Nonempty := card_pos.mp (by rw [hcard]; exact Nat.mul_pos hm hk)
  have hpos {x : ℕ} (hx : x ∈ A) : 0 < x := by
    obtain ⟨p, _, rfl⟩ := mem_map.mp hx
    change 0 < 2 ^ p.2.val * (a p.1).natAbs
    exact mul_pos (by positivity) (Int.natAbs_pos.mpr (ha p.1))
  have hmax := A.max'_mem hA
  refine ⟨A.max' hA, A, (hpos hmax).ne', ?_, ?_, hcard, ?_⟩
  · intro x hx
    exact mem_Icc.mpr ⟨hpos hx, A.le_max' x hx⟩
  · rintro ⟨s, hs⟩ ⟨t, ht⟩ hst
    obtain ⟨u, _, rfl⟩ := subset_map_iff.mp (mem_powerset.mp hs)
    obtain ⟨v, _, rfl⟩ := subset_map_iff.mp (mem_powerset.mp ht)
    change (u.map e).sum id = (v.map e).sum id at hst
    rw [Finset.sum_map, Finset.sum_map] at hst
    exact Subtype.ext (congrArg (Finset.map e) (hsum hst))
  · obtain ⟨p, _, hp⟩ := mem_map.mp hmax
    rw [← hp]
    change ((2 ^ p.2.val * (a p.1).natAbs : ℕ) : ℝ) < (2 : ℝ)^k * L
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_natAbs, Int.cast_abs]
    calc
      _ ≤ (2 : ℝ)^k * |(a p.1 : ℝ)| := mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num) p.2.isLt.le) (abs_nonneg _)
      _ < _ := mul_lt_mul_of_pos_left (hL p.1) (by positivity)

end Erdos1.Construction
