import Submission.PackingDefs

/-!
# From a digit-free row to distinct subset sums

A subset of the indexed weights selects a set of binary places at each
coordinate. Its digit there is strictly less than `2 ^ k`, and the digit
determines all the selected places.
-/

namespace E1

private def binaryValue {k : ℕ} (s : Finset (Fin k)) : ℕ :=
  ∑ j ∈ s.map Fin.valEmbedding, 2 ^ j

private theorem binaryValue_lt {k : ℕ} (s : Finset (Fin k)) : binaryValue s < 2 ^ k := by
  apply Nat.geomSum_lt (le_refl 2)
  intro j hj
  obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hj
  exact u.isLt

private theorem binaryValue_injective {k : ℕ} : Function.Injective (@binaryValue k) :=
  (Finset.geomSum_injective (le_refl 2)).comp (Finset.map_injective Fin.valEmbedding)

private def digitRow {ι : Type*} [DecidableEq ι] {k : ℕ} (S : Finset (ι × Fin k)) (i : ι) :
    Finset (Fin k) := Finset.univ.filter fun j => (i, j) ∈ S

private def digitWeight {ι : Type*} {k : ℕ} (a : ι → ℤ) (p : ι × Fin k) : ℕ :=
  2 ^ (p.2 : ℕ) * (a p.1).natAbs

private theorem sum_digitWeight {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}
    (a : ι → ℤ) (S : Finset (ι × Fin k)) :
    S.sum (digitWeight a) = ∑ i, binaryValue (digitRow S i) * (a i).natAbs := by
  calc
    _ = ∑ p, if p ∈ S then digitWeight a p else 0 := by
      rw [Finset.sum_ite_mem, Finset.univ_inter]
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp [binaryValue, digitRow, digitWeight, Finset.sum_mul, Finset.sum_filter]

/-- Restore the coordinate signs to the difference of two bounded digit vectors. -/
private theorem digits_eq {ι : Type*} [Fintype ι] {k : ℕ} {a : ι → ℤ} (hfree : DigitFree k a)
    {u v : ι → ℕ} (hu : ∀ i, u i < 2 ^ k) (hv : ∀ i, v i < 2 ^ k)
    (h : (∑ i, u i * (a i).natAbs) = ∑ i, v i * (a i).natAbs) : u = v := by
  let d (i : ι) : ℤ := (u i : ℤ) - (v i : ℤ)
  let y (i : ι) : ℤ := if 0 ≤ a i then d i else -d i
  have hd (i : ι) : |d i| < (2 : ℤ) ^ k := by
    have hu' : (u i : ℤ) < (2 : ℤ) ^ k := by exact_mod_cast hu i
    have hv' : (v i : ℤ) < (2 : ℤ) ^ k := by exact_mod_cast hv i
    rw [abs_lt]
    dsimp only [d]
    omega
  have hterm (i : ι) : a i * y i = d i * ((a i).natAbs : ℤ) := by
    rw [Int.natCast_natAbs]
    by_cases hi : 0 ≤ a i
    · simp [y, hi, abs_of_nonneg hi, mul_comm]
    · simp [y, hi, abs_of_neg (lt_of_not_ge hi), mul_comm]
  have hy : y = 0 := hfree y (fun i => by
    by_cases hi : 0 ≤ a i <;> simpa [y, hi] using hd i) (by
    simp only [hterm, d, sub_mul, Finset.sum_sub_distrib, sub_eq_zero]
    exact_mod_cast h)
  funext i
  have hz : d i = 0 := by
    by_cases hi : 0 ≤ a i <;> simpa [y, hi] using congrFun hy i
  exact_mod_cast sub_eq_zero.mp hz

private theorem indexed_sum_injective {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}
    {a : ι → ℤ} (hfree : DigitFree k a) :
    Function.Injective (fun S : Finset (ι × Fin k) => S.sum (digitWeight a)) := by
  intro S T heq
  have hd := digits_eq hfree (fun i => binaryValue_lt (digitRow S i))
    (fun i => binaryValue_lt (digitRow T i)) (by simpa only [sum_digitWeight] using heq)
  apply Finset.ext
  rintro ⟨i, j⟩
  have hr := binaryValue_injective (congrFun hd i)
  simpa [digitRow] using Finset.ext_iff.mp hr j

/-- The binary places of a digit-free row give positive, distinct integer weights
with distinct subset sums and the required bound on their maximum. -/
theorem digitWitness {n k : ℕ} (hk : 0 < k) (a : Fin (n + 1) → ℤ) (hfree : DigitFree k a)
    (c : ℚ) (hc : 0 < c) (hb : ∀ i, |(a i : ℚ)| < c * ((2 : ℚ) ^ k) ^ n) : Witness c := by
  classical
  let w : Fin (n + 1) × Fin k → ℕ := digitWeight a
  have hinj : Function.Injective (fun S : Finset (Fin (n + 1) × Fin k) => S.sum w) :=
    indexed_sum_injective hfree
  have hw : Function.Injective w := by
    intro p q hpq
    apply Finset.singleton_inj.mp
    apply hinj
    simpa only [Finset.sum_singleton] using hpq
  have hwpos (p) : 0 < w p := by
    apply Nat.pos_of_ne_zero
    intro hp
    apply Finset.singleton_ne_empty p
    apply hinj
    simpa only [Finset.sum_singleton, Finset.sum_empty] using hp
  let A := Finset.univ.image w
  have hcard : A.card = (n + 1) * k := by
    simp [A, Finset.card_image_of_injective _ hw, Fintype.card_prod]
  have hA : A.Nonempty :=
    ⟨w (0, ⟨0, hk⟩), Finset.mem_image_of_mem w (Finset.mem_univ _)⟩
  have hpos (x) (hx : x ∈ A) : 0 < x := by
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hx
    exact hwpos p
  let N := A.max' hA
  have hN : N ∈ A := Finset.max'_mem _ _
  refine ⟨N, A, ?_, ?_, (hpos _ hN).ne', ?_⟩
  · intro x hx
    exact Finset.mem_Icc.mpr ⟨hpos x hx, A.le_max' x hx⟩
  · rintro ⟨S, hS⟩ ⟨T, hT⟩ heq
    apply Subtype.ext
    obtain ⟨s, rfl⟩ := Finset.subset_univ_image_iff.mp (Finset.mem_powerset.mp hS)
    obtain ⟨t, rfl⟩ := Finset.subset_univ_image_iff.mp (Finset.mem_powerset.mp hT)
    change (s.image w).sum id = (t.image w).sum id at heq
    have hst : s = t := hinj (by simpa only [Finset.sum_image hw.injOn, id_eq] using heq)
    exact congrArg (Finset.image w) hst
  · obtain ⟨⟨i, j⟩, _, he⟩ := Finset.mem_image.mp hN
    rw [← he, hcard]
    calc
      (w (i, j) : ℚ) = (2 : ℚ) ^ (j : ℕ) * |(a i : ℚ)| := by
        simp [w, digitWeight, Int.cast_abs]
      _ ≤ (2 : ℚ) ^ k * (c * ((2 : ℚ) ^ k) ^ n) :=
        mul_le_mul_of_nonneg (pow_le_pow_right₀ (by norm_num) j.isLt.le) (hb i).le
          (by positivity) (mul_nonneg hc.le (by positivity))
      _ = c * (2 : ℚ) ^ ((n + 1) * k) := by
        rw [Nat.mul_comm (n + 1) k, pow_mul, pow_succ]
        ring

end E1
