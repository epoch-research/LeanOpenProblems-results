import Submission.Framework

namespace HeightConstruction

open Finset

/-- Read a set of digit positions as an unsigned binary number. -/
private def binaryValue {r : ℕ} (s : Finset (Fin r)) : ℕ :=
  ∑ k ∈ s.map Fin.valEmbedding, 2 ^ k

private theorem binaryValue_lt {r : ℕ} (s : Finset (Fin r)) : binaryValue s < 2 ^ r := by
  apply Nat.geomSum_lt le_rfl
  intro k hk
  obtain ⟨j, _, rfl⟩ := mem_map.mp hk
  exact j.isLt

private theorem binaryValue_injective (r : ℕ) : Function.Injective (binaryValue (r := r)) :=
  (geomSum_injective (n := 2) le_rfl).comp (map_injective Fin.valEmbedding)

private def digitRow {n r : ℕ} (s : Finset (Fin n × Fin r)) (i : Fin n) : Finset (Fin r) :=
  univ.filter fun j => (i, j) ∈ s

private def dyadicWeight {n r : ℕ} (w : Fin n → ℤ) (p : Fin n × Fin r) : ℕ :=
  (w p.1).natAbs * 2 ^ (p.2 : ℕ)

private theorem sum_dyadicWeight {n r : ℕ} (w : Fin n → ℤ) (s : Finset (Fin n × Fin r)) :
    s.sum (dyadicWeight w) = ∑ i, binaryValue (digitRow s i) * (w i).natAbs := by
  rw [← sum_ite_mem_eq s (dyadicWeight w), Fintype.sum_prod_type]
  simp [dyadicWeight, binaryValue, digitRow, sum_filter, mul_comm, mul_sum, mul_ite]

/-- The signs of the lift weights can be moved onto the row differences. Thus the
kernel condition distinguishes all vectors of unsigned row values below `2^r`. -/
private theorem eq_of_row_sums_eq {n r : ℕ} {w : Fin n → ℤ}
    (hk : ∀ x : Fin n → ℤ, (∀ i, |x i| < (2 : ℤ)^r) → (∑ i, x i * w i) = 0 → x = 0)
    {a b : Fin n → ℕ} (ha : ∀ i, a i < 2^r) (hb : ∀ i, b i < 2^r)
    (he : (∑ i, a i * (w i).natAbs) = ∑ i, b i * (w i).natAbs) : a = b := by
  let d (i : Fin n) : ℤ := (a i : ℤ) - b i
  let x (i : Fin n) : ℤ := if 0 ≤ w i then d i else -d i
  have hbound (i : Fin n) : |x i| < (2 : ℤ)^r := by
    have hai : (a i : ℤ) < (2 : ℤ)^r := by exact_mod_cast ha i
    have hbi : (b i : ℤ) < (2 : ℤ)^r := by exact_mod_cast hb i
    have hd : |d i| < (2 : ℤ)^r := by rw [abs_lt]; dsimp [d]; omega
    by_cases hi : 0 ≤ w i <;> simpa [x, hi] using hd
  have hmul (i : Fin n) : x i * w i = d i * |w i| := by
    by_cases hi : 0 ≤ w i
    · simp [x, hi, abs_of_nonneg hi]
    · simp [x, hi, abs_of_neg (lt_of_not_ge hi)]
  have hx : x = 0 := hk x hbound (by
    simp_rw [hmul, d, sub_mul]
    rw [sum_sub_distrib, sub_eq_zero]
    simpa only [Nat.cast_sum, Nat.cast_mul, Int.natCast_natAbs] using congrArg (Nat.cast : ℕ → ℤ) he)
  funext i
  have hi : x i = 0 := congrFun hx i
  have hd : d i = 0 := by by_cases hw : 0 ≤ w i <;> simpa [x, hw] using hi
  exact Int.ofNat_inj.mp (sub_eq_zero.mp hd)

private theorem indexed_sums_injective {n r : ℕ} (w : Fin n → ℤ)
    (hk : ∀ x : Fin n → ℤ, (∀ i, |x i| < (2 : ℤ)^r) → (∑ i, x i * w i) = 0 → x = 0) :
    Function.Injective (fun s : Finset (Fin n × Fin r) => s.sum (dyadicWeight w)) := by
  intro s t hst
  change s.sum (dyadicWeight w) = t.sum (dyadicWeight w) at hst
  rw [sum_dyadicWeight, sum_dyadicWeight] at hst
  have hrows := eq_of_row_sums_eq hk (fun i => binaryValue_lt (digitRow s i))
    (fun i => binaryValue_lt (digitRow t i)) hst
  ext ⟨i, j⟩
  have he := binaryValue_injective r (congrFun hrows i)
  simpa [digitRow] using Finset.ext_iff.mp he j

/-- The binary multiples of the absolute lift weights form a sum-distinct set. -/
theorem set_of_lift {m q : ℕ} (hq : 0 < q) (h : HasLift m q) :
    ∃ (N : ℕ) (A : Finset ℕ), N ≠ 0 ∧ A ⊆ Finset.Icc 1 N ∧
      (fun (⟨S, _⟩ : A.powerset) => S.sum id).Injective ∧
      (N : ℝ) * 2^m ≤ 2 * (q : ℝ) * 2^A.card := by
  classical
  obtain ⟨r, hr, w, hw, hk⟩ := h
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  let f := dyadicWeight (r := k+1) w
  have hsum : Function.Injective (fun s : Finset (Fin (m+1) × Fin (k+1)) => s.sum f) :=
    indexed_sums_injective w hk
  -- Compare singletons with each other and with the empty set.
  have hf : Function.Injective f := by
    intro p p' he
    apply singleton_inj.mp
    exact hsum (by simpa using he)
  have hpos (p : Fin (m+1) × Fin (k+1)) : 0 < f p := by
    refine Nat.pos_of_ne_zero fun hz => singleton_ne_empty p (hsum ?_)
    simpa using hz
  let e : Fin (m+1) × Fin (k+1) ↪ ℕ := ⟨f, hf⟩
  let A := univ.map e
  let N := 4 * q * 2^(k*(m+1))
  refine ⟨N, A, by dsimp [N]; positivity, ?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨⟨i, j⟩, _, rfl⟩ := mem_map.mp ha
    refine mem_Icc.mpr ⟨hpos _, ?_⟩
    change (w i).natAbs * 2^(j : ℕ) ≤ 4 * q * 2^(k*(m+1))
    calc
      _ ≤ (4 * q * 2^(k*m)) * 2^k := Nat.mul_le_mul (by simpa using hw i)
        (Nat.pow_le_pow_right (by decide) (Nat.lt_succ_iff.mp j.isLt))
      _ = _ := by simp [Nat.mul_succ, pow_add, mul_assoc]
  · rintro ⟨s, hs⟩ ⟨t, ht⟩ he
    obtain ⟨u, _, rfl⟩ := subset_map_iff.mp (mem_powerset.mp hs)
    obtain ⟨v, _, rfl⟩ := subset_map_iff.mp (mem_powerset.mp ht)
    apply Subtype.ext
    apply congrArg (Finset.map e)
    apply hsum
    simpa [e] using he
  · have hcard : A.card = (m+1)*(k+1) := by simp [A]
    have hexp : (m+1)*(k+1) = k*(m+1) + m + 1 := by ring
    apply le_of_eq
    simp only [N, hcard, hexp, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, pow_add, pow_one]
    ring

end HeightConstruction
