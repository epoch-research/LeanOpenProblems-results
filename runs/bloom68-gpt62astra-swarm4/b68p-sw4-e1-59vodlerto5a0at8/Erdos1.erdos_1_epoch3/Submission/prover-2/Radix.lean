import Submission.RadixTransfer

/-! # Binary packing of short-relation-free integer rows

For each coordinate `i`, use its absolute value times the `k` binary place values.
Two subsets with equal sums give a short integer relation by subtracting their
binary codes coordinate by coordinate. Short-freeness forces each code to agree,
and binary uniqueness then recovers the entire subset, including its labels.
-/

open Finset ErdosRadixTransfer

namespace ErdosRadix

variable {n k : ℕ}

private def label (a : Fin n → ℤ) (p : Fin n × Fin k) : ℕ :=
  (a p.1).natAbs * 2 ^ (p.2 : ℕ)

private def places (s : Finset (Fin n × Fin k)) (i : Fin n) : Finset ℕ :=
  (univ.filter fun j : Fin k => (i, j) ∈ s).map Fin.valEmbedding

private def code (s : Finset (Fin n × Fin k)) (i : Fin n) : ℕ :=
  ∑ j ∈ places s i, 2 ^ j

private lemma code_lt (s : Finset (Fin n × Fin k)) (i : Fin n) : code s i < 2^k := by
  apply Nat.geomSum_lt (by decide)
  intro j hj
  obtain ⟨p, _, rfl⟩ := mem_map.mp hj
  exact p.isLt

private lemma recover {s t : Finset (Fin n × Fin k)} (h : ∀ i, code s i = code t i) : s = t := by
  ext ⟨i, j⟩
  have hp : places s i = places t i := geomSum_injective (le_refl 2) (h i)
  have hm := Finset.ext_iff.mp hp (Fin.valEmbedding j)
  simpa only [places, Finset.mem_map', mem_filter, mem_univ, true_and] using hm

private lemma sum_label (s : Finset (Fin n × Fin k)) (a : Fin n → ℤ) :
    s.sum (label a) = ∑ i, (a i).natAbs * code s i := by
  calc
    s.sum (label a) = ∑ p : Fin n × Fin k, if p ∈ s then label a p else 0 := by
      rw [sum_ite_mem, univ_inter]
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp only [code, places, sum_map, sum_filter, Finset.mul_sum, mul_ite, mul_zero]
      rfl

private lemma shortFree_abs {R : ℕ} {a : Fin n → ℤ} (h : ShortFree a R) :
    ShortFree (fun i => |a i|) R := by
  intro z hz hb i
  let y (j : Fin n) := if 0 ≤ a j then z j else -z j
  have he (j : Fin n) : a j * y j = |a j| * z j := by
    by_cases hj : 0 ≤ a j
    · simp [y, hj, abs_of_nonneg hj]
    · simp [y, hj, abs_of_neg (lt_of_not_ge hj)]
  have hy : ∀ j, |y j| < R := by
    intro j
    by_cases hj : 0 ≤ a j <;> simpa [y, hj] using hb j
  have hi := h y (by simpa only [he] using hz) hy i
  by_cases hj : 0 ≤ a i <;> simpa [y, hj] using hi

private lemma label_sum_injective {a : Fin n → ℤ} (hs : ShortFree a (2^k)) :
    Function.Injective fun s : Finset (Fin n × Fin k) => s.sum (label a) := by
  intro s t he
  change s.sum (label a) = t.sum (label a) at he
  rw [sum_label, sum_label] at he
  let z (i : Fin n) : ℤ := (code s i : ℤ) - code t i
  have hz : ∑ i, |a i| * z i = 0 := by
    have he' := congrArg ((↑) : ℕ → ℤ) he
    simpa only [Nat.cast_sum, Nat.cast_mul, Int.natCast_natAbs, z, mul_sub,
      Finset.sum_sub_distrib, sub_eq_zero] using he'
  have hb (i : Fin n) : |z i| < (2^k : ℕ) := by
    have h₁ : (code s i : ℤ) < (2^k : ℕ) := by exact_mod_cast code_lt s i
    have h₂ : (code t i : ℤ) < (2^k : ℕ) := by exact_mod_cast code_lt t i
    change |(code s i : ℤ) - (code t i : ℤ)| < ((2^k : ℕ) : ℤ)
    rw [abs_lt]
    omega
  apply recover
  intro i
  exact_mod_cast (sub_eq_zero.mp (shortFree_abs hs z hz hb i))

/-- The labels are distinct *as elements* and have distinct subset sums. -/
theorem pack_short_row {H : ℕ} {a : Fin n → ℤ} (ha : ∀ i, a i ≠ 0 ∧ (a i).natAbs ≤ H)
    (hs : ShortFree a (2^k)) :
    ∃ A : Finset ℕ, A.card = n * k ∧ A ⊆ Icc 1 (H * 2^k) ∧
      (fun (⟨S, _⟩ : A.powerset) => S.sum id).Injective := by
  have hsum := label_sum_injective hs
  have hlabel : Function.Injective (label (k := k) a) := by
    intro p q he
    apply Finset.singleton_injective
    apply hsum (a₁ := {p}) (a₂ := {q})
    simpa using he
  let e : Fin n × Fin k ↪ ℕ := ⟨label a, hlabel⟩
  let A := univ.map e
  refine ⟨A, by simp [A], ?_, ?_⟩
  · intro x hx
    obtain ⟨p, _, rfl⟩ := mem_map.mp hx
    change (a p.1).natAbs * 2 ^ (p.2 : ℕ) ∈ Icc 1 (H * 2^k)
    exact mem_Icc.mpr ⟨Nat.mul_pos (Int.natAbs_pos.mpr (ha _).1) (by positivity),
      Nat.mul_le_mul (ha _).2 (Nat.pow_le_pow_right (by decide) p.2.isLt.le)⟩
  · rintro ⟨s, hsA⟩ ⟨t, htA⟩ he
    obtain ⟨u, _, rfl⟩ := subset_map_iff.mp (mem_powerset.mp hsA)
    obtain ⟨v, _, rfl⟩ := subset_map_iff.mp (mem_powerset.mp htA)
    apply Subtype.ext
    apply congrArg (Finset.map e)
    apply hsum
    change (u.map e).sum id = (v.map e).sum id at he
    simpa only [sum_map, id_eq, e, Function.Embedding.coeFn_mk] using he

/-- A uniform lower bound would be contradicted by packing a sufficiently small short row. -/
theorem no_bound_of_short_rows
    (hrows : ∀ C > (0 : ℝ), ∃ (d k H : ℕ) (a : Fin (d+1) → ℤ),
      H ≠ 0 ∧ (∀ i, a i ≠ 0 ∧ (a i).natAbs ≤ H) ∧ ShortFree a (2^k) ∧
      (H : ℝ) ≤ C * (2^k)^d) :
    ¬ (∃ C > (0 : ℝ), ∀ (N : ℕ) (A : Finset ℕ) (_ : A ⊆ Icc 1 N ∧
      (fun (⟨S, _⟩ : A.powerset) => S.sum id).Injective), N ≠ 0 → C * 2 ^ A.card < N) := by
  rintro ⟨C, hC, hlower⟩
  obtain ⟨d, k, H, a, hH, ha, hs, hh⟩ := hrows C hC
  obtain ⟨A, hcard, hA⟩ := pack_short_row ha hs
  have hlt := hlower (H * 2^k) A hA (mul_ne_zero hH (by positivity))
  have hle : ((H * 2^k : ℕ) : ℝ) ≤ C * 2^A.card := by
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, hcard]
    calc (H : ℝ) * 2^k ≤ (C * (2^k)^d) * 2^k := mul_le_mul_of_nonneg_right hh (by positivity)
         _ = _ := by rw [mul_assoc, ← pow_succ, ← pow_mul, Nat.mul_comm k (d+1)]
  exact hlt.not_ge hle

/-- Arbitrarily small admissible full-rank rational templates refute the proposed
uniform lower bound for sum-distinct subsets of positive integers. -/
theorem disproofFromTemplates
    (htemplates : ∀ C > (0 : ℝ), ∃ (d : ℕ) (A : Matrix (Fin (d+1)) (Fin d) ℚ) (η : ℝ),
      A.rank = d ∧ Admissible A ∧ MinorBound A η ∧ η < C) :
    ¬ (∃ C > (0 : ℝ), ∀ (N : ℕ) (A : Finset ℕ) (_ : A ⊆ Finset.Icc 1 N ∧
      (fun (⟨S, _⟩ : A.powerset) => S.sum id).Injective), N ≠ 0 → C * 2 ^ A.card < N) :=
  no_bound_of_short_rows (short_rows_of_small_templates htemplates)

#print axioms disproofFromTemplates

end ErdosRadix
