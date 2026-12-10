import FormalConjecturesUtil

/-!
# Binary digit weights

Turn a bounded-kernel integer weight vector into natural numbers with distinct subset sums.
-/

set_option autoImplicit false

namespace Pivot

open scoped BigOperators

/-- The natural number encoded by a subset of `l` bit positions. -/
private def bitValue {l : ℕ} (s : Finset (Fin l)) : ℕ :=
  ∑ j ∈ s, 2 ^ j.val

private theorem bitValue_lt {l : ℕ} (s : Finset (Fin l)) : bitValue s < 2 ^ l := by
  have h := Nat.geomSum_lt (m := 2) (n := l) (s := s.map Fin.valEmbedding) le_rfl (by
    intro k hk
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hk
    exact j.isLt)
  simpa [bitValue] using h

private theorem bitValue_injective {l : ℕ} : Function.Injective (@bitValue l) := by
  intro s t h
  have he : s.map Fin.valEmbedding = t.map Fin.valEmbedding :=
    Finset.geomSum_injective (n := 2) le_rfl (by simpa [bitValue] using h)
  simpa using he

private def bitRow {m l : ℕ} (s : Finset (Fin m × Fin l)) (i : Fin m) : Finset (Fin l) :=
  Finset.univ.filter (fun j => (i, j) ∈ s)

private def digitWeight {m l : ℕ} (a : Fin m → ℤ) (p : Fin m × Fin l) : ℕ :=
  (a p.1).natAbs * 2 ^ p.2.val

/-- Regroup the chosen weights according to their coefficient. -/
private theorem sum_digitWeight {m l : ℕ} (a : Fin m → ℤ) (s : Finset (Fin m × Fin l)) :
    s.sum (digitWeight a) = ∑ i, (a i).natAbs * bitValue (bitRow s i) := by
  classical
  rw [← Fintype.sum_ite_mem s (digitWeight a), Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [bitValue, Finset.mul_sum, bitRow, Finset.sum_filter]
  rfl

/-- Equality of indexed subset sums gives a bounded relation, hence equality of every row. -/
private theorem sum_digitWeight_injective {m l : ℕ} (a : Fin m → ℤ)
    (hsafe : ∀ z : Fin m → ℤ, (∀ i, |z i| < (2 : ℤ) ^ l) → (∑ i, a i * z i) = 0 → z = 0) :
    Function.Injective (fun s : Finset (Fin m × Fin l) => s.sum (digitWeight a)) := by
  classical
  intro s t h
  change s.sum (digitWeight a) = t.sum (digitWeight a) at h
  rw [sum_digitWeight, sum_digitWeight] at h
  let v (u : Finset (Fin m × Fin l)) (i : Fin m) : ℤ := bitValue (bitRow u i)
  have hnonneg (u : Finset (Fin m × Fin l)) (i : Fin m) : 0 ≤ v u i := Int.natCast_nonneg _
  have hlt (u : Finset (Fin m × Fin l)) (i : Fin m) : v u i < (2 : ℤ) ^ l := by
    dsimp [v]
    exact_mod_cast bitValue_lt (bitRow u i)
  let z (i : Fin m) : ℤ := if 0 ≤ a i then v s i - v t i else -(v s i - v t i)
  have hzlt (i : Fin m) : |z i| < (2 : ℤ) ^ l := by
    have hd : |v s i - v t i| < (2 : ℤ) ^ l := abs_lt.mpr
      ⟨by linarith [hnonneg s i, hlt t i], by linarith [hlt s i, hnonneg t i]⟩
    by_cases hi : 0 ≤ a i
    · simpa only [z, if_pos hi] using hd
    · simpa only [z, if_neg hi, abs_neg] using hd
  have hzterm (i : Fin m) : a i * z i =
      ((a i).natAbs : ℤ) * v s i - ((a i).natAbs : ℤ) * v t i := by
    rw [← Int.abs_eq_natAbs]
    by_cases hi : 0 ≤ a i
    · simp [z, hi, abs_of_nonneg hi, mul_sub]
    · simp only [z, if_neg hi, abs_of_neg (lt_of_not_ge hi)]
      ring
  have hcast : (∑ i, ((a i).natAbs : ℤ) * v s i) = ∑ i, ((a i).natAbs : ℤ) * v t i := by
    dsimp [v]
    exact_mod_cast h
  have hz : z = 0 := hsafe z hzlt (by
    simp_rw [hzterm]
    rw [Finset.sum_sub_distrib, hcast, sub_self])
  apply Finset.ext
  rintro ⟨i, j⟩
  have hzi : z i = 0 := congrFun hz i
  have hvi : v s i = v t i := by
    by_cases hi : 0 ≤ a i
    · simpa only [z, if_pos hi, sub_eq_zero] using hzi
    · simpa only [z, if_neg hi, neg_eq_zero, sub_eq_zero] using hzi
  have hrow := bitValue_injective (Int.ofNat_inj.mp hvi)
  simpa [bitRow] using Finset.ext_iff.mp hrow j

/-- Compare singleton sums with each other and with the empty sum. -/
private theorem weights_of_injective_sums {ι : Type*} (w : ι → ℕ)
    (hsum : Function.Injective (fun s : Finset ι => s.sum w)) :
    Function.Injective w ∧ ∀ i, 0 < w i := by
  constructor
  · intro i j hij
    exact Finset.singleton_injective (hsum (by simpa only [Finset.sum_singleton] using hij))
  · intro i
    apply Nat.pos_of_ne_zero
    intro h0
    exact Finset.singleton_ne_empty i (hsum (by simpa only [Finset.sum_singleton, Finset.sum_empty]
                                                using h0))

/-- A small integer weight vector with no short relation yields natural weights in a
short interval, all of whose subset sums are distinct. -/
theorem weights_counter {C : ℝ} (hC : 0 < C) {n l : ℕ} (hl : 0 < l)
    (a : Fin (n + 1) → ℤ)
    (hsafe : ∀ z : Fin (n + 1) → ℤ, (∀ i, |z i| < (2 : ℤ) ^ l) →
      (∑ i, a i * z i) = 0 → z = 0)
    (hsmall : ∀ i, |(a i : ℝ)| < C * (2 : ℝ) ^ (l * n)) :
    ∃ (N : ℕ) (A : Finset ℕ), A ⊆ Finset.Icc 1 N ∧
      (fun (⟨S, _⟩ : A.powerset) => S.sum id).Injective ∧ N ≠ 0 ∧
      ¬ C * 2 ^ A.card < N := by
  classical
  let w : Fin (n + 1) × Fin l → ℕ := digitWeight a
  have hsum : Function.Injective (fun s : Finset (Fin (n + 1) × Fin l) => s.sum w) :=
    sum_digitWeight_injective a hsafe
  obtain ⟨hw, hwpos⟩ := weights_of_injective_sums w hsum
  let A := Finset.univ.image w
  have hcard : A.card = (n + 1) * l := by
    simp [A, Finset.card_image_of_injective _ hw, Fintype.card_prod]
  have hpow : (fun (⟨S, _⟩ : A.powerset) => S.sum id).Injective := by
    rintro ⟨s, hs⟩ ⟨t, ht⟩ h
    change s.sum id = t.sum id at h
    apply Subtype.ext
    change s = t
    simp only [A, Finset.powerset_image, Finset.mem_image] at hs ht
    obtain ⟨u, _, rfl⟩ := hs
    obtain ⟨v, _, rfl⟩ := ht
    have himage (b : Finset (Fin (n + 1) × Fin l)) : (b.image w).sum id = b.sum w :=
      Finset.sum_image hw.injOn
    rw [himage, himage] at h
    exact congrArg (Finset.image w) (hsum h)
  have hpos (x : ℕ) (hx : x ∈ A) : 0 < x := by
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hx
    exact hwpos p
  have hub (x : ℕ) (hx : x ∈ A) : (x : ℝ) < C * 2 ^ A.card := by
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hx
    calc
      (w p : ℝ) = |(a p.1 : ℝ)| * 2 ^ p.2.val := by
        simp [w, digitWeight, Nat.cast_natAbs, Int.cast_abs]
      _ < C * 2 ^ (l * n) * 2 ^ p.2.val := mul_lt_mul_of_pos_right (hsmall p.1) (by positivity)
      _ ≤ C * 2 ^ (l * n) * 2 ^ l := mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (by norm_num) p.2.isLt.le) (by positivity)
      _ = C * 2 ^ A.card := by
        rw [mul_assoc, ← pow_add, hcard, show l * n + l = (n + 1) * l by ring]
  let p : Fin (n + 1) × Fin l := (0, ⟨0, hl⟩)
  have hne : A.Nonempty := ⟨w p, Finset.mem_image_of_mem _ (Finset.mem_univ p)⟩
  have hm := A.max'_mem hne
  refine ⟨A.max' hne, A, ?_, hpow, (hpos _ hm).ne', not_lt.mpr (hub _ hm).le⟩
  intro x hx
  exact Finset.mem_Icc.mpr ⟨hpos x hx, A.le_max' x hx⟩

end Pivot
