import Submission.PartialResults

set_option autoImplicit false

/-!
# A signed-pair upper bound for strong B₃ sets

This file imports only `Submission.PartialResults`, not `Submission.Spec`.
It proves the signed-sum (constant 6) fallback, not the pair-difference matching
(constant 4) bound and not the sharp constant 1 conjecture.

For a strong B₃ set `A ⊆ [1,N]`, reduced signed sums `a + b - c`, with
`c ≠ a,b` and an unordered pair `{a,b}` allowing `a = b`, are distinct and
lie outside `A`. They and `A` lie in the integer interval `[2-N,2N-1]`.
Counting gives `k * choose k 2 + k ≤ 3*N-2`, hence
`k² * (k-1) + 2*k ≤ 6*N-4`. All signed sums are in `ℤ`.
-/

namespace Erdos241Research

open Finset

/-- Uniqueness of a reduced signed sum. Strong B₃, including repeated
summands, is used on `s + {d}` and `t + {c}`. -/
lemma reduced_signed_sum_unique {A : Finset ℕ} (hA : IsBh 3 A)
    {s t : Multiset ℕ} {c d : ℕ}
    (hs : s.card = 2) (ht : t.card = 2)
    (hsm : ∀ x ∈ s, x ∈ A) (htm : ∀ x ∈ t, x ∈ A)
    (hc : c ∈ A) (hd : d ∈ A) (hcs : c ∉ s)
    (heq : (s.sum : ℤ) - (c : ℤ) = (t.sum : ℤ) - (d : ℤ)) :
    c = d ∧ s = t := by
  have hsum : (s + {d}).sum = (t + {c}).sum := by
    simp only [Multiset.sum_add, Multiset.sum_singleton]
    omega
  have hst : s + {d} = t + {c} := hA _ _
    (by simp [hs]) (by simp [ht])
    (by simpa only [Multiset.mem_add, Multiset.mem_singleton, or_imp,
      forall_and, forall_eq] using And.intro hsm hd)
    (by simpa only [Multiset.mem_add, Multiset.mem_singleton, or_imp,
      forall_and, forall_eq] using And.intro htm hc)
    hsum
  have hcmem : c ∈ s + {d} := by rw [hst]; simp
  have hcd : c = d := by simpa [hcs] using hcmem
  subst d
  exact ⟨rfl, add_right_cancel hst⟩

/-- A pivot in `A` and an unordered pair over `A` with that pivot deleted.
The pair can repeat its other element. -/
abbrev ReducedSignedPair (A : Finset ℕ) :=
  (c : A) × Sym ↥(A.erase (c : ℕ)) 2

namespace ReducedSignedPair

variable {A : Finset ℕ}

/-- The two positive summands as a multiset of natural numbers. -/
def pair (x : ReducedSignedPair A) : Multiset ℕ :=
  x.2.val.map Subtype.val

/-- Subtraction is in the integers, never truncated natural subtraction. -/
def value (x : ReducedSignedPair A) : ℤ :=
  (x.pair.sum : ℤ) - (x.1.val : ℤ)

@[simp] lemma pair_card (x : ReducedSignedPair A) : x.pair.card = 2 := by
  simp [pair]

lemma pair_mem (x : ReducedSignedPair A) {a : ℕ} (ha : a ∈ x.pair) : a ∈ A := by
  obtain ⟨b, _, rfl⟩ := Multiset.mem_map.mp ha
  exact (Finset.mem_erase.mp b.property).2

lemma pivot_notMem (x : ReducedSignedPair A) : x.1.val ∉ x.pair := by
  intro h
  obtain ⟨b, _, hb⟩ := Multiset.mem_map.mp h
  exact (Finset.mem_erase.mp b.property).1 hb

/-- The B₃ property makes reduced signed-pair values injective. -/
lemma value_injective (hA : IsBh 3 A) :
    Function.Injective (value : ReducedSignedPair A → ℤ) := by
  intro x y heq
  have h := reduced_signed_sum_unique hA (pair_card x) (pair_card y)
    (fun _ ha ↦ pair_mem x ha) (fun _ ha ↦ pair_mem y ha)
    x.1.property y.1.property (pivot_notMem x) heq
  rcases x with ⟨c, s⟩
  rcases y with ⟨d, t⟩
  have hcd : c = d := Subtype.ext h.1
  subst d
  have hst : s = t := by
    apply Subtype.ext
    exact Multiset.map_injective Subtype.val_injective h.2
  exact congrArg (Sigma.mk c) hst

/-- No reduced signed-pair value is an element of the original set. -/
lemma value_ne_mem (hA : IsBh 3 A) (x : ReducedSignedPair A)
    {a : ℕ} (ha : a ∈ A) : x.value ≠ (a : ℤ) := by
  intro heq
  have h2 : IsBh 2 A := isBh_of_le (by decide : 2 ≤ 3) hA
  have hsum : x.pair.sum = ({x.1.val, a} : Multiset ℕ).sum := by
    simp only [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton]
    dsimp [value] at heq
    omega
  have hp : x.pair = {x.1.val, a} := h2 _ _ (pair_card x) (by simp)
    (fun _ hb ↦ pair_mem x hb) (by simpa using And.intro x.1.property ha) hsum
  apply pivot_notMem x
  rw [hp]
  simp

/-- Exactly `k * choose k 2` reduced signed pairs, including repeated
positive summands. This also holds for the empty set. -/
lemma card (A : Finset ℕ) :
    Fintype.card (ReducedSignedPair A) = A.card * A.card.choose 2 := by
  classical
  have hcard (c : A) :
      Fintype.card (Sym ↥(A.erase (c : ℕ)) 2) = A.card.choose 2 := by
    rw [Sym.card_sym_eq_choose, Fintype.card_coe,
      Finset.card_erase_of_mem c.property]
    have hpos : 0 < A.card := Finset.card_pos.mpr ⟨c, c.property⟩
    congr 1
    omega
  change Fintype.card ((c : A) × Sym ↥(A.erase (c : ℕ)) 2) = _
  simp only [Fintype.card_sigma, hcard]
  simp

/-- Uniform integer interval containing all reduced signed sums. -/
lemma value_mem_interval {N : ℕ} (hAN : A ⊆ Icc 1 N)
    (x : ReducedSignedPair A) :
    x.value ∈ Icc ((2 : ℤ) - (N : ℤ)) (2 * (N : ℤ) - 1) := by
  have hlow : 2 ≤ x.pair.sum := by
    have := Multiset.card_nsmul_le_sum (s := x.pair) (a := 1)
      (fun a ha ↦ (Finset.mem_Icc.mp (hAN (pair_mem x ha))).1)
    simpa using this
  have hupp : x.pair.sum ≤ 2 * N := by
    have := Multiset.sum_le_card_nsmul x.pair N
      (fun a ha ↦ (Finset.mem_Icc.mp (hAN (pair_mem x ha))).2)
    simpa using this
  have hc := Finset.mem_Icc.mp (hAN x.1.property)
  apply Finset.mem_Icc.mpr
  dsimp [value]
  constructor <;> omega

end ReducedSignedPair

/-- Exact signed-sum packing bound. The `3*N-2` is natural subtraction;
for `N = 0` both the set and the integer interval are empty. -/
theorem signed_pair_counting_bound {N : ℕ} {A : Finset ℕ}
    (hAN : A ⊆ Icc 1 N) (hA : IsBh 3 A) :
    A.card * A.card.choose 2 + A.card ≤ 3 * N - 2 := by
  classical
  let code : ReducedSignedPair A ⊕ A → ℤ :=
    Sum.elim ReducedSignedPair.value (fun a ↦ (a.val : ℤ))
  have hinj : Function.Injective code := by
    intro x y heq
    rcases x with x | a <;> rcases y with y | b
    · exact congrArg Sum.inl (ReducedSignedPair.value_injective hA heq)
    · exact False.elim (ReducedSignedPair.value_ne_mem hA x b.property heq)
    · exact False.elim (ReducedSignedPair.value_ne_mem hA y a.property heq.symm)
    · apply congrArg Sum.inr
      apply Subtype.ext
      dsimp [code] at heq
      exact_mod_cast heq
  have hb (x : ReducedSignedPair A ⊕ A) :
      code x ∈ Icc ((2 : ℤ) - (N : ℤ)) (2 * (N : ℤ) - 1) := by
    rcases x with x | a
    · exact ReducedSignedPair.value_mem_interval hAN x
    · have ha := Finset.mem_Icc.mp (hAN a.property)
      apply Finset.mem_Icc.mpr
      dsimp [code]
      constructor <;> omega
  let enc : ReducedSignedPair A ⊕ A →
      ↥(Icc ((2 : ℤ) - (N : ℤ)) (2 * (N : ℤ) - 1)) :=
    fun x ↦ ⟨code x, hb x⟩
  have henc : Function.Injective enc := by
    intro x y h
    exact hinj (congrArg Subtype.val h)
  have h := Fintype.card_le_of_injective enc henc
  have hinterval : (Icc ((2 : ℤ) - (N : ℤ)) (2 * (N : ℤ) - 1)).card =
      3 * N - 2 := by
    rw [Int.card_Icc]
    omega
  simpa only [Fintype.card_sum, ReducedSignedPair.card,
    Fintype.card_coe, hinterval] using h

/-- Denominator-free finite cubic improvement over the elementary constant-18
bound. Natural subtractions cover `N = 0` and `A = ∅` as well. -/
theorem signed_pair_cubic_bound {N : ℕ} {A : Finset ℕ}
    (hAN : A ⊆ Icc 1 N) (hA : IsBh 3 A) :
    A.card ^ 2 * (A.card - 1) + 2 * A.card ≤ 6 * N - 4 := by
  have h := signed_pair_counting_bound hAN hA
  have hc : A.card * (A.card - 1) = 2 * A.card.choose 2 := by
    simpa [Nat.descFactorial_succ, Nat.factorial, Nat.mul_comm]
      using Nat.descFactorial_eq_factorial_mul_choose A.card 2
  have hid : A.card ^ 2 * (A.card - 1) + 2 * A.card =
      2 * (A.card * A.card.choose 2 + A.card) := by
    calc
      _ = A.card * (A.card * (A.card - 1)) + 2 * A.card := by ring
      _ = _ := by rw [hc]; ring
  rw [hid]
  omega

/-- A convenient subtraction-free consequence, valid also at `N = 0`. -/
theorem signed_pair_cubic_le {N : ℕ} {A : Finset ℕ}
    (hAN : A ⊆ Icc 1 N) (hA : IsBh 3 A) :
    A.card ^ 3 ≤ 6 * N + A.card ^ 2 := by
  have h := signed_pair_cubic_bound hAN hA
  by_cases hk : A.card = 0
  · simp [hk]
  have hk1 : 1 ≤ A.card := Nat.one_le_iff_ne_zero.mpr hk
  have hid : A.card ^ 3 = A.card ^ 2 * (A.card - 1) + A.card ^ 2 := by
    calc
      _ = A.card ^ 2 * ((A.card - 1) + 1) := by
        rw [Nat.sub_add_cancel hk1]
        ring
      _ = _ := by ring
  omega

/-- The exact signed-sum finite bound for the attained extremal function. -/
theorem f_three_signed_cubic_bound (N : ℕ) :
    (f N 3) ^ 2 * (f N 3 - 1) + 2 * f N 3 ≤ 6 * N - 4 := by
  obtain ⟨A, hAN, hA, hcard⟩ := f_attained N 3
  simpa [hcard] using signed_pair_cubic_bound hAN hA

/-- The extremal cubic is at most `6*N` plus a lower-order square. -/
theorem f_three_signed_cubic_le (N : ℕ) :
    (f N 3) ^ 3 ≤ 6 * N + (f N 3) ^ 2 := by
  obtain ⟨A, hAN, hA, hcard⟩ := f_attained N 3
  simpa [hcard] using signed_pair_cubic_le hAN hA

open Filter

/-- Uniform eventual constant-6 upper bound for every strong B₃ subset.
The bounded-cardinality case is treated separately, so no lower bound or
hypothesis that the cardinalities tend to infinity is needed. -/
theorem eventually_card_three_cubic_le_six_add {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ A : Finset ℕ,
      A ⊆ Icc 1 N → IsBh 3 A →
      (A.card : ℝ) ^ 3 ≤ (6 + ε) * (N : ℝ) := by
  let K : ℝ := (6 + ε) / ε
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop (K ^ 3))] with N hN
  intro A hAN hA
  let k : ℝ := A.card
  have hk : 0 ≤ k := Nat.cast_nonneg _
  have hb : k ^ 3 ≤ 6 * (N : ℝ) + k ^ 2 := by
    dsimp [k]
    exact_mod_cast signed_pair_cubic_le hAN hA
  by_cases hsmall : k ≤ K
  · calc
      k ^ 3 ≤ K ^ 3 := pow_le_pow_left₀ hk hsmall 3
      _ ≤ (N : ℝ) := hN
      _ ≤ (6 + ε) * (N : ℝ) := by
        nlinarith [Nat.cast_nonneg (α := ℝ) N]
  · have hlarge : 6 + ε ≤ ε * k := by
      have h := (div_le_iff₀ hε).mp (le_of_lt (lt_of_not_ge hsmall))
      simpa only [mul_comm] using h
    have hm := mul_le_mul_of_nonneg_right hlarge (sq_nonneg k)
    have hb' := mul_le_mul_of_nonneg_left hb (show 0 ≤ 6 + ε by linarith)
    nlinarith

/-- Concrete improvement from the old constant 18 to the asymptotic cubic
constant 6. This is NOT the conjectural constant 1, nor the constant-4
pair-difference bound. -/
theorem eventually_f_three_cubic_le_six_add {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, (f N 3 : ℝ) ^ 3 ≤ (6 + ε) * (N : ℝ) := by
  filter_upwards [eventually_card_three_cubic_le_six_add hε] with N hN
  obtain ⟨A, hAN, hA, hcard⟩ := f_attained N 3
  simpa [hcard] using hN A hAN hA

end Erdos241Research
