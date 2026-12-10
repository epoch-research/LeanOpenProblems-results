import FormalConjecturesUtil

/-!
Finite counting tools for the triple-sum condition in Erdős problem 41.
These lemmas do not assert the conjectured asymptotic improvement.
-/

namespace Erdos41Aux

/-- Uniqueness of sums of multisets of a prescribed size. -/
def UniqueSums {α : Type*} [AddCommMonoid α] (A : Set α) (n : ℕ) : Prop :=
  ∀ I J : Multiset α,
    (∀ i ∈ I, i ∈ A) → (∀ j ∈ J, j ∈ A) →
    I.card = n → J.card = n → I.sum = J.sum → I = J

variable {A : Set ℕ}

lemma triple_multiset_eq (h : UniqueSums A 3)
    {a b c d e f : ℕ} (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A)
    (hd : d ∈ A) (he : e ∈ A) (hf : f ∈ A)
    (hs : a + b + c = d + e + f) :
    ({a, b, c} : Multiset ℕ) = {d, e, f} := by
  apply h
  · simpa using And.intro ha (And.intro hb hc)
  · simpa using And.intro hd (And.intro he hf)
  · simp
  · simp
  · simpa [add_assoc] using hs

lemma pair_multiset_eq (h : UniqueSums A 3)
    {a b c d : ℕ} (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (hd : d ∈ A)
    (hs : a + b = c + d) :
    ({a, b} : Multiset ℕ) = {c, d} := by
  have ht := triple_multiset_eq h ha ha hb ha hc hd (by omega)
  exact (Multiset.cons_inj_right _).mp ht

/-- Once the negative summand is different from both positive summands, a signed
triple determines the negative summand and the unordered positive pair. -/
lemma reduced_signed_sum_injective (h : UniqueSums A 3)
    {a b c d e f : ℕ} (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A)
    (hd : d ∈ A) (he : e ∈ A) (hf : f ∈ A)
    (hca : c ≠ a) (hcb : c ≠ b)
    (hs : (a : ℤ) + b - c = (d : ℤ) + e - f) :
    c = f ∧ ({a, b} : Multiset ℕ) = {d, e} := by
  have heq : a + b + f = d + e + c := by omega
  have ht := triple_multiset_eq h ha hb hf hd he hc heq
  have hm : c ∈ ({a, b, f} : Multiset ℕ) := by rw [ht]; simp
  have hcf : c = f := by simpa [hca, hcb] using hm
  refine ⟨hcf, ?_⟩
  exact pair_multiset_eq h ha hb hd he (by omega)

/-- A reduced signed triple cannot itself be an element of the set. -/
lemma reduced_signed_sum_not_mem (h : UniqueSums A 3)
    {a b c d : ℕ} (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A)
    (hca : c ≠ a) (hcb : c ≠ b)
    (hs : (a : ℤ) + b - c = d) : d ∉ A := by
  intro hd
  have ht := pair_multiset_eq h ha hb hd hc (by omega)
  have hm : c ∈ ({a, b} : Multiset ℕ) := by rw [ht]; simp
  simp [hca, hcb] at hm

/-- The elementary finite counting bound, with repetitions allowed. -/
lemma choose_card_le (h : UniqueSums A 3) (S : Finset ℕ) (N : ℕ)
    (hS : ∀ a ∈ S, a ∈ A) (hN : ∀ a ∈ S, a ≤ N) :
    (S.card + 2).choose 3 ≤ 3 * N + 1 := by
  classical
  let sumMap (s : Sym {a // a ∈ S} 3) : ℕ :=
    ((s : Multiset {a // a ∈ S}).map Subtype.val).sum
  have sumMap_le (s : Sym {a // a ∈ S} 3) : sumMap s ≤ 3 * N := by
    have hb := Multiset.sum_le_card_nsmul
      ((s : Multiset {a // a ∈ S}).map Subtype.val) N ?_
    · simpa [sumMap] using hb
    · intro x hx
      obtain ⟨a, _, rfl⟩ := Multiset.mem_map.mp hx
      exact hN a a.property
  let f : Sym {a // a ∈ S} 3 → Fin (3 * N + 1) :=
    fun s => ⟨sumMap s, Nat.lt_succ_of_le (sumMap_le s)⟩
  have hf : Function.Injective f := by
    intro I J hij
    apply Sym.ext
    apply Multiset.map_injective (f := (Subtype.val : {a // a ∈ S} → ℕ))
      Subtype.val_injective
    apply h
    · intro x hx
      obtain ⟨a, _, rfl⟩ := Multiset.mem_map.mp hx
      exact hS a a.property
    · intro x hx
      obtain ⟨a, _, rfl⟩ := Multiset.mem_map.mp hx
      exact hS a a.property
    · simp
    · simp
    · exact congrArg Fin.val hij
  have hc := Fintype.card_le_of_injective f hf
  simpa [Sym.card_sym_eq_choose, Nat.add_sub_assoc] using hc

/-- A polynomial version of the elementary counting bound. -/
lemma card_cube_le (h : UniqueSums A 3) (S : Finset ℕ) (N : ℕ)
    (hS : ∀ a ∈ S, a ∈ A) (hN : ∀ a ∈ S, a ≤ N) :
    S.card ^ 3 ≤ 18 * N + 6 := by
  calc
    S.card ^ 3 ≤ S.card.ascFactorial 3 := Nat.pow_succ_le_ascFactorial _ _
    _ = 6 * (S.card + 2).choose 3 := by
      simpa [Nat.factorial] using Nat.ascFactorial_eq_factorial_mul_choose' S.card 3
    _ ≤ 6 * (3 * N + 1) := Nat.mul_le_mul_left 6 (choose_card_le h S N hS hN)
    _ = 18 * N + 6 := by ring

/-- The counting function used in the statement of Erdős problem 41. -/
noncomputable def count (A : Set ℕ) (N : ℕ) : ℕ := (A ∩ Set.Icc 1 N).ncard

lemma count_cube_le (h : UniqueSums A 3) (N : ℕ) :
    count A N ^ 3 ≤ 18 * N + 6 := by
  classical
  let S := (Finset.Icc 1 N).filter (· ∈ A)
  have hcoe : (S : Set ℕ) = A ∩ Set.Icc 1 N := by
    ext x
    simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc,
      Set.mem_inter_iff, Set.mem_Icc]
    tauto
  have hc : count A N = S.card := by
    rw [count, ← hcoe, Set.ncard_coe_finset]
  rw [hc]
  apply card_cube_le h S N
  · intro a ha
    exact (Finset.mem_filter.mp ha).2
  · intro a ha
    exact (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).2

lemma normalized_count_nonneg (N : ℕ) :
    0 ≤ (count A N : ℝ) / (N : ℝ) ^ (1 / 3 : ℝ) := by positivity

/-- In particular the real sequence occurring in the conjecture is bounded. -/
lemma normalized_count_le_three (h : UniqueSums A 3) (N : ℕ) :
    (count A N : ℝ) / (N : ℝ) ^ (1 / 3 : ℝ) ≤ 3 := by
  by_cases hN : N = 0
  · subst N
    norm_num
  have hNpos : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
  have hrpos : 0 < (N : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hNpos _
  have hcube : ((N : ℝ) ^ (1 / 3 : ℝ)) ^ 3 = N := by
    rw [← Real.rpow_mul_natCast (le_of_lt hNpos)]
    norm_num
  have hc : (count A N : ℝ) ^ 3 ≤ 18 * (N : ℝ) + 6 := by
    exact_mod_cast count_cube_le h N
  have hNge : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hN
  rw [div_le_iff₀ hrpos]
  apply le_of_pow_le_pow_left₀ (n := 3) (by decide) (by positivity)
  rw [mul_pow, hcube]
  nlinarith

end Erdos41Aux
