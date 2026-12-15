import Submission.Transfer
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Order.Interval.Finset.Nat

/-!
# Binary encoding

If the linear form `b` has no nontrivial relation with coefficients of
magnitude less than `2^k`, take the `k` numbers `|b i| * 2^j` for each `i`.
The new numbers have no nontrivial ternary relation, so in particular they
are nonzero, pairwise distinct, and have distinct subset sums.
-/

open Finset

namespace Erdos1

variable {I : Type} [Fintype I] {k : ℕ} {b : I → ℤ}

lemma FreeUpTo.absolute {q : ℤ} (hb : FreeUpTo b q) : FreeUpTo (fun i => |b i|) q := by
  intro x hx he
  let y := fun i => if 0 ≤ b i then x i else -x i
  have hy (i : I) : |y i| < q := by unfold y; split <;> simpa using hx i
  have e : b ⬝ᵥ y = (fun i => |b i|) ⬝ᵥ x := by
    apply sum_congr rfl
    intro i _
    change b i * y i = |b i| * x i
    by_cases hi : 0 ≤ b i
    · rw [show y i = x i from if_pos hi, abs_of_nonneg hi]
    · rw [show y i = -x i from if_neg hi, abs_of_neg (lt_of_not_ge hi), neg_mul, mul_neg]
  have hz := hb y hy (e.trans he)
  ext i
  have h := congrFun hz i
  unfold y at h
  split at h <;> simpa using h

private lemma binary (x : Fin k → ℤ) (hx : ∀ j, |x j| < 2) :
    |∑ j, 2 ^ j.val * x j| < 2 ^ k ∧ ((∑ j, 2 ^ j.val * x j) = 0 → x = 0) := by
  induction k with
  | zero => simp [show x = 0 from Subsingleton.elim _ _]
  | succ k ih =>
    let y := fun j : Fin k => x j.succ
    let v := ∑ j, 2 ^ j.val * y j
    have e : (∑ j, 2 ^ j.val * x j) = x 0 + 2 * v := by
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, one_mul, v, y, Fin.val_succ, pow_succ',
        Finset.mul_sum, mul_assoc]
    obtain ⟨hv, hy⟩ := ih y (fun j => hx _)
    change |v| < _ at hv
    have h₀ := hx 0
    rw [abs_lt] at hv h₀
    rw [e, abs_lt, pow_succ]
    refine ⟨by omega, ?_⟩
    intro h
    have h' := hy (show v = 0 by omega)
    ext j
    refine Fin.cases ?_ (fun i => ?_) j
    · exact show x 0 = 0 by omega
    · exact congrFun h' i

def encode (b : I → ℤ) (k : ℕ) (u : I × Fin k) : ℕ := (b u.1).natAbs * 2 ^ u.2.val

lemma FreeUpTo.encoded (hb : FreeUpTo b (2 ^ k)) :
    FreeUpTo (fun u => (encode b k u : ℤ)) 2 := by
  intro x hx he
  let v := fun i => ∑ j : Fin k, 2 ^ j.val * x (i, j)
  have hv (i : I) : |v i| < 2 ^ k ∧ (v i = 0 → (fun j => x (i, j)) = 0) :=
    binary (fun j => x (i, j)) (fun j => hx _)
  have e : (fun i => |b i|) ⬝ᵥ v = 0 := by
    unfold dotProduct at he ⊢
    rw [Fintype.sum_prod_type] at he
    simpa only [encode, v, Nat.cast_mul, Nat.cast_pow, Nat.cast_two, Int.natCast_natAbs,
      mul_assoc, Finset.mul_sum] using he
  have hz := hb.absolute v (fun i => (hv i).1) e
  ext ⟨i, j⟩
  exact congrFun ((hv i).2 (congrFun hz i)) j

section Subsets

variable {f : I → ℕ}

lemma positive_of_free (h : FreeUpTo (fun i => (f i : ℤ)) 2) (i : I) : 0 < f i := by
  classical
  by_contra! h'
  have hz : f i = 0 := by omega
  have e := h (Pi.single i 1) (fun j => by
    by_cases hj : j = i <;> simp [hj]) (by rw [dotProduct_single_one, hz]; rfl)
  have := congrFun e i
  simp at this

lemma injective_of_free (h : FreeUpTo (fun i => (f i : ℤ)) 2) : Function.Injective f := by
  classical
  intro i j e
  by_contra hn
  have he := h (Pi.single i 1 - Pi.single j 1) (fun k => by
    simp only [Pi.sub_apply, Pi.single_apply]
    split_ifs <;> decide) (by rw [dotProduct_sub, dotProduct_single_one, dotProduct_single_one, e,
      sub_self])
  have := congrFun he i
  simp [hn] at this

private lemma sum_indicator (hf : Function.Injective f) (S : Finset ℕ) (hS : S ⊆ univ.image f) :
    (fun i => (f i : ℤ)) ⬝ᵥ (fun i => if f i ∈ S then (1 : ℤ) else 0) = ((S.sum id : ℕ) : ℤ) := by
  let s := univ.filter fun i => f i ∈ S
  have e : s.image f = S := by
    ext n
    constructor
    · intro h
      obtain ⟨i, hi, rfl⟩ := mem_image.mp h
      exact (mem_filter.mp hi).2
    · intro h
      obtain ⟨i, hi, rfl⟩ := mem_image.mp (hS h)
      exact mem_image.mpr ⟨i, mem_filter.mpr ⟨hi, h⟩, rfl⟩
  have he : S.sum id = ∑ i ∈ s, f i := by
    rw [← e]
    exact Finset.sum_image hf.injOn
  rw [he, Nat.cast_sum]
  simp only [s, dotProduct, sum_filter, mul_ite, mul_one, mul_zero]

lemma distinct_of_free (h : FreeUpTo (fun i => (f i : ℤ)) 2)
    (S T : Finset ℕ) (hS : S ⊆ univ.image f) (hT : T ⊆ univ.image f)
    (he : S.sum id = T.sum id) : S = T := by
  let u := fun (s : Finset ℕ) (i : I) => if f i ∈ s then (1 : ℤ) else 0
  have hs (i : I) : |(u S - u T) i| < 2 := by
    simp only [u, Pi.sub_apply]
    split_ifs <;> decide
  have h₀ := h _ hs (by
    rw [dotProduct_sub, sum_indicator (injective_of_free h) S hS,
      sum_indicator (injective_of_free h) T hT, he, sub_self])
  have heq := sub_eq_zero.mp h₀
  ext n
  by_cases hn : n ∈ univ.image f
  · obtain ⟨i, _, rfl⟩ := mem_image.mp hn
    have e := congrFun heq i
    by_cases hs : f i ∈ S <;> by_cases ht : f i ∈ T <;> simp [u, hs, ht] at e ⊢
  · exact iff_of_false (mt (fun h' => hS h') hn) (mt (fun h' => hT h') hn)

end Subsets

/-- An arbitrarily large ratio of the number of subset sums to the largest
member, with a nonempty set of positive integers. -/
theorem small_set (r : ℕ) :
    ∃ (N : ℕ) (A : Finset ℕ), N ≠ 0 ∧ A ⊆ Icc 1 N ∧
      (∀ S T : Finset ℕ, S ⊆ A → T ⊆ A → S.sum id = T.sum id → S = T) ∧
      r * N ≤ 2 ^ A.card := by
  obtain ⟨J, _, b, k, hj, hk, h, he⟩ := small_form r
  let f := encode b k
  let A := univ.image f
  have ha : A.Nonempty := by
    obtain ⟨j⟩ := hj
    exact ⟨f (j, ⟨0, hk⟩), mem_image_of_mem _ (mem_univ _)⟩
  have hd : FreeUpTo (fun u => (f u : ℤ)) 2 := h.encoded
  have hp (n : ℕ) (hn : n ∈ A) : 0 < n := by
    obtain ⟨i, _, rfl⟩ := mem_image.mp hn
    exact positive_of_free hd i
  refine ⟨A.max' ha, A, (hp _ (A.max'_mem ha)).ne', ?_, distinct_of_free hd, ?_⟩
  · intro n hn
    exact mem_Icc.mpr ⟨hp n hn, A.le_max' n hn⟩
  · have hcard : A.card = Fintype.card J * k := by
      rw [card_image_of_injective _ (injective_of_free hd), card_univ,
        Fintype.card_prod, Fintype.card_fin]
    obtain ⟨⟨i, j⟩, _, hij⟩ := mem_image.mp (A.max'_mem ha)
    rw [← hij, hcard]
    change r * ((b i).natAbs * 2 ^ j.val) ≤ _
    rw [← mul_assoc]
    have hi : r * (b i).natAbs * 2 ^ k ≤ 2 ^ (Fintype.card J * k) := by
      have e := he i
      rw [Int.abs_eq_natAbs] at e
      exact_mod_cast e
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 2) j.isLt.le)).trans hi

end Erdos1
