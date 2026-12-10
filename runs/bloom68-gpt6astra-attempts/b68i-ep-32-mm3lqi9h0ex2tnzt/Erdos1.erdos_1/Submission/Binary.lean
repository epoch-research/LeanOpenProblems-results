import Submission.Core

/-!
Binary lifting of a positive integer vector with no short integer relation.
The image of its binary multiples is a sum-distinct set, with the full number
of generators. All subset sums in the conclusion are the natural sums in
`GoodSet`.
-/

open scoped BigOperators

namespace Erdos1Counterexample

/-- A signed binary block of length `k` has absolute value strictly below `2^k`. -/
theorem binary_signed_sum_bound {k : ℕ} (e : Fin k → ℤ)
    (he : ∀ j, |e j| ≤ 1) :
    |∑ j, (2 : ℤ) ^ j.val * e j| < (2 : ℤ) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hsmall := ih (fun j => e j.castSucc) (fun j => he j.castSucc)
    have hlast : |(2 : ℤ) ^ k * e (Fin.last k)| ≤ (2 : ℤ) ^ k := by
      rw [abs_mul, abs_of_pos (pow_pos (by norm_num) k)]
      exact mul_le_of_le_one_right (by positivity) (he _)
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    calc
      |(∑ j : Fin k, (2 : ℤ) ^ j.val * e j.castSucc) +
          (2 : ℤ) ^ k * e (Fin.last k)| ≤
          |∑ j : Fin k, (2 : ℤ) ^ j.val * e j.castSucc| +
          |(2 : ℤ) ^ k * e (Fin.last k)| := abs_add_le _ _
      _ < (2 : ℤ) ^ k + (2 : ℤ) ^ k := add_lt_add_of_lt_of_le hsmall hlast
      _ = (2 : ℤ) ^ (k + 1) := by rw [pow_succ]; ring

/-- A ternary-digit binary expansion of zero has every digit zero. -/
theorem binary_signed_sum_eq_zero {k : ℕ} (e : Fin k → ℤ)
    (he : ∀ j, |e j| ≤ 1) (hz : (∑ j, (2 : ℤ) ^ j.val * e j) = 0) :
    e = 0 := by
  induction k with
  | zero => exact Subsingleton.elim _ _
  | succ k ih =>
    have hsmall := binary_signed_sum_bound
      (fun j : Fin k => e j.castSucc) (fun j => he j.castSucc)
    rw [Fin.sum_univ_castSucc] at hz
    simp only [Fin.val_castSucc, Fin.val_last] at hz
    have hlast : e (Fin.last k) = 0 := by
      have hterm : (2 : ℤ) ^ k * e (Fin.last k) =
          -(∑ j : Fin k, (2 : ℤ) ^ j.val * e j.castSucc) := by linarith
      have habs : (2 : ℤ) ^ k * |e (Fin.last k)| < (2 : ℤ) ^ k * 1 := by
        calc
          (2 : ℤ) ^ k * |e (Fin.last k)| =
              |(2 : ℤ) ^ k * e (Fin.last k)| := by
                rw [abs_mul, abs_of_pos (pow_pos (by norm_num : (0 : ℤ) < 2) k)]
          _ = |∑ j : Fin k, (2 : ℤ) ^ j.val * e j.castSucc| := by
            rw [hterm, abs_neg]
          _ < (2 : ℤ) ^ k * 1 := by simpa using hsmall
      have hlt : |e (Fin.last k)| < 1 :=
        (mul_lt_mul_iff_right₀ (pow_pos (by norm_num : (0 : ℤ) < 2) k)).mp habs
      exact abs_eq_zero.mp (by have := abs_nonneg (e (Fin.last k)); omega)
    have hrest : (fun j : Fin k => e j.castSucc) = 0 :=
      ih _ (fun j => he j.castSucc) (by simpa [hlast] using hz)
    funext j
    exact Fin.lastCases hlast (fun j => congrFun hrest j) j

/-- Grouping the binary digits into blocks turns a ternary relation into a
short relation among the base coordinates. -/
theorem binary_lift_relation {m k : ℕ} (b : Fin m → ℤ)
    (hgap : ∀ z : Fin m → ℤ, (∀ i, |z i| < (2 : ℤ) ^ k) →
      (∑ i, b i * z i) = 0 → z = 0)
    (e : Fin m × Fin k → ℤ) (he : ∀ p, |e p| ≤ 1)
    (hz : (∑ p, (b p.1 * (2 : ℤ) ^ p.2.val) * e p) = 0) : e = 0 := by
  let z : Fin m → ℤ := fun i => ∑ j, (2 : ℤ) ^ j.val * e (i, j)
  have hzb : ∀ i, |z i| < (2 : ℤ) ^ k := fun i =>
    binary_signed_sum_bound (fun j => e (i, j)) (fun j => he (i, j))
  have hzs : (∑ i, b i * z i) = 0 := by
    simpa only [z, Finset.mul_sum, Fintype.sum_prod_type, mul_assoc] using hz
  have hzz := hgap z hzb hzs
  funext p
  have hi : (fun j => e (p.1, j)) = 0 :=
    binary_signed_sum_eq_zero _ (fun j => he (p.1, j)) (congrFun hzz p.1)
  exact congrFun hi p.2

/-- Absence of ternary relations gives injectivity of the subset-sum map on
all finite sets of indices, including singletons. -/
theorem subset_sum_injective_of_signed_relations {ι : Type*} [Fintype ι]
    (f : ι → ℕ)
    (hrel : ∀ e : ι → ℤ, (∀ p, |e p| ≤ 1) →
      (∑ p, (f p : ℤ) * e p) = 0 → e = 0) :
    Function.Injective (fun S : Finset ι => ∑ p ∈ S, f p) := by
  classical
  intro S T hsum
  let e : ι → ℤ := fun p => (if p ∈ S then 1 else 0) - (if p ∈ T then 1 else 0)
  have he : e = 0 := by
    apply hrel e
    · intro p
      dsimp [e]
      split_ifs <;> norm_num
    · have hcast : (∑ p ∈ S, (f p : ℤ)) = ∑ p ∈ T, (f p : ℤ) := by
        exact_mod_cast hsum
      simpa [e, mul_sub, mul_ite, Finset.sum_sub_distrib] using sub_eq_zero.mpr hcast
  ext p
  have hp := congrFun he p
  by_cases hS : p ∈ S <;> by_cases hT : p ∈ T <;> simp [e, hS, hT] at hp ⊢

/-- Generic binary lifting: the `m * k` binary multiples of the positive
coordinates are distinct and have distinct natural subset sums. -/
theorem binaryLift_exists {m k N : ℕ} (hk : 0 < k) (b : Fin m → ℤ)
    (hpos : ∀ i, 0 < b i)
    (hgap : ∀ z : Fin m → ℤ, (∀ i, |z i| < (2 : ℤ) ^ k) →
      (∑ i, b i * z i) = 0 → z = 0)
    (hbound : ∀ i, b i * (2 : ℤ) ^ (k - 1) ≤ (N : ℤ)) :
    ∃ A : Finset ℕ, GoodSet A N ∧ A.card = m * k := by
  classical
  let f : Fin m × Fin k → ℕ := fun p => (b p.1).toNat * 2 ^ p.2.val
  have hfcast (p : Fin m × Fin k) : (f p : ℤ) = b p.1 * (2 : ℤ) ^ p.2.val := by
    simp only [f, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
      Int.toNat_of_nonneg (le_of_lt (hpos p.1))]
  have hrel : ∀ e : Fin m × Fin k → ℤ, (∀ p, |e p| ≤ 1) →
      (∑ p, (f p : ℤ) * e p) = 0 → e = 0 := by
    intro e he hz
    apply binary_lift_relation b hgap e he
    simpa only [hfcast] using hz
  have hsums := subset_sum_injective_of_signed_relations f hrel
  have hf : Function.Injective f := by
    intro p q hpq
    have hsingle : ({p} : Finset (Fin m × Fin k)).sum f = ({q} : Finset _).sum f := by
      simpa using hpq
    have := hsums hsingle
    simpa using this
  have hmem (p : Fin m × Fin k) : f p ∈ Finset.Icc 1 N := by
    have hpositive : (0 : ℤ) < (f p : ℤ) := by
      rw [hfcast]
      exact mul_pos (hpos p.1) (pow_pos (by norm_num) _)
    have hupper : (f p : ℤ) ≤ (N : ℤ) := by
      rw [hfcast]
      calc
        b p.1 * (2 : ℤ) ^ p.2.val ≤ b p.1 * (2 : ℤ) ^ (k - 1) := by
          apply mul_le_mul_of_nonneg_left _ (le_of_lt (hpos p.1))
          apply pow_le_pow_right₀ (by norm_num)
          have := p.2.isLt
          omega
        _ ≤ (N : ℤ) := hbound p.1
    rw [Finset.mem_Icc]
    constructor <;> omega
  let A : Finset ℕ := Finset.univ.image f
  refine ⟨A, ⟨?_, ?_⟩, ?_⟩
  · intro n hn
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hn
    exact hmem p
  · intro S T hST
    apply Subtype.ext
    obtain ⟨U, _, hU⟩ : ∃ U ⊆ Finset.univ, U.image f = S.val :=
      Finset.subset_image_iff.mp (Finset.mem_powerset.mp S.property)
    obtain ⟨V, _, hV⟩ : ∃ V ⊆ Finset.univ, V.image f = T.val :=
      Finset.subset_image_iff.mp (Finset.mem_powerset.mp T.property)
    have hUV : U.sum f = V.sum f := by
      change S.val.sum id = T.val.sum id at hST
      rw [← hU, ← hV] at hST
      simpa only [Finset.sum_image hf.injOn, id_eq] using hST
    rw [← hU, ← hV, hsums hUV]
  · dsimp [A]
    rw [Finset.card_image_of_injective _ hf]
    simp

end Erdos1Counterexample
