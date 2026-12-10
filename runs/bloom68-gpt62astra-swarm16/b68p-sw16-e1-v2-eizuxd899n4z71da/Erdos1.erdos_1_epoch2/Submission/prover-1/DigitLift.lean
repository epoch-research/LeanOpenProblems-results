import FormalConjecturesUtil

/-! ## Lifting proper bounded-digit rows to distinct binary subset sums -/

namespace DigitLift
open Finset

private def digitSet {d g : ℕ} (S : Finset (Fin d × Fin g)) (i : Fin d) : Finset ℕ :=
  ((univ : Finset (Fin g)).filter (fun j => (i, j) ∈ S)).map Fin.valEmbedding

private def blockValue {d g : ℕ} (S : Finset (Fin d × Fin g)) (i : Fin d) : ℕ :=
  ∑ j ∈ digitSet S i, 2 ^ j

private theorem blockValue_lt {d g : ℕ} (S : Finset (Fin d × Fin g)) (i : Fin d) :
    blockValue S i < 2 ^ g := by
  apply Nat.geomSum_lt (by decide : 2 ≤ 2)
  intro j hj
  rcases Finset.mem_map.1 hj with ⟨k, _, rfl⟩
  exact k.isLt

private theorem blockValue_injective {d g : ℕ} :
    Function.Injective (@blockValue d g) := by
  intro S T h
  have hset (i : Fin d) : digitSet S i = digitSet T i :=
    Finset.geomSum_injective (by decide : 2 ≤ 2) (congrFun h i)
  ext ⟨i,j⟩
  have := Finset.ext_iff.1 (hset i) j.val
  simpa [digitSet, Fin.val_inj] using this

private theorem sum_eq_blocks {d g : ℕ} (a : Fin d → ℕ) (S : Finset (Fin d × Fin g)) :
    (∑ p ∈ S, a p.1 * 2 ^ p.2.val) = ∑ i, a i * blockValue S i := by
  classical
  calc
    _ = ∑ p : Fin d × Fin g, if p ∈ S then a p.1 * 2 ^ p.2.val else 0 := by
      simp [Finset.sum_ite_mem]
    _ = _ := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro i _
      simp only [blockValue, digitSet, Finset.sum_map, Finset.sum_filter, Finset.mul_sum,
        Fin.valEmbedding_apply, mul_ite, mul_zero]

/-- A proper row for base `2 ^ g` can be expanded into `g` binary columns per coordinate. -/
theorem lift_nat {d g B : ℕ} (a : Fin d → ℕ) (hB : ∀ i, a i ≤ B)
    (h : ∀ x y : Fin d → ℕ, (∀ i, x i < 2 ^ g) → (∀ i, y i < 2 ^ g) →
      (∑ i, a i * x i) = (∑ i, a i * y i) → x = y) :
    ∃ A : Finset ℕ, A ⊆ Icc 1 (B * 2 ^ (g - 1)) ∧
      (fun (⟨S, _⟩ : A.powerset) => S.sum id).Injective ∧ A.card = d * g := by
  classical
  let w : Fin d × Fin g → ℕ := fun p => a p.1 * 2 ^ p.2.val
  have hs : Function.Injective fun S : Finset (Fin d × Fin g) => S.sum w := by
    intro S T e
    apply blockValue_injective
    apply h _ _ (blockValue_lt S) (blockValue_lt T)
    simpa only [w, sum_eq_blocks] using e
  have hw : Function.Injective w := by
    intro p q hpq
    have he : ({p} : Finset _) = {q} := hs (by simpa using hpq)
    simpa using he
  let e : Fin d × Fin g ↪ ℕ := ⟨w, hw⟩
  let A := (univ : Finset (Fin d × Fin g)).map e
  refine ⟨A, ?_, ?_, by simp [A]⟩
  · intro x hx
    obtain ⟨p, _, rfl⟩ := mem_map.1 hx
    refine mem_Icc.2 ⟨?_, ?_⟩
    · by_contra! hz
      have hp : w p = 0 := by change w p < 1 at hz; omega
      have he : ({p} : Finset _) = ∅ := hs (by simpa using hp)
      simp at he
    · change a p.1 * 2 ^ p.2.val ≤ B * 2 ^ (g - 1)
      exact Nat.mul_le_mul (hB _) (Nat.pow_le_pow_right (by decide) (by omega : p.2.val ≤ g - 1))
  · rintro ⟨S, hS⟩ ⟨T, hT⟩ hST
    rcases subset_map_iff.1 (mem_powerset.1 hS) with ⟨U, _, rfl⟩
    rcases subset_map_iff.1 (mem_powerset.1 hT) with ⟨V, _, rfl⟩
    change ((U.map e).sum id) = ((V.map e).sum id) at hST
    have hUV : U = V := hs (by simpa [Finset.sum_map, e] using hST)
    subst hUV
    rfl

/-- Convert an integral kernel avoidance property to the nonnegative proper row used above. -/
theorem lift_int {d g B : ℕ} (a : Fin d → ℤ) (hB : ∀ i, (a i).natAbs ≤ B)
    (h : ∀ z : Fin d → ℤ, (∀ i, |z i| < (2 : ℤ) ^ g) → (∑ i, z i * a i) = 0 → z = 0) :
    ∃ A : Finset ℕ, A ⊆ Icc 1 (B * 2 ^ (g - 1)) ∧
      (fun (⟨S, _⟩ : A.powerset) => S.sum id).Injective ∧ A.card = d * g := by
  classical
  apply lift_nat (fun i => (a i).natAbs) hB
  intro x y hx hy hxy
  let t : Fin d → ℤ := fun i => (x i : ℤ) - y i
  let z : Fin d → ℤ := fun i => if a i < 0 then -t i else t i
  have hsmall (i : Fin d) : |z i| < (2 : ℤ) ^ g := by
    have hxi : (x i : ℤ) < 2 ^ g := by exact_mod_cast hx i
    have hyi : (y i : ℤ) < 2 ^ g := by exact_mod_cast hy i
    by_cases hneg : a i < 0 <;> simp [z, hneg, t, abs_lt] <;> omega
  have hzsum : (∑ i, z i * a i) = 0 := by
    have hE : (∑ i, ((a i).natAbs : ℤ) * (x i : ℤ)) =
        (∑ i, ((a i).natAbs : ℤ) * (y i : ℤ)) := by exact_mod_cast hxy
    calc
      _ = ∑ i, (((a i).natAbs : ℤ) * ((x i : ℕ) : ℤ) - ((a i).natAbs : ℤ) * ((y i : ℕ) : ℤ)) := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases hneg : a i < 0
        · simp [z, hneg, t, abs_of_neg hneg]; ring
        · simp [z, hneg, t, abs_of_nonneg (le_of_not_gt hneg)]; ring
      _ = _ := by rw [Finset.sum_sub_distrib, hE, sub_self]
  have hz := h z hsmall hzsum
  funext i
  have hzi := congrFun hz i
  by_cases hneg : a i < 0 <;> simp [z, hneg, t, sub_eq_zero] at hzi <;> omega

end DigitLift
