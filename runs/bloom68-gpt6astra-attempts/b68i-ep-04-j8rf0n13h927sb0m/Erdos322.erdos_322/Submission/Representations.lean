import FormalConjecturesUtil

/-!
# Representation counts for Erdős problem 322

The finite representation count and an injection-based lower-bound principle.
-/

namespace Erdos322

/-- For `k ≥ 3`, the number of ordered representations of `n` as a sum of `k` many `k`th
powers of positive integers. The bases can be restricted to the interval from `1` to `n`,
since `x ≤ x ^ k` for positive `x`. -/
def representationCount (k n : ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin k → Fin (n + 1))).filter
    (fun a ↦ (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ k = n)).card

lemma representationCount_ge_of_injective {k n m : ℕ} (hk : k ≠ 0)
    (a : Fin m → Fin k → ℕ)
    (hpos : ∀ i j, 0 < a i j)
    (hsum : ∀ i, ∑ j, a i j ^ k = n)
    (hinj : Function.Injective a) : m ≤ representationCount k n := by
  classical
  have hbound (i : Fin m) (j : Fin k) : a i j < n + 1 := by
    have hle : a i j ^ k ≤ ∑ j, a i j ^ k :=
      Finset.single_le_sum (f := fun t : Fin k ↦ a i t ^ k) (a := j)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ _)
    have hp := Nat.le_self_pow hk (a i j)
    rw [hsum i] at hle
    omega
  let f (i : Fin m) (j : Fin k) : Fin (n + 1) := ⟨a i j, hbound i j⟩
  have hf (i : Fin m) : f i ∈ (Finset.univ : Finset (Fin k → Fin (n + 1))).filter
      (fun b ↦ (∀ j, 0 < (b j : ℕ)) ∧ ∑ j, (b j : ℕ) ^ k = n) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hpos i, hsum i⟩
  have hi : Function.Injective f := by
    intro i j hij
    apply hinj
    funext t
    exact congrArg Fin.val (congrFun hij t)
  have hcard := Finset.card_le_card_of_injOn (s := Finset.univ) f
    (fun i _ ↦ hf i) (fun i _ j _ h ↦ hi h)
  simpa [representationCount] using hcard

end Erdos322
