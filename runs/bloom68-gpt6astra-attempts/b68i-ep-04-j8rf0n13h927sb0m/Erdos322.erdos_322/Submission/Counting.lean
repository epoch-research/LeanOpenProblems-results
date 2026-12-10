import Submission.Representations

/-!
# Positive representations and scaling

An equivalent representation type without coordinate bounds, and exact scaling
when divisibility forces all coordinates to have a common factor.
-/

namespace Erdos322

/-- A positive ordered representation with natural-number coordinates. -/
def PositiveRepresentation (k n : ℕ) :=
  {a : Fin k → ℕ // (∀ j, 0 < a j) ∧ ∑ j, a j ^ k = n}

namespace PositiveRepresentation

lemma coordinate_le {k n : ℕ} (a : PositiveRepresentation k n) (j : Fin k) :
    a.val j ≤ n := by
  have hk : k ≠ 0 := by have := j.isLt; omega
  have hpow := Nat.le_self_pow hk (a.val j)
  have hsum : a.val j ^ k ≤ ∑ t, a.val t ^ k :=
    Finset.single_le_sum (f := fun t : Fin k ↦ a.val t ^ k) (a := j)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ _)
  rw [a.property.2] at hsum
  omega

/-- Adding or removing the redundant bound on each coordinate. -/
def boundedEquiv (k n : ℕ) : PositiveRepresentation k n ≃
    {a : Fin k → Fin (n + 1) //
      (∀ j, 0 < (a j : ℕ)) ∧ ∑ j, (a j : ℕ) ^ k = n} where
  toFun a := ⟨fun j ↦ ⟨a.val j, Nat.lt_succ_of_le (a.coordinate_le j)⟩,
    a.property⟩
  invFun a := ⟨fun j ↦ (a.val j : ℕ), a.property⟩
  left_inv a := rfl
  right_inv a := by
    apply Subtype.ext
    funext j
    apply Fin.ext
    rfl

noncomputable instance (k n : ℕ) : Fintype (PositiveRepresentation k n) :=
  Fintype.ofEquiv _ (boundedEquiv k n).symm

lemma card_eq (k n : ℕ) :
    Fintype.card (PositiveRepresentation k n) = representationCount k n := by
  classical
  rw [Fintype.card_congr (boundedEquiv k n), Fintype.card_subtype]
  rfl

/-- Multiplying each base by `t` multiplies the represented integer by `t ^ k`. -/
def scale {k n t : ℕ} (ht : 0 < t) (a : PositiveRepresentation k n) :
    PositiveRepresentation k (t ^ k * n) :=
  ⟨fun j ↦ t * a.val j, fun j ↦ Nat.mul_pos ht (a.property.1 j), by
    simp only [mul_pow, ← Finset.mul_sum, a.property.2]⟩

lemma scale_injective {k n t : ℕ} (ht : 0 < t) :
    Function.Injective (scale (k := k) (n := n) ht) := by
  intro a b h
  apply Subtype.ext
  funext j
  have hj := congrArg (fun x : PositiveRepresentation k (t ^ k * n) ↦ x.val j) h
  exact Nat.mul_left_cancel ht hj

/-- Divide a representation by a common positive factor of all its bases. -/
def unscale {k n t : ℕ} (ht : 0 < t)
    (a : PositiveRepresentation k (t ^ k * n)) (ha : ∀ j, t ∣ a.val j) :
    PositiveRepresentation k n :=
  ⟨fun j ↦ a.val j / t,
    fun j ↦ Nat.div_pos (Nat.le_of_dvd (a.property.1 j) (ha j)) ht, by
      apply Nat.mul_left_cancel (pow_pos ht k)
      calc
        t ^ k * ∑ j, (a.val j / t) ^ k = ∑ j, (t * (a.val j / t)) ^ k := by
          simp only [mul_pow, Finset.mul_sum]
        _ = ∑ j, a.val j ^ k := by
          congr 1
          funext j
          rw [Nat.mul_div_cancel' (ha j)]
        _ = t ^ k * n := a.property.2⟩

end PositiveRepresentation

lemma representationCount_le_scale {k n t : ℕ} (ht : 0 < t) :
    representationCount k n ≤ representationCount k (t ^ k * n) := by
  rw [← PositiveRepresentation.card_eq, ← PositiveRepresentation.card_eq]
  exact Fintype.card_le_of_injective _ (PositiveRepresentation.scale_injective ht)

lemma representationCount_scale_eq {k n t : ℕ} (ht : 0 < t)
    (hdiv : ∀ a : PositiveRepresentation k (t ^ k * n), ∀ j, t ∣ a.val j) :
    representationCount k (t ^ k * n) = representationCount k n := by
  let f := PositiveRepresentation.scale (k := k) (n := n) ht
  have hsurj : Function.Surjective f := by
    intro a
    refine ⟨PositiveRepresentation.unscale ht a (hdiv a), ?_⟩
    apply Subtype.ext
    funext j
    exact Nat.mul_div_cancel' (hdiv a j)
  rw [← PositiveRepresentation.card_eq, ← PositiveRepresentation.card_eq]
  exact (Fintype.card_congr (Equiv.ofBijective f
    ⟨PositiveRepresentation.scale_injective ht, hsurj⟩)).symm

end Erdos322
