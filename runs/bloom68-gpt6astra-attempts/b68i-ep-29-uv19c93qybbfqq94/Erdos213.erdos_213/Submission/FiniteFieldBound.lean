import FormalConjecturesUtil

/-!
# A finite-field bound for square-distance configurations

Projection along a nonsquare-norm direction is injective on a square-distance
set.  Over an odd prime field every nondegenerate binary diagonal form has
such a direction.  Consequently the set has at most `p` elements.

This is a finite-field ingredient for arithmetic diameter estimates, not a
uniform cardinality bound for configurations in the real plane.
-/

namespace Erdos213.FiniteFieldBound

lemma kernel_eq_zero {F : Type*} [Field F] {k a b x y r : F}
    (hns : ¬ IsSquare (a ^ 2 + k * b ^ 2))
    (hlin : b * x = a * y) (hnorm : x ^ 2 + k * y ^ 2 = r ^ 2) :
    x = 0 ∧ y = 0 := by
  by_cases hx : x = 0
  · refine ⟨hx, ?_⟩
    by_contra hy
    subst x
    apply hns
    refine ⟨b * r / y, ?_⟩
    field_simp
    linear_combination b ^ 2 * hnorm - a * y * hlin
  · exfalso
    apply hns
    refine ⟨a * r / x, ?_⟩
    field_simp
    linear_combination a ^ 2 * hnorm + k * (b * x + a * y) * hlin

/-- A nonsquare direction gives a proper coloring by one field coordinate. -/
theorem projection_injOn {F : Type*} [Field F] (k a b : F)
    (hns : ¬ IsSquare (a ^ 2 + k * b ^ 2)) {S : Set (F × F)}
    (hS : ∀ p ∈ S, ∀ q ∈ S,
      IsSquare ((p.1 - q.1) ^ 2 + k * (p.2 - q.2) ^ 2)) :
    S.InjOn (fun p => b * p.1 - a * p.2) := by
  intro p hp q hq hproj
  obtain ⟨r, hr⟩ := hS p hp q hq
  have hlin : b * (p.1 - q.1) = a * (p.2 - q.2) := by
    linear_combination hproj
  have hnorm : (p.1 - q.1) ^ 2 + k * (p.2 - q.2) ^ 2 = r ^ 2 := by
    simpa [pow_two] using hr
  obtain ⟨hx, hy⟩ := kernel_eq_zero hns hlin hnorm
  exact Prod.ext (sub_eq_zero.mp hx) (sub_eq_zero.mp hy)

lemma exists_nonsquare_direction (p : ℕ) [Fact p.Prime] (hp : p ≠ 2)
    (k : ZMod p) (hk : k ≠ 0) :
    ∃ a b : ZMod p, ¬ IsSquare (a ^ 2 + k * b ^ 2) := by
  by_cases hks : IsSquare k
  · obtain ⟨c, rfl⟩ := hks
    have hc : c ≠ 0 := by intro h; simp [h] at hk
    obtain ⟨z, hz⟩ := FiniteField.exists_nonsquare
      (F := ZMod p) (by simpa only [ZMod.ringChar_zmod_n] using hp)
    obtain ⟨a, b, hab⟩ := ZMod.sq_add_sq p z
    refine ⟨a, b / c, ?_⟩
    have heq : a ^ 2 + c * c * (b / c) ^ 2 = z := by
      calc
        a ^ 2 + c * c * (b / c) ^ 2 = a ^ 2 + b ^ 2 := by field_simp
        _ = z := hab
    simpa [heq] using hz
  · exact ⟨0, 1, by simpa using hks⟩

/-- A square-distance set over the prime field has at most `p` elements. -/
theorem card_le_prime (p : ℕ) [Fact p.Prime] (hp : p ≠ 2)
    (k : ZMod p) (hk : k ≠ 0) (S : Finset (ZMod p × ZMod p))
    (hS : ∀ a ∈ S, ∀ b ∈ S,
      IsSquare ((a.1 - b.1) ^ 2 + k * (a.2 - b.2) ^ 2)) :
    S.card ≤ p := by
  classical
  obtain ⟨a, b, hns⟩ := exists_nonsquare_direction p hp k hk
  have hinj := projection_injOn k a b hns hS
  have hcard : S.card ≤ (Finset.univ : Finset (ZMod p)).card :=
    Finset.card_le_card_of_injOn (fun q => b * q.1 - a * q.2)
      (by intro q hq; simp) hinj
  simpa using hcard

/-- Indexed configurations also satisfy the bound for a degenerate coefficient,
provided all off-diagonal distance roots are nonzero. -/
theorem indexed_card_le_prime {n : ℕ} (p : ℕ) [Fact p.Prime] (hp : p ≠ 2)
    (k : ZMod p) (x y : Fin n → ZMod p) (d : Fin n → Fin n → ZMod p)
    (hd : ∀ i j, (x i - x j) ^ 2 + k * (y i - y j) ^ 2 = (d i j) ^ 2)
    (hne : ∀ i j, i ≠ j → d i j ≠ 0) : n ≤ p := by
  classical
  by_cases hk : k = 0
  · have hx : Function.Injective x := by
      intro i j hij
      by_contra h
      have heq := hd i j
      simp [hk, hij] at heq
      exact hne i j h (sq_eq_zero_iff.mp heq.symm)
    simpa using Fintype.card_le_of_injective x hx
  · let f : Fin n → ZMod p × ZMod p := fun i => (x i, y i)
    have hf : Function.Injective f := by
      intro i j hij
      by_contra h
      have hx := congrArg Prod.fst hij
      have hy := congrArg Prod.snd hij
      change x i = x j at hx
      change y i = y j at hy
      have heq := hd i j
      simp [hx, hy] at heq
      exact hne i j h (sq_eq_zero_iff.mp heq.symm)
    let S := Finset.univ.image f
    have hS : ∀ a ∈ S, ∀ b ∈ S,
        IsSquare ((a.1 - b.1) ^ 2 + k * (a.2 - b.2) ^ 2) := by
      rintro a ha b hb
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hb
      exact (hd i j).symm ▸ IsSquare.sq (d i j)
    have hcard := card_le_prime p hp k hk S hS
    simpa [S, Finset.card_image_of_injective _ hf] using hcard

/-- If one odd prime divides none of the distances of an integer-coordinate
configuration, its number of points is at most that prime. -/
theorem integer_card_le_prime {n : ℕ} (p : ℕ) [Fact p.Prime] (hp : p ≠ 2)
    (k : ℤ) (x y : Fin n → ℤ) (d : Fin n → Fin n → ℤ)
    (hd : ∀ i j, (x i - x j) ^ 2 + k * (y i - y j) ^ 2 = (d i j) ^ 2)
    (hndvd : ∀ i j, i ≠ j → ¬ (p : ℤ) ∣ d i j) : n ≤ p := by
  apply indexed_card_le_prime p hp (k : ZMod p)
    (fun i => (x i : ZMod p)) (fun i => (y i : ZMod p))
    (fun i j => (d i j : ZMod p))
  · intro i j
    simpa only [Int.cast_add, Int.cast_mul, Int.cast_sub, Int.cast_pow] using
      congrArg (fun z : ℤ => (z : ZMod p)) (hd i j)
  · intro i j hij hzero
    exact hndvd i j hij ((ZMod.intCast_zmod_eq_zero_iff_dvd (d i j) p).mp hzero)

end Erdos213.FiniteFieldBound
