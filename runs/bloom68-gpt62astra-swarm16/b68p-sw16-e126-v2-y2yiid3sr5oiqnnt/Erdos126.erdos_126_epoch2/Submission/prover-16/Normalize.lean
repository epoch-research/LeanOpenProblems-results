import FormalConjecturesUtil

/-! # Reduction to positive sets with no common prime divisor. -/

namespace Erdos126

/-- Remove zero and scale by the common GCD.  Every prime in a restricted sum
of the resulting set occurs in the product of restricted sums of the original. -/
theorem normalize_for_add_factors (A : Finset ℕ) (hA : 2 ≤ A.card) :
    ∃ B : Finset ℕ, A.card ≤ B.card + 1 ∧
      (∀ b ∈ B, 0 < b) ∧
      (∀ p : ℕ, p.Prime → ∃ b ∈ B, ¬ p ∣ b) ∧
      (∀ x ∈ B, ∀ y ∈ B, x ≠ y →
        (x + y).primeFactors ⊆ (∏ ⟨a,b⟩ ∈ A.offDiag, (a + b)).primeFactors) := by
  classical
  let U := A.erase 0
  have hcU : A.card ≤ U.card + 1 := by
    by_cases h : 0 ∈ A
    · exact (Finset.card_erase_add_one h).symm.le
    · simp [U, h]
  have hU : U.Nonempty := Finset.card_pos.mp (by omega)
  have posU {u} (hu : u ∈ U) : u ≠ 0 := (Finset.mem_erase.mp hu).1
  let g := U.gcd id
  have hg : g ≠ 0 := by
    obtain ⟨u, hu⟩ := hU
    exact Finset.gcd_ne_zero_iff.mpr ⟨u, hu, posU hu⟩
  have dvdU {u} (hu : u ∈ U) : g ∣ u := Finset.gcd_dvd hu
  have mulU {u} (hu : u ∈ U) : (u / g) * g = u := Nat.div_mul_cancel (dvdU hu)
  let B := U.image (fun u ↦ u / g)
  have hcB : B.card = U.card := by
    apply Finset.card_image_iff.mpr
    intro u hu v hv he
    simpa only [mulU hu, mulU hv] using congrArg (· * g) he
  refine ⟨B, hcB.symm ▸ hcU, ?_, ?_, ?_⟩
  · intro b hb
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hb
    apply Nat.pos_of_ne_zero
    intro he
    exact posU hu (by simpa [he] using (mulU hu).symm)
  · intro p hp
    by_contra! hn
    have hpg : p * g ∣ g := by
      apply Finset.dvd_gcd
      intro u hu
      rw [id_eq, ← mulU hu]
      exact mul_dvd_mul_right (hn (u / g) (Finset.mem_image_of_mem _ hu)) g
    have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hg) hpg
    have hh : 2 * g ≤ p * g := Nat.mul_le_mul_right _ hp.two_le
    omega
  · intro x hx y hy hxy
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
    have huv : u ≠ v := fun he ↦ hxy (congrArg (· / g) he)
    have hoff : (u,v) ∈ A.offDiag := Finset.mem_offDiag.mpr
      ⟨Finset.mem_of_mem_erase hu, Finset.mem_of_mem_erase hv, huv⟩
    have hmul : (u/g + v/g)*g = u+v := by rw [add_mul,mulU hu,mulU hv]
    have hdvd : u/g + v/g ∣ u+v := ⟨g,hmul.symm⟩
    apply Nat.primeFactors_mono (hdvd.trans (Finset.dvd_prod_of_mem (fun t : ℕ × ℕ ↦ t.1+t.2) hoff))
    apply Finset.prod_ne_zero_iff.mpr
    rintro ⟨z,w⟩ hzw
    have hh := (Finset.mem_offDiag.mp hzw).2.2
    change z+w ≠ 0
    change z ≠ w at hh
    omega

namespace Poly

/-- Product over ordered distinct pairs. -/
def original (A : Finset ℕ) : ℕ := ∏ ⟨a,b⟩ ∈ A.offDiag, (a + b)

lemma normalized (A : Finset ℕ) (h : 2 ≤ A.card) :
    ∃ B : Finset ℕ, A.card ≤ B.card + 1 ∧
      (∀ b ∈ B, 0 < b) ∧
      (∀ p : ℕ, p.Prime → ∃ b ∈ B, ¬ p ∣ b) ∧
      (∀ a ∈ B, ∀ b ∈ B, a ≠ b → (a+b).primeFactors ⊆ (original A).primeFactors) :=
  normalize_for_add_factors A h

end Poly

end Erdos126
