import Submission.Far

/-!
# A diameter bound for sets with smooth pairwise sums

The reduced sum satisfies a multiplicative triangle inequality. Thus a pair
realizing its largest value `M` covers the set by the two far-neighbor sets
at scale `M`. Applying the prime-power class estimate bounds the cardinality
polynomially in the number of primes.
-/

namespace Erdos126

/-- Multiplicative triangle inequality for the reduced sum. -/
theorem normSum_triangle {x y z : ℕ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    normSum x y ≤ normSum x z * normSum y z := by
  have hdiv₁ := Nat.mul_dvd_mul (Nat.gcd_dvd_left x z) (Nat.gcd_dvd_right y z)
  have hdiv₂ := Nat.mul_dvd_mul (Nat.gcd_dvd_right x z) (Nat.gcd_dvd_left y z)
  rw [Nat.mul_comm z y] at hdiv₂
  have hdiv := Nat.dvd_gcd hdiv₁ hdiv₂
  rw [Nat.gcd_mul_right] at hdiv
  have hg := Nat.le_of_dvd (Nat.mul_pos (Nat.gcd_pos_of_pos_left y hx) hz) hdiv
  apply Nat.le_of_mul_le_mul_right (c := x.gcd z * y.gcd z) _
    (Nat.mul_pos (Nat.gcd_pos_of_pos_left z hx) (Nat.gcd_pos_of_pos_left z hy))
  calc
    _ ≤ normSum x y * (x.gcd y * z) := Nat.mul_le_mul_left _ hg
    _ = (x+y)*z := by rw [← Nat.mul_assoc, normSum_mul_gcd]
    _ ≤ (x+z)*(y+z) := by nlinarith
    _ = _ := by rw [← normSum_mul_gcd x z, ← normSum_mul_gcd y z]; ring

/-- The number of positive elements is at most cubic in the number of primes
supporting the off-diagonal reduced sums (when there are at least two elements). -/
theorem card_le_cube (A S : Finset ℕ) (hA : 1 < A.card) (hpos : ∀ x ∈ A, 0 < x)
    (hprime : ∀ p ∈ S, Nat.Prime p)
    (hsupp : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → (normSum x y).primeFactors ⊆ S) :
    A.card ≤ 16 * S.card^3 := by
  have hnonempty : A.offDiag.Nonempty := by
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hA
    exact ⟨(a,b), Finset.mem_offDiag.mpr ⟨ha,hb,hab⟩⟩
  obtain ⟨⟨a,b⟩, hab, hmax⟩ := A.offDiag.exists_max_image (fun u => normSum u.1 u.2) hnonempty
  obtain ⟨ha, hb, hab'⟩ := Finset.mem_offDiag.mp hab
  let M := normSum a b
  have hM : 1 < M := lt_of_lt_of_le (by decide : 1 < 3) <|
    three_le_normSum (hpos _ ha) (hpos _ hb) hab'
  have hdiam (x : ℕ) (hx : x ∈ A) (y : ℕ) (hy : y ∈ A) (hxy : x ≠ y) : normSum x y ≤ M :=
    hmax (x,y) (Finset.mem_offDiag.mpr ⟨hx,hy,hxy⟩)
  let F (v : ℕ) := A.filter fun z => z ≠ v ∧ M ≤ (normSum v z)^2
  have hF (v : ℕ) (hv : v ∈ A) : (F v).card ≤ 8 * S.card^3 :=
    far_bound A S hv hpos hM hprime hdiam hsupp
  have hcover : A ⊆ F a ∪ F b := by
    intro z hz
    rw [Finset.mem_union]
    have hm₂ : M ≤ M^2 := Nat.le_self_pow (by decide) _
    by_cases hza : z = a
    · subst z
      exact Or.inr (Finset.mem_filter.mpr ⟨hz, hab', (normSum_comm b a) ▸ hm₂⟩)
    by_cases hzb : z = b
    · subst z
      exact Or.inl (Finset.mem_filter.mpr ⟨hz, hab'.symm, hm₂⟩)
    have hm : M ≤ normSum a z * normSum b z := normSum_triangle (hpos a ha) (hpos b hb) (hpos z hz)
    rcases le_total (normSum a z) (normSum b z) with hs | hs
    · exact Or.inr (Finset.mem_filter.mpr ⟨hz, hzb,
          (hm.trans (by simpa [sq] using Nat.mul_le_mul_right (normSum b z) hs))⟩)
    · exact Or.inl (Finset.mem_filter.mpr ⟨hz, hza,
          (hm.trans (by simpa [sq] using Nat.mul_le_mul_left (normSum a z) hs))⟩)
  calc
    A.card ≤ (F a ∪ F b).card := Finset.card_le_card hcover
    _ ≤ (F a).card + (F b).card := Finset.card_union_le ..
    _ ≤ 8 * S.card^3 + 8 * S.card^3 := Nat.add_le_add (hF _ ha) (hF _ hb)
    _ = _ := by omega

/-- A uniform cardinality bound for the original (not necessarily positive) set. -/
theorem card_le_addFactors (A : Finset ℕ) :
    A.card ≤ 16 * (∏ ⟨a, b⟩ ∈ A.offDiag, (a + b)).primeFactors.card^3 + 2 := by
  classical
  let P := ∏ u ∈ A.offDiag, (u.1 + u.2)
  let B := A.erase 0
  have hpos (x : ℕ) (hx : x ∈ B) : 0 < x := Nat.pos_of_ne_zero (Finset.mem_erase.mp hx).1
  have hBA : B ⊆ A := Finset.erase_subset ..
  have hcard : A.card ≤ B.card + 1 := by
    by_cases h : 0 ∈ A
    · exact (Finset.card_erase_add_one h).symm.le
    · simp [B, Finset.erase_eq_of_notMem h]
  change A.card ≤ 16 * P.primeFactors.card^3 + 2
  by_cases hc : 1 < B.card
  · have hP : P ≠ 0 := by
      apply Finset.prod_ne_zero_iff.mpr
      rintro ⟨a,b⟩ hab
      have : a ≠ b := (Finset.mem_offDiag.mp hab).2.2
      change a+b ≠ 0
      omega
    have hsupp (x : ℕ) (hx : x ∈ B) (y : ℕ) (hy : y ∈ B) (hxy : x ≠ y) :
        (normSum x y).primeFactors ⊆ P.primeFactors := by
      apply Nat.primeFactors_mono _ hP
      have hmem : (x,y) ∈ A.offDiag := Finset.mem_offDiag.mpr ⟨hBA hx, hBA hy, hxy⟩
      have hdiv := Finset.dvd_prod_of_mem (fun u : ℕ × ℕ => u.1 + u.2) hmem
      exact Dvd.dvd.trans (⟨x.gcd y, (normSum_mul_gcd x y).symm⟩ : normSum x y ∣ x+y) hdiv
    have := card_le_cube B P.primeFactors hc hpos (fun _ hp => Nat.prime_of_mem_primeFactors hp) hsupp
    omega
  · omega

end Erdos126
