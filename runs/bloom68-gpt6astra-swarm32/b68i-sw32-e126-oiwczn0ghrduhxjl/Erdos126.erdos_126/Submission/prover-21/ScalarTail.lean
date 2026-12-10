import Submission.TailValuation
import Submission.CauchyDeterminant
import Submission.EssentialLocal
import Submission.LcmHeight

/-!
# An essential-star prime-power tail bound

The exact reduced denominators of an integer Cauchy matrix omit the star prime.
Its determinant has quadratic prime divisibility and only linear denominator cost.
-/

set_option autoImplicit false

namespace Erdos126Tail

open scoped BigOperators

lemma rat_mul_nat_integral {u : ℚ} {Q : ℕ} (h : u.den ∣ Q) :
    ∃ z : ℤ, (Q : ℚ) * u = z := by
  obtain ⟨k, rfl⟩ := h
  refine ⟨(k : ℤ) * u.num, ?_⟩
  push_cast
  calc
    (u.den : ℚ) * k * u = (k : ℚ) * ((u.den : ℚ) * u) := by ring
    _ = (k : ℚ) * u.num := by rw [Rat.den_mul_eq_num]

lemma normalized_den (a b : ℕ) (hab : a + b ≠ 0) :
    (2 * (a : ℚ) / ((a : ℚ) + b)).den =
      (a + b) / Nat.gcd (a + b) (Nat.dist a b) := by
  have hh : (a : ℚ) + b ≠ 0 := by exact_mod_cast hab
  have he : 2 * (a : ℚ) / ((a : ℚ) + b) =
      ((a : ℚ) - b) / ((a : ℚ) + b) + 1 := by
    field_simp
    ring
  rw [he, Rat.add_ofNat_den]
  exact Erdos126Local.ratio_den_eq a b hab

lemma integral_det {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ)
    (hA : ∀ i j, ∃ z : ℤ, A i j = z) :
    ∃ z : ℤ, A.det = z := by
  classical
  choose B hB using hA
  refine ⟨Matrix.det B, ?_⟩
  have hm : (Int.castRingHom ℚ).mapMatrix B = A := by
    ext i j
    exact (hB i j).symm
  have hd := (Int.castRingHom ℚ).map_det B
  rw [hm] at hd
  exact hd.symm

/-- Indexed form of the essential-star tail estimate. -/
theorem indexed_essential_tail {n b p e M : ℕ} (x : Fin n → ℕ) (S : Finset ℕ)
    (hn : 2 ≤ n) (hp : p.Prime) (hpS : p ∈ S) (hb : 0 < b) (he : 0 < e)
    (hx : ∀ i, 0 < x i) (hM : ∀ i, x i ≤ M) (hinj : Function.Injective x)
    (hS : ∀ i j, i ≠ j → (x i + x j).primeFactors ⊆ S)
    (hstar : ∀ i, e ≤ padicValNat p
      ((b + x i) / Nat.gcd (b + x i) (Nat.dist b (x i)))) :
    (p ^ e) ^ (n - 1) ≤ (2 * M) ^ (S.card - 1) := by
  classical
  let P : Finset (Fin n × Fin n) := Finset.univ.offDiag
  let q : Fin n × Fin n → ℕ := fun ij =>
    (x ij.1 + x ij.2) / Nat.gcd (x ij.1 + x ij.2) (Nat.dist (x ij.1) (x ij.2))
  let Q : ℕ := P.lcm q
  have hqpos : ∀ ij ∈ P, 0 < q ij := by
    intro ij _
    exact Nat.div_gcd_pos_of_pos_left _ (Nat.add_pos_left (hx ij.1) _)
  have hqne : ∀ ij ∈ P, q ij ≠ 0 := fun ij hij => (hqpos ij hij).ne'
  have hQ : 0 < Q := Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr hqne)
  have hleaf : ∀ i j, i ≠ j →
      (e : ℤ) ≤ padicValRat p (((x i : ℚ) - x j) / ((x i : ℚ) + x j)) ∧
      ¬ p ∣ q (i, j) := by
    intro i j hij
    exact Erdos126Local.essential_star_transfer hp hb (hx i) (hx j)
      (hinj.ne hij) he (hstar i) (hstar j)
  have hqnot : ∀ ij ∈ P, ¬ p ∣ q ij := by
    intro ij hij
    exact (hleaf ij.1 ij.2 (Finset.mem_offDiag.mp hij).2.2).2
  have hpQ : ¬ p ∣ Q := Erdos126Height.prime_not_dvd_lcm P q hp hqne hqnot
  have hqle : ∀ ij ∈ P, q ij ≤ 2 * M := by
    intro ij _
    exact (Nat.div_le_self _ _).trans (by have := hM ij.1; have := hM ij.2; omega)
  have hqsupport : ∀ ij ∈ P, (q ij).primeFactors ⊆ S := by
    intro ij hij
    have hdiv : q ij ∣ x ij.1 + x ij.2 := by
      exact ⟨Nat.gcd (x ij.1 + x ij.2) (Nat.dist (x ij.1) (x ij.2)),
        (Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)).symm⟩
    exact (Nat.primeFactors_mono hdiv (by have := hx ij.1; omega)).trans
      (hS ij.1 ij.2 (Finset.mem_offDiag.mp hij).2.2)
  have hMpos : 0 < M := (hx ⟨0, by omega⟩).trans_le (hM ⟨0, by omega⟩)
  have hQH : Q ≤ (2 * M) ^ (S.card - 1) :=
    Erdos126Height.lcm_le_height_pow_support_card_sub_one P q S hpS (by omega)
      hqne hqle hqsupport hqnot
  let xr : Fin n → ℚ := fun i => x i
  have hxr : ∀ i, 0 < xr i := fun i => by
    dsimp [xr]
    exact_mod_cast hx i
  have hxr_inj : Function.Injective xr := by
    intro i j hij
    apply hinj
    dsimp [xr] at hij
    exact_mod_cast hij
  let A : Matrix (Fin n) (Fin n) ℚ := fun i j => (Q : ℚ) * (2 * xr i / (xr i + xr j))
  have hAint : ∀ i j, ∃ z : ℤ, A i j = z := by
    intro i j
    by_cases hij : i = j
    · subst j
      refine ⟨Q, ?_⟩
      dsimp [A]
      have hz : xr i + xr i ≠ 0 := (add_pos (hxr i) (hxr i)).ne'
      rw [two_mul, div_self hz, mul_one]
      norm_cast
    · apply rat_mul_nat_integral
      rw [normalized_den (x i) (x j) (by have := hx i; omega)]
      change q (i, j) ∣ P.lcm q
      apply Finset.dvd_lcm
      exact Finset.mem_offDiag.mpr ⟨Finset.mem_univ i, Finset.mem_univ j, hij⟩
  have hbds := Erdos126Cauchy.det_scaled_normalized_bounds xr (Q : ℚ)
    hxr hxr_inj hn (by exact_mod_cast hQ)
  apply Erdos126TailVal.tail_bound_filtered_of_int hn hp hQ
    (integral_det A hAint) hbds.1 hbds.2.le hQH
  · intro i j hij
    refine ⟨div_ne_zero (sub_ne_zero.mpr (hxr_inj.ne (ne_of_lt hij)))
      ((add_pos (hxr i) (hxr j)).ne'), ?_⟩
    exact (hleaf i j (ne_of_lt hij)).1
  · exact hpQ
  · exact Erdos126Cauchy.det_scaled_normalized_of_pos xr (Q : ℚ) hxr

/-- Finite-set form, with exactly the internal full-support hypothesis needed by the determinant. -/
theorem essential_tail (T S : Finset ℕ) {b p e M : ℕ}
    (hcard : 2 ≤ T.card) (hp : p.Prime) (hpS : p ∈ S) (hb : 0 < b) (he : 0 < e)
    (hpos : ∀ x ∈ T, 0 < x) (hbound : ∀ x ∈ T, x ≤ M)
    (hsupport : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → (x + y).primeFactors ⊆ S)
    (hstar : ∀ x ∈ T, e ≤ padicValNat p
      ((b + x) / Nat.gcd (b + x) (Nat.dist b x))) :
    (p ^ e) ^ (T.card - 1) ≤ (2 * M) ^ (S.card - 1) := by
  classical
  let f : Fin T.card → ℕ := fun i => ((T.equivFin).symm i).val
  have hfmem (i : Fin T.card) : f i ∈ T := ((T.equivFin).symm i).property
  have hfinj : Function.Injective f := by
    intro i j hij
    apply (T.equivFin).symm.injective
    exact Subtype.ext hij
  apply indexed_essential_tail f S hcard hp hpS hb he
    (fun i => hpos (f i) (hfmem i)) (fun i => hbound (f i) (hfmem i)) hfinj
  · intro i j hij
    exact hsupport (f i) (hfmem i) (f j) (hfmem j) (hfinj.ne hij)
  · intro i
    exact hstar (f i) (hfmem i)

end Erdos126Tail
