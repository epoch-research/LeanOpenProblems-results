import Submission.HalfOrderCore
import Submission.BinaryDual
import Submission.Incidence

/-!
For an arbitrary order-12 plane, a balanced signed joint binary/ternary
line-kernel word of weight below 42 lifts to the full-order kernel.  This
conditional result is not a proof that such a plane does or does not exist.
-/
open Configuration Finset Matrix
open scoped Classical BigOperators
namespace SparseCrossCodePlane
set_option maxHeartbeats 0

variable {P L : Type} [Membership P L] [Fintype P] [Fintype L]
variable [ProjectivePlane P L]
noncomputable abbrev A : Matrix P L ℤ := Erdos723IncidenceResearch.incidence (P := P) (L := L) ℤ

lemma line_sum (x : P → ℤ) (l : L) :
    (Aᵀ *ᵥ x) l = ∑ p ∈ Finset.univ.filter (fun p : P => p ∈ l), x p := by
  classical
  simp [A, Erdos723IncidenceResearch.incidence,
    Matrix.mulVec, dotProduct, Finset.sum_filter]

/-- The exact binary/ternary small-weight lift for any hypothetical
order-12 plane.  The primal and line-coordinate codes are not identified. -/
theorem small_joint_kernel_lifts
    (horder : ProjectivePlane.order P L = 12)
    (c : L → ℤ) (hc : ∑ l, c l = 0)
    (hsign : ∀ l, c l = -1 ∨ c l = 0 ∨ c l = 1)
    (hjoint : ∀ p, (6 : ℤ) ∣ (A *ᵥ c) p)
    (hsmall : (Finset.univ.filter fun l => c l ≠ 0).card < 42) :
    ∀ p, (12 : ℤ) ∣ (A *ᵥ c) p := by
  classical
  let y : P → ℤ := fun p => Classical.choose (hjoint p)
  have hAc : ∀ p, (A *ᵥ c) p = 6 * y p := by
    intro p
    exact Classical.choose_spec (hjoint p)
  have hgram : (A (P := P) (L := L))ᵀ * (A (P := P) (L := L)) =
      12 • (1 : Matrix L L ℤ) + Matrix.of (fun _ _ => 1) := by
    ext l m
    have h := Erdos723IncidenceResearch.dual_gram_entry
      (P := P) (L := L) (R := ℤ) l m
    simp only [Matrix.mul_apply, Matrix.transpose_apply] at h
    change (∑ p : P, Erdos723IncidenceResearch.incidence (P := P) (L := L) ℤ p l *
      Erdos723IncidenceResearch.incidence (P := P) (L := L) ℤ p m) = _
    rw [h]
    simp only [horder, Nat.cast_ofNat, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply]
    by_cases hlm : l = m
    · subst m
      simp
    · simp [hlm]
  have hfactor : (A (P := P) (L := L))ᵀ *ᵥ ((A (P := P) (L := L)) *ᵥ c) =
      fun l : L => 6 * (((A (P := P) (L := L))ᵀ *ᵥ y) l) := by
    have hh : ((A (P := P) (L := L)) *ᵥ c) = fun p => 6 * y p := funext hAc
    rw [hh]
    ext l
    calc
      ((A (P := P) (L := L))ᵀ *ᵥ (fun p => 6 * y p)) l =
          ∑ p, (((A (P := P) (L := L))ᵀ) l p) * (6 * y p) := rfl
      _ = ∑ p, 6 * ((((A (P := P) (L := L))ᵀ) l p) * y p) := by
        apply Finset.sum_congr rfl
        intro p _
        ring
      _ = 6 * (((A (P := P) (L := L))ᵀ *ᵥ y) l) := by
        change (∑ p : P, 6 * ((A (P := P) (L := L)) p l * y p)) =
          6 * (∑ p : P, (A (P := P) (L := L)) p l * y p)
        simp only [Finset.mul_sum]
  have hvec := Erdos723CouplingArithmetic.matrix_transpose_mulVec A 12 hgram c
  rw [hfactor, hc] at hvec
  have horth : ∀ l : L, (2 : ℤ) ∣
      ∑ p ∈ Finset.univ.filter (fun p : P => p ∈ l), y p := by
    intro l
    have hh := congrFun hvec l
    simp only [add_zero] at hh
    have he : (Aᵀ *ᵥ y) l = 2 * c l := by nlinarith
    rw [← line_sum]
    rw [he]
    exact ⟨c l, rfl⟩
  have hmin : (Finset.univ.filter fun p => ¬ (2 : ℤ) ∣ y p).Nonempty →
      14 ≤ (Finset.univ.filter fun p => ¬ (2 : ℤ) ∣ y p).card := by
    intro hne
    have h := SparseCrossCodeBinary.odd_support_minimum y horth hne
    simpa [horder] using h
  exact SparseCrossCode.gram12_small_signed_relation_lifts
    A c y hgram hc hsign hAc hmin hsmall

/-- A balanced integer vector has even squared norm. -/
lemma balanced_norm_even {ι : Type} [Fintype ι] (x : ι → ℤ)
    (hx : ∑ i, x i = 0) : (2 : ℤ) ∣ ∑ i, (x i) ^ 2 := by
  classical
  have ht (i : ι) : (2 : ℤ) ∣ (x i) ^ 2 - x i := by
    have h := Int.two_dvd_mul_add_one (x i - 1)
    convert h using 1 <;> ring
  have hs : (2 : ℤ) ∣ ∑ i, ((x i) ^ 2 - x i) := by
    exact Finset.dvd_sum fun i _ => ht i
  simpa [Finset.sum_sub_distrib, hx] using hs

/-- In an order-12 plane, a balanced signed joint binary/ternary relation
of weight less than 42 has weight zero or 24. -/
theorem small_joint_kernel_weight
    (horder : ProjectivePlane.order P L = 12)
    (c : L → ℤ) (hc : ∑ l, c l = 0)
    (hsign : ∀ l, c l = -1 ∨ c l = 0 ∨ c l = 1)
    (hjoint : ∀ p, (6 : ℤ) ∣ (A *ᵥ c) p)
    (hsmall : (Finset.univ.filter fun l => c l ≠ 0).card < 42) :
    (Finset.univ.filter fun l => c l ≠ 0).card = 0 ∨
    (Finset.univ.filter fun l => c l ≠ 0).card = 24 := by
  classical
  have h12 := small_joint_kernel_lifts horder c hc hsign hjoint hsmall
  let y : P → ℤ := fun p => Classical.choose (h12 p)
  have hAc : ∀ p, (A *ᵥ c) p = 12 * y p := by
    intro p
    exact Classical.choose_spec (h12 p)
  have hcol : ∀ l : L, ∑ p : P, A p l = 12 + 1 := by
    intro l
    have h := Erdos723IncidenceResearch.incidence_col_sum (P := P) (L := L) (R := ℤ) l
    simpa [A, horder] using h
  have hy0 : (∑ p, y p) = 0 := by
    have h := Erdos723CouplingArithmetic.matrix_sum_mulVec A 12 hcol c
    rw [hc] at h
    simp only [mul_zero] at h
    have heq : (∑ p, (A *ᵥ c) p) = 12 * ∑ p, y p := by
      simp_rw [hAc]
      rw [Finset.mul_sum]
    rw [heq] at h
    omega
  have hgram : (A (P := P) (L := L))ᵀ * A =
      12 • (1 : Matrix L L ℤ) + Matrix.of (fun _ _ => 1) := by
    ext l m
    have h := Erdos723IncidenceResearch.dual_gram_entry
      (P := P) (L := L) (R := ℤ) l m
    simp only [Matrix.mul_apply, Matrix.transpose_apply] at h
    change (∑ p : P, Erdos723IncidenceResearch.incidence (P := P) (L := L) ℤ p l *
      Erdos723IncidenceResearch.incidence (P := P) (L := L) ℤ p m) = _
    rw [h]
    simp only [horder, Nat.cast_ofNat, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply]
    by_cases hlm : l = m
    · subst m
      simp
    · simp [hlm]
  have hnorm := Erdos723CouplingArithmetic.matrix_norm_mulVec A 12 hgram c
  rw [hc] at hnorm
  simp only [zero_pow (by norm_num : (2 : ℕ) ≠ 0), add_zero] at hnorm
  have hleft : (∑ p, (A *ᵥ c) p ^ 2) = 144 * ∑ p, (y p) ^ 2 := by
    simp_rw [hAc, mul_pow]
    norm_num
    rw [Finset.mul_sum]
  rw [hleft] at hnorm
  have henergy : (∑ l, (c l) ^ 2) = 12 * ∑ p, (y p) ^ 2 := by nlinarith
  obtain ⟨k, hk⟩ := balanced_norm_even y hy0
  have hdiv : (24 : ℤ) ∣ ∑ l, (c l) ^ 2 := by
    rw [henergy, hk]
    exact ⟨k, by ring⟩
  rw [SparseCrossCode.signed_energy_is_weight c hsign] at hdiv
  have hdiv' : 24 ∣ (Finset.univ.filter fun l => c l ≠ 0).card := by
    exact_mod_cast hdiv
  obtain ⟨j, hj⟩ := hdiv'
  omega

end SparseCrossCodePlane
