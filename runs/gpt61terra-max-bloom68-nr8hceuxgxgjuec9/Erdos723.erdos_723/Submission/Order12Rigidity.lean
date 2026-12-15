import Submission.Order12Lift

/-!
Conditional rigidity for small balanced signed joint-kernel words in a
hypothetical projective plane of order 12.  This does not assert that such a
plane exists or prove the original conjecture.
-/

open Configuration Finset Matrix
open scoped Classical BigOperators
namespace SparseCrossCodeRigidity
set_option maxHeartbeats 0

/-- An integral, zero-sum vector of squared norm two is a difference of
    two distinct coordinate vectors. -/
theorem balanced_energy_two {ι : Type} [Fintype ι] [DecidableEq ι] (y : ι → ℤ)
    (hy0 : ∑ i, y i = 0) (hy2 : ∑ i, (y i)^2 = 2) :
    ∃ p q : ι, p ≠ q ∧
      y = Pi.single p 1 - Pi.single q 1 := by
  classical
  have htr (i : ι) : y i = -1 ∨ y i = 0 ∨ y i = 1 := by
    have hle := Finset.single_le_sum (s := (Finset.univ : Finset ι))
      (f := fun i => (y i)^2) (fun j _ => sq_nonneg (y j)) (Finset.mem_univ i)
    rw [hy2] at hle
    have hlo : -1 ≤ y i := by
      by_contra h
      have hi : y i ≤ -2 := by omega
      nlinarith [sq_nonneg (y i + 2)]
    have hhi : y i ≤ 1 := by
      by_contra h
      have hi : 2 ≤ y i := by omega
      nlinarith [sq_nonneg (y i - 2)]
    omega
  let S : Finset ι := Finset.univ.filter fun i => y i = 1
  let T : Finset ι := Finset.univ.filter fun i => y i = -1
  have hsum : (∑ i, y i) = (S.card : ℤ) - (T.card : ℤ) := by
    calc
      _ = ∑ i, ((if y i = 1 then (1 : ℤ) else 0) -
          (if y i = -1 then (1 : ℤ) else 0)) := by
        apply Finset.sum_congr rfl
        intro i _
        rcases htr i with h | h | h <;> simp [h]
      _ = _ := by
        rw [Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_boole]
  have hnorm : (∑ i, (y i)^2) = (S.card : ℤ) + (T.card : ℤ) := by
    calc
      _ = ∑ i, ((if y i = 1 then (1 : ℤ) else 0) +
          (if y i = -1 then (1 : ℤ) else 0)) := by
        apply Finset.sum_congr rfl
        intro i _
        rcases htr i with h | h | h <;> simp [h]
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_boole, Finset.sum_boole]
  have hs : S.card = 1 := by
    have h : (S.card : ℤ) = 1 := by omega
    exact_mod_cast h
  have ht : T.card = 1 := by
    have h : (T.card : ℤ) = 1 := by omega
    exact_mod_cast h
  obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hs
  obtain ⟨q, hq⟩ := Finset.card_eq_one.mp ht
  have hpy : y p = 1 := by
    have h : p ∈ S := by rw [hp]; simp
    exact (Finset.mem_filter.mp h).2
  have hqy : y q = -1 := by
    have h : q ∈ T := by rw [hq]; simp
    exact (Finset.mem_filter.mp h).2
  have hpq : p ≠ q := by intro h; subst q; omega
  refine ⟨p, q, hpq, ?_⟩
  funext i
  by_cases hip : i = p
  · subst i
    simp [hpy, hpq]
  by_cases hiq : i = q
  · subst i
    simp [hqy, Ne.symm hpq]
  · have hinp : y i ≠ 1 := by
      intro h
      have him : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩
      rw [hp] at him
      exact hip (by simpa using him)
    have hinq : y i ≠ -1 := by
      intro h
      have him : i ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩
      rw [hq] at him
      exact hiq (by simpa using him)
    have hzero : y i = 0 := by rcases htr i with h | h | h <;> omega
    simp [hip, hiq, hzero]

variable {P L : Type} [Membership P L] [Fintype P] [Fintype L]
variable [ProjectivePlane P L]
noncomputable abbrev A : Matrix P L ℤ := SparseCrossCodePlane.A

/-- Every nonzero balanced signed mod-6 line-kernel word of weight less than
42 in an order-12 plane is the difference of two distinct point pencils. -/
theorem small_joint_kernel_pencil_difference
    (horder : ProjectivePlane.order P L = 12)
    (c : L → ℤ) (hc : ∑ l, c l = 0)
    (hsign : ∀ l, c l = -1 ∨ c l = 0 ∨ c l = 1)
    (hjoint : ∀ p, (6 : ℤ) ∣ (A *ᵥ c) p)
    (hsmall : (Finset.univ.filter fun l => c l ≠ 0).card < 42)
    (hnonzero : c ≠ 0) :
    ∃ p q : P, p ≠ q ∧ ∀ l : L,
      c l = (if p ∈ l then 1 else 0) - (if q ∈ l then 1 else 0) := by
  classical
  have hweight : (Finset.univ.filter fun l => c l ≠ 0).card = 24 := by
    rcases SparseCrossCodePlane.small_joint_kernel_weight horder c hc hsign hjoint hsmall with h | h
    · have hz : (Finset.univ.filter fun l => c l ≠ 0) = ∅ := Finset.card_eq_zero.mp h
      have hc0 : c = 0 := by
        funext l
        have hn : l ∉ (Finset.univ.filter fun l => c l ≠ 0) := by rw [hz]; simp
        simpa using hn
      exact (hnonzero hc0).elim
    · exact h
  have h12 := SparseCrossCodePlane.small_joint_kernel_lifts horder c hc hsign hjoint hsmall
  let y : P → ℤ := fun p => Classical.choose (h12 p)
  have hAc : ∀ p, (A *ᵥ c) p = 12 * y p := by
    intro p
    exact Classical.choose_spec (h12 p)
  have hcol : ∀ l : L, ∑ p : P, A p l = 12 + 1 := by
    intro l
    have h := Erdos723IncidenceResearch.incidence_col_sum (P := P) (L := L) (R := ℤ) l
    simpa [A, SparseCrossCodePlane.A, horder] using h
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
  rw [hleft, SparseCrossCode.signed_energy_is_weight c hsign, hweight] at hnorm
  have hy2 : (∑ p, (y p)^2) = 2 := by norm_num at hnorm; omega
  obtain ⟨p, q, hpq, hy⟩ := balanced_energy_two y hy0 hy2
  have hAcvec : A *ᵥ c = (12 : ℤ) • y := by
    ext r
    exact hAc r
  have hvec := Erdos723CouplingArithmetic.matrix_transpose_mulVec A 12 hgram c
  rw [hAcvec, Matrix.mulVec_smul] at hvec
  have hyc : Aᵀ *ᵥ y = c := by
    funext l
    have h := congrFun hvec l
    simp only [Pi.smul_apply, smul_eq_mul, hc, add_zero] at h
    omega
  refine ⟨p, q, hpq, ?_⟩
  intro l
  have h := congrFun hyc l
  rw [hy, Matrix.mulVec_sub, Matrix.mulVec_single, Matrix.mulVec_single] at h
  simpa [A, SparseCrossCodePlane.A, Erdos723IncidenceResearch.incidence] using h.symm

/-- A version of the same result including the zero word. -/
theorem small_joint_kernel_classification
    (horder : ProjectivePlane.order P L = 12)
    (c : L → ℤ) (hc : ∑ l, c l = 0)
    (hsign : ∀ l, c l = -1 ∨ c l = 0 ∨ c l = 1)
    (hjoint : ∀ p, (6 : ℤ) ∣ (A *ᵥ c) p)
    (hsmall : (Finset.univ.filter fun l => c l ≠ 0).card < 42) :
    c = 0 ∨ ∃ p q : P, p ≠ q ∧ ∀ l : L,
      c l = (if p ∈ l then 1 else 0) - (if q ∈ l then 1 else 0) := by
  classical
  by_cases hn : c = 0
  · exact Or.inl hn
  · exact Or.inr (small_joint_kernel_pencil_difference horder c hc hsign hjoint hsmall hn)

end SparseCrossCodeRigidity
