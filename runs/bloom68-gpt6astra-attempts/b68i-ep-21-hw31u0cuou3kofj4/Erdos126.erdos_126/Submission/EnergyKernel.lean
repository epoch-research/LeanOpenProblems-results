import Submission.Basic

/-! The finite signed-residue kernel and its explicit sum-of-squares certificate. -/

namespace Erdos126

/-- The signed kernel for equality and antipodal equality in a finite abelian group. -/
noncomputable def antipodalKernel {G : Type*} [AddCommGroup G] [DecidableEq G] (a b : G) : ℝ :=
  (if a = b then 1 else 0) - (if a = -b then 1 else 0)

/-- Twice the signed kernel is a Gram kernel. Self-opposite residues cancel. -/
lemma antipodalKernel_gram {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] (a b : G) :
    (∑ z : G, ((if a = z then (1 : ℝ) else 0) - (if -a = z then 1 else 0)) *
      ((if b = z then (1 : ℝ) else 0) - (if -b = z then 1 else 0))) =
      2 * antipodalKernel a b := by
  classical
  simp only [mul_sub, sub_mul, Finset.sum_sub_distrib]
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  have hneg : (b = -a) ↔ (a = -b) := by
    constructor <;> intro h <;> simp [h]
  simp only [neg_eq_iff_eq_neg, neg_neg, (eq_comm : b = a ↔ a = b), hneg]
  unfold antipodalKernel
  ring

/-- Positivity of the signed kernel on any finite collection of group elements. -/
lemma antipodalKernel_sum_nonneg {ι G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (C : Finset ι) (f : ι → G) :
    0 ≤ ∑ a ∈ C, ∑ b ∈ C, antipodalKernel (f a) (f b) := by
  classical
  let v : ι → G → ℝ := fun a z =>
    (if f a = z then 1 else 0) - (if -(f a) = z then 1 else 0)
  have h : 0 ≤ ∑ z : G, (∑ a ∈ C, v a z) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hid : (∑ z : G, (∑ a ∈ C, v a z) ^ 2) =
      2 * ∑ a ∈ C, ∑ b ∈ C, antipodalKernel (f a) (f b) := by
    simp_rw [pow_two, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_comm (s := Finset.univ)]
    simp_rw [show ∀ a b, (∑ z : G, v a z * v b z) =
      2 * antipodalKernel (f a) (f b) from fun a b => antipodalKernel_gram (f a) (f b)]
  rw [hid] at h
  linarith

/-- Equality minus opposite equality modulo `q`. -/
def signedResidueKernel (q a b : ℕ) : ℝ :=
  (if a ≡ b [MOD q] then 1 else 0) - (if q ∣ a + b then 1 else 0)

lemma signedResidueKernel_eq_antipodalKernel (q a b : ℕ) :
    signedResidueKernel q a b = antipodalKernel (a : ZMod q) (b : ZMod q) := by
  classical
  have hn : (a : ZMod q) = -(b : ZMod q) ↔ q ∣ a + b := by
    rw [← add_eq_zero_iff_eq_neg, ← Nat.cast_add, ZMod.natCast_eq_zero_iff]
  simp only [signedResidueKernel, antipodalKernel, ZMod.natCast_eq_natCast_iff, hn]

/-- The signed-residue energy of an arbitrary finite set is nonnegative. -/
lemma signedResidueKernel_sum_nonneg (C : Finset ℕ) {q : ℕ} (hq : q ≠ 0) :
    0 ≤ ∑ a ∈ C, ∑ b ∈ C, signedResidueKernel q a b := by
  let : NeZero q := ⟨hq⟩
  simp_rw [signedResidueKernel_eq_antipodalKernel]
  exact antipodalKernel_sum_nonneg C (fun a => (a : ZMod q))

lemma signedResidueKernel_le_one (q a b : ℕ) : signedResidueKernel q a b ≤ 1 := by
  unfold signedResidueKernel
  split_ifs <;> norm_num

/-- Opposite residues to the same non-self-opposite center have kernel one. -/
lemma signedResidueKernel_eq_one {q x a b : ℕ}
    (ha : q ∣ x + a) (hb : q ∣ x + b) (hx : ¬q ∣ 2 * x) :
    signedResidueKernel q a b = 1 := by
  have heq : a ≡ b [MOD q] :=
    (ha.modEq_zero_nat.trans hb.modEq_zero_nat.symm).add_left_cancel' x
  have hne : ¬q ∣ a + b := by
    intro hab
    apply hx
    have h : q ∣ (2 * x) + (a + b) := by
      convert Nat.dvd_add ha hb using 1; omega
    exact (Nat.dvd_add_iff_left hab).mpr h
  simp [signedResidueKernel, heq, hne]

/-- Congruence can be written as divisibility of the nonnegative distance. -/
lemma modEq_iff_dvd_natDist (q a b : ℕ) : a ≡ b [MOD q] ↔ q ∣ Nat.dist a b := by
  rcases le_total a b with hab | hba
  · rw [Nat.dist_eq_sub_of_le hab, Nat.modEq_iff_dvd' hab]
  · rw [Nat.dist_eq_sub_of_le_right hba, Nat.ModEq.comm, Nat.modEq_iff_dvd' hba]

/-- Every pair in a single nonself opposite residue class contributes one. -/
lemma signedResidueKernel_sum_eq_card_sq (C : Finset ℕ) {q x : ℕ}
    (hclass : ∀ a ∈ C, q ∣ x + a) (hx : ¬q ∣ 2 * x) :
    (∑ a ∈ C, ∑ b ∈ C, signedResidueKernel q a b) = (C.card : ℝ) ^ 2 := by
  calc
    (∑ a ∈ C, ∑ b ∈ C, signedResidueKernel q a b) = ∑ _a ∈ C, ∑ _b ∈ C, (1 : ℝ) := by
      apply Finset.sum_congr rfl
      intro a ha
      apply Finset.sum_congr rfl
      intro b hb
      exact signedResidueKernel_eq_one (hclass a ha) (hclass b hb) hx
    _ = (C.card : ℝ) ^ 2 := by simp [pow_two]

/-- All levels strictly above `v_p(2*x)` and at most `e` contribute a full
square of the class cardinality. The other levels have nonnegative energy. -/
lemma signedResidueKernel_levels_lower_bound (C : Finset ℕ) {p x e N : ℕ}
    (hp : p.Prime) (hx : 0 < x) (heN : e ≤ N)
    (hclass : ∀ a ∈ C, p ^ e ∣ x + a) :
    (C.card : ℝ) ^ 2 * ((e - padicValNat p (2 * x) : ℕ) : ℝ) ≤
      ∑ r ∈ Finset.Icc 1 N, ∑ a ∈ C, ∑ b ∈ C, signedResidueKernel (p ^ r) a b := by
  let t := padicValNat p (2 * x)
  have hx0 : 2 * x ≠ 0 := (Nat.mul_pos (by decide) hx).ne'
  have hsub : Finset.Ioc t e ⊆ Finset.Icc 1 N := by
    intro r hr
    simp only [Finset.mem_Ioc] at hr
    simp only [Finset.mem_Icc]
    omega
  have hlevel : ∀ r ∈ Finset.Ioc t e,
      (∑ a ∈ C, ∑ b ∈ C, signedResidueKernel (p ^ r) a b) = (C.card : ℝ) ^ 2 := by
    intro r hr
    obtain ⟨htr, hre⟩ := Finset.mem_Ioc.mp hr
    apply signedResidueKernel_sum_eq_card_sq C
    · intro a ha
      exact (pow_dvd_pow p hre).trans (hclass a ha)
    · rw [Nat.pow_dvd_iff_le_padicValNat hp.ne_one hx0]
      exact Nat.not_le.mpr htr
  calc
    (C.card : ℝ) ^ 2 * ((e - padicValNat p (2 * x) : ℕ) : ℝ) =
        ∑ r ∈ Finset.Ioc t e, (C.card : ℝ) ^ 2 := by
      simp [t, mul_comm]
    _ = ∑ r ∈ Finset.Ioc t e, ∑ a ∈ C, ∑ b ∈ C, signedResidueKernel (p ^ r) a b :=
      Finset.sum_congr rfl fun r hr => (hlevel r hr).symm
    _ ≤ ∑ r ∈ Finset.Icc 1 N, ∑ a ∈ C, ∑ b ∈ C, signedResidueKernel (p ^ r) a b := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hsub
      intro r _ _
      exact signedResidueKernel_sum_nonneg C (pow_ne_zero _ hp.ne_zero)

end Erdos126
