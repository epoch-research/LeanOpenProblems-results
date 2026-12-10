import Submission.ValuationDefs
import Submission.KernelBound
import Submission.ValuationKernelArithmetic

/-!
# The local prime-adic positive semidefinite kernels

For distinct positive natural numbers and a prime `p`, the signed difference/sum
valuation extends to a positive semidefinite real kernel. A diagonal sign switch
makes every entry nonnegative and gives the absolute values off the diagonal.
Both kernels have a constant diagonal bounded by any nonnegative uniform bound
on the absolute off-diagonal entries.

The construction sums equality-block kernels. A label records the valuation of
the original number and the residue of its oriented prime-free unit modulo a
prime power. The maximum off-diagonal exponent bounds the number of levels.
The empty and singleton index types are included.
-/

namespace Erdos126
namespace ValuationKernelAux

noncomputable section

/-- A rank-one Gram kernel is positive semidefinite. -/
lemma kernelPSD_rankOne {I : Type*} [Fintype I] (f : I → ℝ) :
    KernelPSD (fun i j => f i * f j) := by
  intro v
  have heq : kernelQuadraticForm (fun i j => f i * f j) v =
      (∑ i, v i * f i) ^ 2 := by
    rw [pow_two, Finset.sum_mul_sum]
    unfold kernelQuadraticForm
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    ring
  rw [heq]
  exact sq_nonneg _

/-- Equality of arbitrary labels gives a positive semidefinite block kernel. -/
lemma kernelPSD_eq {I J : Type*} [Fintype I] [DecidableEq J] (f : I → J) :
    KernelPSD (fun i j => if f i = f j then 1 else 0) := by
  classical
  let : Fintype (Set.range f) := Fintype.ofFinite _
  have hK := kernelPSD_sum (P := Set.range f)
    (K := fun t i j => (if f i = t.val then (1 : ℝ) else 0) *
      (if f j = t.val then (1 : ℝ) else 0))
    (fun t => kernelPSD_rankOne (fun i => if f i = t.val then (1 : ℝ) else 0))
  have heq (i j : I) :
      (∑ t : Set.range f, (if f i = t.val then (1 : ℝ) else 0) *
        (if f j = t.val then (1 : ℝ) else 0)) =
      (if f i = f j then 1 else 0) := by
    rw [Finset.sum_eq_single (⟨f i, ⟨i, rfl⟩⟩ : Set.range f)]
    · simp [eq_comm]
    · intro t ht hne
      have hh : f i ≠ t.val := fun he => hne (Subtype.ext he.symm)
      simp [hh]
    · simp
  simpa only [heq] using hK

/-- Nonnegative real scaling preserves positive semidefiniteness. -/
lemma kernelPSD_mul_const {I : Type*} [Fintype I] {K : I → I → ℝ}
    (hK : KernelPSD K) {c : ℝ} (hc : 0 ≤ c) :
    KernelPSD (fun i j => K i j * c) := by
  intro v
  have heq : kernelQuadraticForm (fun i j => K i j * c) v =
      kernelQuadraticForm K v * c := by
    simp only [kernelQuadraticForm, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    ring
  rw [heq]
  exact mul_nonneg (hK v) hc

/-- Counting the active levels below a bounded natural exponent. -/
lemma sum_fin_ite_lt {D t : ℕ} (ht : t ≤ D) :
    (∑ k : Fin D, if (k : ℕ) < t then (1 : ℝ) else 0) = t := by
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => if k < t then (1 : ℝ) else 0) D,
    Finset.sum_boole]
  have hs : (Finset.range D).filter (fun k => k < t) = Finset.range t := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  simp [hs]

/-- The unsigned kernel obtained by summing the first `D` congruence levels. -/
def unsignedKernel (p D a b : ℕ) : ℝ :=
  (∑ k : Fin D, if levelLabel p k a = levelLabel p k b then (1 : ℝ) else 0) *
    Real.log p

lemma unsignedKernel_psd {I : Type*} [Fintype I] {p : ℕ} (hp : p.Prime)
    (a : I → ℕ) (D : ℕ) : KernelPSD (fun i j => unsignedKernel p D (a i) (a j)) := by
  apply kernelPSD_mul_const
    (kernelPSD_sum (fun k : Fin D => kernelPSD_eq (fun i => levelLabel p k (a i))))
    (prime_log_pos hp).le

lemma unsignedKernel_symm (p D a b : ℕ) :
    unsignedKernel p D a b = unsignedKernel p D b a := by
  unfold unsignedKernel
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  simp only [eq_comm]

lemma unsignedKernel_nonneg {p : ℕ} (hp : p.Prime) (D a b : ℕ) :
    0 ≤ unsignedKernel p D a b := by
  apply mul_nonneg _ (prime_log_pos hp).le
  exact Finset.sum_nonneg fun k _ => by split <;> norm_num

@[simp] lemma unsignedKernel_self (p D a : ℕ) :
    unsignedKernel p D a a = (D : ℝ) * Real.log p := by
  simp [unsignedKernel]

lemma unsignedKernel_value {p a b D : ℕ} (hp : p.Prime)
    (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) (hD : localExponent p a b ≤ D) :
    unsignedKernel p D a b = (localExponent p a b : ℝ) * Real.log p := by
  unfold unsignedKernel
  simp_rw [levelLabel_eq_iff hp ha hb hab]
  rw [sum_fin_ite_lt hD]

end
end ValuationKernelAux

/-- A bounded local valuation kernel and its nonnegative diagonal sign switch. -/
structure ValuationKernelData {I : Type*} [Fintype I]
    (p : ℕ) (a : I → ℕ) (M : ℝ) where
  K : I → I → ℝ
  H : I → I → ℝ
  s : I → ℝ
  K_psd : KernelPSD K
  sign_cases : ∀ i, s i = 1 ∨ s i = -1
  H_eq_switch : ∀ i j, H i j = s i * K i j * s j
  H_symm : ∀ i j, H i j = H j i
  H_nonneg : ∀ i j, 0 ≤ H i j
  K_diag_le : ∀ i, K i i ≤ M
  K_offdiag : ∀ i j, i ≠ j → K i j = pairValuationLog p (a i) (a j)
  H_offdiag : ∀ i j, i ≠ j → H i j = |pairValuationLog p (a i) (a j)|

namespace ValuationKernelData

variable {I : Type*} [Fintype I] {p : ℕ} {a : I → ℕ} {M : ℝ}

lemma sign_sq (d : ValuationKernelData p a M) (i : I) : (d.s i) ^ 2 = 1 := by
  rcases d.sign_cases i with h | h <;> rw [h] <;> norm_num

lemma H_psd (d : ValuationKernelData p a M) : KernelPSD d.H := by
  have h := kernelPSD_diagonal_switch d.K_psd d.s
  simpa only [← d.H_eq_switch] using h

lemma H_diag_eq (d : ValuationKernelData p a M) (i : I) : d.H i i = d.K i i := by
  rw [d.H_eq_switch]
  calc
    _ = (d.s i) ^ 2 * d.K i i := by ring
    _ = d.K i i := by rw [d.sign_sq, one_mul]

lemma H_diag_le (d : ValuationKernelData p a M) (i : I) : d.H i i ≤ M := by
  rw [d.H_diag_eq]
  exact d.K_diag_le i

end ValuationKernelData

open ValuationKernelAux in
/--
The local arithmetic kernel lemma. The two kernels have the prescribed signed
and absolute off-diagonal entries, and their diagonals are bounded by `M`.
-/
theorem valuationKernelData_nonempty {I : Type*} [Fintype I]
    (a : I → ℕ) (ha_inj : Function.Injective a) (ha_pos : ∀ i, 0 < a i)
    (p : ℕ) (hp : p.Prime) (M : ℝ) (hM : 0 ≤ M)
    (hbound : ∀ i j, i ≠ j → |pairValuationLog p (a i) (a j)| ≤ M) :
    Nonempty (ValuationKernelData p a M) := by
  classical
  let D : ℕ := (Finset.univ : Finset (I × I)).sup
    (fun ij => localExponent p (a ij.1) (a ij.2))
  have hle (i j : I) : localExponent p (a i) (a j) ≤ D :=
    Finset.le_sup (f := fun ij : I × I => localExponent p (a ij.1) (a ij.2))
      (Finset.mem_univ (i, j))
  have hD : (D : ℝ) * Real.log p ≤ M := by
    dsimp only [D]
    refine Finset.sup_induction
      (p := fun d : ℕ => (d : ℝ) * Real.log p ≤ M) ?_ ?_ ?_
    · simpa using hM
    · intro d hd e he
      change ((max d e : ℕ) : ℝ) * Real.log p ≤ M
      rcases le_total d e with h | h
      · simpa only [max_eq_right h] using he
      · simpa only [max_eq_left h] using hd
    · rintro ⟨i, j⟩ _
      by_cases hij : i = j
      · subst j
        simpa using hM
      · rw [← abs_pairValuationLog_eq_localExponent hp (ha_pos i) (ha_pos j)
          (fun h => hij (ha_inj h))]
        exact hbound i j hij
  let H : I → I → ℝ := fun i j => unsignedKernel p D (a i) (a j)
  let s : I → ℝ := fun i => unitSign p (a i)
  let K : I → I → ℝ := fun i j => s i * H i j * s j
  have hHpsd : KernelPSD H := unsignedKernel_psd hp a D
  have hs (i : I) : (s i) ^ 2 = 1 := unitSign_sq p (a i)
  have hHvalue (i j : I) (hij : i ≠ j) :
      H i j = (localExponent p (a i) (a j) : ℝ) * Real.log p :=
    unsignedKernel_value hp (ha_pos i) (ha_pos j) (fun h => hij (ha_inj h)) (hle i j)
  refine ⟨{
    K := K
    H := H
    s := s
    K_psd := kernelPSD_diagonal_switch hHpsd s
    sign_cases := fun i => unitSign_cases p (a i)
    H_eq_switch := ?_
    H_symm := fun i j => unsignedKernel_symm p D (a i) (a j)
    H_nonneg := fun i j => unsignedKernel_nonneg hp D (a i) (a j)
    K_diag_le := ?_
    K_offdiag := ?_
    H_offdiag := ?_
  }⟩
  · intro i j
    change H i j = s i * (s i * H i j * s j) * s j
    calc
      H i j = (s i) ^ 2 * (s j) ^ 2 * H i j := by rw [hs i, hs j]; ring
      _ = _ := by ring
  · intro i
    calc
      K i i = (s i) ^ 2 * H i i := by dsimp only [K]; ring
      _ = (D : ℝ) * Real.log p := by rw [hs i, one_mul]; exact unsignedKernel_self p D (a i)
      _ ≤ M := hD
  · intro i j hij
    dsimp only [K]
    rw [hHvalue i j hij]
    exact (pairValuationLog_eq_localExponent hp (ha_pos i) (ha_pos j)
      (fun h => hij (ha_inj h))).symm
  · intro i j hij
    rw [hHvalue i j hij]
    exact (abs_pairValuationLog_eq_localExponent hp (ha_pos i) (ha_pos j)
      (fun h => hij (ha_inj h))).symm

/-- An unbundled form of `valuationKernelData_nonempty`. -/
theorem exists_valuationKernel {I : Type*} [Fintype I]
    (a : I → ℕ) (ha_inj : Function.Injective a) (ha_pos : ∀ i, 0 < a i)
    (p : ℕ) (hp : p.Prime) (M : ℝ) (hM : 0 ≤ M)
    (hbound : ∀ i j, i ≠ j → |pairValuationLog p (a i) (a j)| ≤ M) :
    ∃ (K H : I → I → ℝ) (s : I → ℝ),
      KernelPSD K ∧
      (∀ i, s i = 1 ∨ s i = -1) ∧
      (∀ i j, H i j = s i * K i j * s j) ∧
      (∀ i j, H i j = H j i) ∧
      (∀ i j, 0 ≤ H i j) ∧
      (∀ i, K i i ≤ M) ∧
      (∀ i j, i ≠ j → K i j = pairValuationLog p (a i) (a j)) ∧
      (∀ i j, i ≠ j → H i j = |pairValuationLog p (a i) (a j)|) := by
  obtain ⟨d⟩ := valuationKernelData_nonempty a ha_inj ha_pos p hp M hM hbound
  exact ⟨d.K, d.H, d.s, d.K_psd, d.sign_cases, d.H_eq_switch, d.H_symm,
    d.H_nonneg, d.K_diag_le, d.K_offdiag, d.H_offdiag⟩

end Erdos126
