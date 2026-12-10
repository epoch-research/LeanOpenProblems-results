import Submission.OddCycle

/-!
# Integer digit bridge

This file is independent of `Submission.Spec`.  No theorem below assumes the
conjecture or uses its admitted declaration.  The final conditional reduction
isolates the primitive integer approximation interface, proved in
`Submission.CompletedBridge`.
-/

noncomputable section

open scoped BigOperators

namespace Erdos1IntegerBridge

/-- No nonzero integer vector in the open cube of radius `q` is orthogonal to `a`. -/
def KernelAvoidsCube {ι : Type*} [Fintype ι] (a : ι → ℕ) (q : ℕ) : Prop :=
  ∀ z : ι → ℤ, (∀ i, |z i| < (q : ℤ)) →
    (∑ i, z i * (a i : ℤ)) = 0 → ∀ i, z i = 0

/-- The signed binary value, with the least significant digit first. -/
def signedBinary {k : ℕ} (e : Fin k → ℤ) : ℤ :=
  ∑ j, e j * 2 ^ j.val

lemma signedBinary_succ {k : ℕ} (e : Fin (k + 1) → ℤ) :
    signedBinary e = e 0 + 2 * signedBinary (fun j => e j.succ) := by
  rw [signedBinary, Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ]
  simp only [signedBinary, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

lemma signedBinary_abs_lt {k : ℕ} (e : Fin k → ℤ)
    (he : ∀ j, |e j| ≤ 1) : |signedBinary e| < (2 : ℤ) ^ k := by
  induction k with
  | zero => simp [signedBinary]
  | succ k ih =>
    have ht := ih (fun j => e j.succ) (fun j => he j.succ)
    rw [signedBinary_succ]
    calc
      |e 0 + 2 * signedBinary (fun j => e j.succ)| ≤
          |e 0| + |2 * signedBinary (fun j => e j.succ)| := abs_add_le _ _
      _ = |e 0| + 2 * |signedBinary (fun j => e j.succ)| := by
        rw [abs_mul]; norm_num
      _ < (2 : ℤ) ^ (k + 1) := by
        have h0 := he 0
        rw [pow_succ]
        omega

lemma signedBinary_eq_zero {k : ℕ} (e : Fin k → ℤ)
    (he : ∀ j, |e j| ≤ 1) (hzero : signedBinary e = 0) : ∀ j, e j = 0 := by
  induction k with
  | zero => intro j; exact Fin.elim0 j
  | succ k ih =>
    rw [signedBinary_succ] at hzero
    have he0 := abs_le.mp (he 0)
    have h0 : e 0 = 0 := by omega
    have ht : signedBinary (fun j => e j.succ) = 0 := by omega
    intro j
    refine Fin.cases h0 (fun i => ?_) j
    exact ih (fun i => e i.succ) (fun i => he i.succ) ht i

/-- A short-kernel condition survives expansion into binary digits. -/
theorem binary_signed_independent {ι : Type*} [Fintype ι]
    {a : ι → ℕ} {k : ℕ} (h : KernelAvoidsCube a (2 ^ k))
    (e : ι × Fin k → ℤ) (he : ∀ p, |e p| ≤ 1)
    (hz : (∑ p, e p * ((a p.1 * 2 ^ p.2.val : ℕ) : ℤ)) = 0) :
    ∀ p, e p = 0 := by
  let z : ι → ℤ := fun i => signedBinary (fun j => e (i, j))
  have hzb : ∀ i, |z i| < ((2 ^ k : ℕ) : ℤ) := by
    intro i
    simpa [z] using signedBinary_abs_lt (fun j => e (i, j)) (fun j => he (i, j))
  have hzs : ∑ i, z i * (a i : ℤ) = 0 := by
    calc
      (∑ i, z i * (a i : ℤ)) =
          ∑ p, e p * ((a p.1 * 2 ^ p.2.val : ℕ) : ℤ) := by
        rw [Fintype.sum_prod_type]
        apply Finset.sum_congr rfl
        intro i _
        dsimp [z, signedBinary]
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = 0 := hz
  have hzz := h z hzb hzs
  intro p
  exact signedBinary_eq_zero (fun j => e (p.1, j)) (fun j => he (p.1, j))
    (hzz p.1) p.2

/-- Ternary independence of an indexed family of positive integer weights. -/
def SignedIndependent {ι : Type*} [Fintype ι] (w : ι → ℕ) : Prop :=
  ∀ e : ι → ℤ, (∀ i, |e i| ≤ 1) →
    (∑ i, e i * (w i : ℤ)) = 0 → ∀ i, e i = 0

lemma SignedIndependent.subsets {ι : Type*} [Fintype ι] [DecidableEq ι]
    {w : ι → ℕ} (h : SignedIndependent w) (S T : Finset ι)
    (hst : (∑ i ∈ S, w i) = ∑ i ∈ T, w i) : S = T := by
  let e : ι → ℤ := fun i => (if i ∈ S then 1 else 0) - (if i ∈ T then 1 else 0)
  have he : ∀ i, |e i| ≤ 1 := by
    intro i
    dsimp [e]
    split_ifs <;> norm_num
  have hz : (∑ i, e i * (w i : ℤ)) = 0 := by
    have hs : (∑ i ∈ S, (w i : ℤ)) = ∑ i ∈ T, (w i : ℤ) := by exact_mod_cast hst
    simp only [e, sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib]
    simpa only [Finset.sum_ite_mem, Finset.univ_inter, sub_eq_zero] using hs
  have hzero := h e he hz
  ext i
  have hi := hzero i
  dsimp [e] at hi
  by_cases hs : i ∈ S <;> by_cases ht : i ∈ T <;> simp_all

lemma SignedIndependent.injective {ι : Type*} [Fintype ι] [DecidableEq ι]
    {w : ι → ℕ} (h : SignedIndependent w) : Function.Injective w := by
  intro i j hij
  have hst : ({i} : Finset ι) = {j} := h.subsets _ _ (by simpa using hij)
  simpa using hst

lemma SignedIndependent.image_subsets {ι : Type*} [Fintype ι] [DecidableEq ι]
    {w : ι → ℕ} (h : SignedIndependent w) :
    (fun (S : (Finset.univ.image w).powerset) => S.val.sum id).Injective := by
  intro S T hst
  have hs : S.val ⊆ Finset.univ.image w := Finset.mem_powerset.mp S.property
  have ht : T.val ⊆ Finset.univ.image w := Finset.mem_powerset.mp T.property
  let S' := S.val.preimage w h.injective.injOn
  let T' := T.val.preimage w h.injective.injOn
  have hS : S'.image w = S.val := by
    rw [Finset.image_preimage]
    exact Finset.filter_true_of_mem fun x hx => by
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (hs hx)
      exact ⟨i, hi⟩
  have hT : T'.image w = T.val := by
    rw [Finset.image_preimage]
    exact Finset.filter_true_of_mem fun x hx => by
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (ht hx)
      exact ⟨i, hi⟩
  have hp : (∑ i ∈ S', w i) = ∑ i ∈ T', w i := by
    change S.val.sum id = T.val.sum id at hst
    rw [← hS, ← hT, Finset.sum_image h.injective.injOn,
      Finset.sum_image h.injective.injOn] at hst
    exact hst
  have hp' := h.subsets S' T' hp
  apply Subtype.ext
  rw [← hS, ← hT, hp']

/-- Binary amplification gives an actual set, with exact cardinality and no collisions. -/
theorem binary_amplification {n k M : ℕ} (hk : 0 < k)
    (a : Fin (n + 1) → ℕ) (ha : ∀ i, 0 < a i) (hM : ∀ i, a i ≤ M)
    (hkernel : KernelAvoidsCube a (2 ^ k)) :
    ∃ A : Finset ℕ, A.card = (n + 1) * k ∧
      A ⊆ Finset.Icc 1 (M * 2 ^ (k - 1)) ∧
      (fun (S : A.powerset) => S.val.sum id).Injective := by
  let w : Fin (n + 1) × Fin k → ℕ := fun p => a p.1 * 2 ^ p.2.val
  have hw : SignedIndependent w := binary_signed_independent hkernel
  refine ⟨Finset.univ.image w, ?_, ?_, hw.image_subsets⟩
  · rw [Finset.card_image_of_injective _ hw.injective]
    simp
  · intro x hx
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hx
    apply Finset.mem_Icc.mpr
    constructor
    · have hp : 0 < w p := Nat.mul_pos (ha p.1) (by positivity)
      omega
    · exact Nat.mul_le_mul (hM p.1)
        (Nat.pow_le_pow_right (by decide) (by have := p.2.isLt; omega))

/-- Exact elementary arithmetic bound for the binary-amplified maximum. -/
lemma binary_max_bound {n k M : ℕ} (hk : 0 < k) {ε : ℝ}
    (hM : (M : ℝ) < ε * (2 : ℝ) ^ (n * k)) :
    2 * ((M * 2 ^ (k - 1) : ℕ) : ℝ) < ε * (2 : ℝ) ^ ((n + 1) * k) := by
  have hp : (2 : ℝ) * (2 : ℝ) ^ (k - 1) = (2 : ℝ) ^ k := by
    rw [← pow_succ']
    congr 1
    omega
  have h := mul_lt_mul_of_pos_right hM (show (0 : ℝ) < 2 ^ k by positivity)
  have he : (n + 1) * k = n * k + k := by ring
  rw [he, pow_add]
  push_cast
  calc
    2 * ((M : ℝ) * 2 ^ (k - 1)) = (M : ℝ) * 2 ^ k := by rw [← hp]; ring
    _ < ε * 2 ^ (n * k) * 2 ^ k := h
    _ = ε * (2 ^ (n * k) * 2 ^ k) := by ring

/-- The precise primitive-approximation interface.

It asks only for one short-kernel integer row at a binary radius, with any
prescribed slack above the projected determinant.  This is a proposition,
not an axiom; `flatIntegerApproximation` in `Submission.CompletedBridge`
proves it.
-/
def FlatIntegerApproximation : Prop :=
  ∀ (n : ℕ) (C : Erdos1OddCycle.FlatCertificate n) (ε : ℝ),
    (C.projectedDet : ℝ) < ε →
    ∃ (k M : ℕ) (a : Fin (n + 1) → ℕ),
      0 < k ∧ 0 < M ∧ (∀ i, 0 < a i) ∧ (∀ i, a i ≤ M) ∧
      KernelAvoidsCube a (2 ^ k) ∧ (M : ℝ) < ε * (2 : ℝ) ^ (n * k)

/-- All digit amplification and final quantitative bookkeeping, conditional
only on the named integer approximation proposition above. -/
theorem counterexamples_of_flatIntegerApproximation
    (happrox : FlatIntegerApproximation) (ε : ℝ) (hε : 0 < ε) :
    ∃ (N : ℕ) (A : Finset ℕ),
      A ⊆ Finset.Icc 1 N ∧
      (fun (S : A.powerset) => S.val.sum id).Injective ∧
      N ≠ 0 ∧ (N : ℝ) < ε * (2 : ℝ) ^ A.card := by
  obtain ⟨n, C, hC⟩ := Erdos1OddCycle.arbitrarily_small_flat_certificates_real ε hε
  obtain ⟨k, M, a, hk, hM, ha, ham, hker, hbound⟩ := happrox n C ε hC
  obtain ⟨A, hcard, hsub, hinj⟩ := binary_amplification hk a ha ham hker
  refine ⟨M * 2 ^ (k - 1), A, hsub, hinj, ?_, ?_⟩
  · exact Nat.ne_of_gt (Nat.mul_pos hM (by positivity))
  · have hh := binary_max_bound hk hbound
    rw [← hcard] at hh
    have hn : (0 : ℝ) ≤ ((M * 2 ^ (k - 1) : ℕ) : ℝ) := by positivity
    linarith

/-- Final reduction used by `Spec` with the proved approximation theorem from
`Submission.CompletedBridge`. -/
theorem disproof_of_flatIntegerApproximation (happrox : FlatIntegerApproximation) :
    ¬ (∃ c > (0 : ℝ), ∀ (N : ℕ) (A : Finset ℕ),
      (A ⊆ Finset.Icc 1 N ∧
        (fun (S : A.powerset) => S.val.sum id).Injective) →
      N ≠ 0 → c * (2 : ℝ) ^ A.card < N) := by
  rintro ⟨c, hc, h⟩
  obtain ⟨N, A, hsub, hinj, hn, hsmall⟩ :=
    counterexamples_of_flatIntegerApproximation happrox c hc
  exact (not_lt_of_ge hsmall.le) (h N A ⟨hsub, hinj⟩ hn)

end Erdos1IntegerBridge
