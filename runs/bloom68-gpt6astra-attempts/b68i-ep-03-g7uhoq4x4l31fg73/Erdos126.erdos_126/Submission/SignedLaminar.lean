import Submission.LaminarMatching

/-!
# A quadratic bound for signed laminar block kernels

The block index type may contain repeated sets. Only positive-weight blocks
are used to construct the matchings; all kernels retain the original indexed
sums. The analytic input is the permutation matching inequality, and all
positivity arguments below are finite sums of squares.
-/

open scoped BigOperators

namespace SignedLaminar

noncomputable section

variable {V P B : Type*} [Fintype V] [DecidableEq V]
  [Fintype P] [DecidableEq P] [Fintype B] [DecidableEq B]

/-- The real sign associated to a Boolean. -/
def signVal (b : Bool) : ℝ := if b then 1 else -1

/-- The real-valued indicator of a finite block. -/
def indicator (A : Finset V) (i : V) : ℝ := if i ∈ A then 1 else 0

/-- A block indicator with its fixed family sign. -/
def signedIndicator (s : V → Bool) (A : Finset V) (i : V) : ℝ :=
  signVal (s i) * indicator A i

/-- The unsigned finite-sum kernel. -/
def U (block : P → B → Finset V) (w : P → B → ℝ) (i j : V) : ℝ :=
  ∑ p, ∑ b, w p b * indicator (block p b) i * indicator (block p b) j

/-- The signed finite-sum kernel. -/
def K (block : P → B → Finset V) (sgn : P → V → Bool)
    (w : P → B → ℝ) (i j : V) : ℝ :=
  ∑ p, ∑ b, w p b * signedIndicator (sgn p) (block p b) i *
    signedIndicator (sgn p) (block p b) j

/-- The opposite-sign kernel. -/
def C (block : P → B → Finset V) (sgn : P → V → Bool)
    (w : P → B → ℝ) (i j : V) : ℝ :=
  (U block w i j - K block sgn w i j) / 2

/-- The size of a block, as a real number. -/
def ell (A : Finset V) : ℝ := A.card

/-- The absolute signed imbalance of a block. -/
def imbalance (s : V → Bool) (A : Finset V) : ℝ :=
  |∑ i ∈ A, signVal (s i)|

/-- The weighted trace. -/
def T (block : P → B → Finset V) (w : P → B → ℝ) : ℝ :=
  ∑ p, ∑ b, w p b * ell (block p b)

/-- The signed all-ones energy. -/
def k (block : P → B → Finset V) (sgn : P → V → Bool)
    (w : P → B → ℝ) : ℝ :=
  ∑ p, ∑ b, w p b * imbalance (sgn p) (block p b) ^ 2

/-- The unsigned all-ones energy. -/
def u (block : P → B → Finset V) (w : P → B → ℝ) : ℝ :=
  ∑ p, ∑ b, w p b * ell (block p b) ^ 2

/-- The weighted absolute imbalance. -/
def E (block : P → B → Finset V) (sgn : P → V → Bool)
    (w : P → B → ℝ) : ℝ :=
  ∑ p, ∑ b, w p b * imbalance (sgn p) (block p b)

/-- The total number of weighted matched endpoints. -/
def M (block : P → B → Finset V) (sgn : P → V → Bool)
    (w : P → B → ℝ) : ℝ := T block w - E block sgn w

@[simp] theorem signVal_mul_self (b : Bool) : signVal b * signVal b = 1 := by
  cases b <;> norm_num [signVal]

@[simp] theorem sum_indicator (A : Finset V) : ∑ i, indicator A i = ell A := by
  simp [indicator, ell]

@[simp] theorem sum_signedIndicator (s : V → Bool) (A : Finset V) :
    ∑ i, signedIndicator s A i = ∑ i ∈ A, signVal (s i) := by
  simp [signedIndicator, indicator, mul_ite]

@[simp] theorem signedIndicator_mul_self (s : V → Bool) (A : Finset V) (i : V) :
    signedIndicator s A i * signedIndicator s A i = indicator A i := by
  by_cases hi : i ∈ A <;> cases h : s i <;>
    norm_num [signedIndicator, indicator, signVal, hi, h]

@[simp] theorem signedIndicator_mul_sign (s : V → Bool) (A : Finset V) (i : V) :
    signedIndicator s A i * signVal (s i) = indicator A i := by
  unfold signedIndicator
  calc
    signVal (s i) * indicator A i * signVal (s i) =
        (signVal (s i) * signVal (s i)) * indicator A i := by ring
    _ = indicator A i := by simp

private theorem sum_signVal (s : V → Bool) (A : Finset V) :
    (∑ i ∈ A, signVal (s i)) =
      ((A.filter (fun i => s i = true)).card : ℝ) -
        ((A.filter (fun i => s i = false)).card : ℝ) := by
  have h (i : V) : signVal (s i) =
      (if s i = true then (1 : ℝ) else 0) -
        (if s i = false then (1 : ℝ) else 0) := by
    cases s i <;> norm_num [signVal]
  simp_rw [h, Finset.sum_sub_distrib]
  simp

/-- A block's size minus imbalance is twice its smaller sign class. -/
theorem ell_sub_imbalance (s : V → Bool) (A : Finset V) :
    ell A - imbalance s A =
      2 * (min (A.filter (fun i => s i = true)).card
        (A.filter (fun i => s i = false)).card : ℕ) := by
  have hsplit : (A.filter (fun i => s i = true)).card +
      (A.filter (fun i => s i = false)).card = A.card := by
    simpa using Finset.card_filter_add_card_filter_not (s := A) (fun i => s i = true)
  have hc : (A.card : ℝ) = ((A.filter (fun i => s i = true)).card : ℝ) +
      ((A.filter (fun i => s i = false)).card : ℝ) := by
    exact_mod_cast hsplit.symm
  unfold ell imbalance
  rw [sum_signVal, hc]
  rcases le_total (A.filter (fun i => s i = true)).card
      (A.filter (fun i => s i = false)).card with h | h
  · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast h))]
    ring
  · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]
    ring

theorem ell_sub_imbalance_nonneg (s : V → Bool) (A : Finset V) :
    0 ≤ ell A - imbalance s A := by
  rw [ell_sub_imbalance]
  positivity

/-- A mixed block has at least two more vertices than its imbalance. -/
theorem mixed_gap (s : V → Bool) (A : Finset V)
    (hmix : (∃ i ∈ A, s i = true) ∧ (∃ j ∈ A, s j = false)) :
    imbalance s A + 2 ≤ ell A := by
  obtain ⟨⟨i, hi, hsi⟩, ⟨j, hj, hsj⟩⟩ := hmix
  have ht : 0 < (A.filter (fun i => s i = true)).card :=
    Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, hsi⟩⟩
  have hf : 0 < (A.filter (fun i => s i = false)).card :=
    Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨hj, hsj⟩⟩
  have hmin : (1 : ℝ) ≤
      (min (A.filter (fun i => s i = true)).card
        (A.filter (fun i => s i = false)).card : ℕ) := by
    exact_mod_cast (show 1 ≤ min _ _ from le_min ht hf)
  have h := ell_sub_imbalance s A
  push_cast at hmin h
  linarith

/-- The elementary quadratic form of a kernel. -/
def quad (A : V → V → ℝ) (x : V → ℝ) : ℝ :=
  ∑ i, ∑ j, x i * A i j * x j

private theorem quad_sum {I : Type*} [Fintype I]
    (A : I → V → V → ℝ) (x : V → ℝ) :
    quad (fun i j => ∑ a, A a i j) x = ∑ a, quad (A a) x := by
  unfold quad
  simp only [Finset.mul_sum, Finset.sum_mul]
  calc
    (∑ i, ∑ j, ∑ a, x i * A a i j * x j) =
        ∑ i, ∑ a, ∑ j, x i * A a i j * x j := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
    _ = _ := Finset.sum_comm

private theorem quad_rankOne (a : ℝ) (f x : V → ℝ) :
    quad (fun i j => a * f i * f j) x = a * (∑ i, f i * x i) ^ 2 := by
  simp only [quad, pow_two, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- The signed kernel's quadratic form is a weighted sum of squares. -/
theorem quad_K (block : P → B → Finset V) (sgn : P → V → Bool)
    (w : P → B → ℝ) (x : V → ℝ) :
    quad (K block sgn w) x =
      ∑ p, ∑ b, w p b *
        (∑ i, signedIndicator (sgn p) (block p b) i * x i) ^ 2 := by
  unfold K
  rw [quad_sum]
  apply Finset.sum_congr rfl
  intro p _
  rw [quad_sum]
  apply Finset.sum_congr rfl
  intro b _
  exact quad_rankOne _ _ _

/-- In particular, nonnegative weights make `K` positive semidefinite. -/
theorem quad_K_nonneg (block : P → B → Finset V) (sgn : P → V → Bool)
    (w : P → B → ℝ) (hw : ∀ p b, 0 ≤ w p b) (x : V → ℝ) :
    0 ≤ quad (K block sgn w) x := by
  rw [quad_K]
  exact Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun b _ =>
    mul_nonneg (hw p b) (sq_nonneg _)

/-- The sum of the diagonal entries of `K` is the weighted trace. -/
theorem trace_K (block : P → B → Finset V) (sgn : P → V → Bool)
    (w : P → B → ℝ) : (∑ i, K block sgn w i i) = T block w := by
  unfold K T
  calc
    (∑ i, ∑ p, ∑ b, w p b * signedIndicator (sgn p) (block p b) i *
        signedIndicator (sgn p) (block p b) i) =
        ∑ p, ∑ b, ∑ i, w p b * signedIndicator (sgn p) (block p b) i *
          signedIndicator (sgn p) (block p b) i := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro p _
      rw [Finset.sum_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro p _
      apply Finset.sum_congr rfl
      intro b _
      simp_rw [mul_assoc, signedIndicator_mul_self]
      rw [← Finset.mul_sum, sum_indicator]

/-- The all-ones energy of `K` is the weighted squared imbalance. -/
theorem sum_K (block : P → B → Finset V) (sgn : P → V → Bool)
    (w : P → B → ℝ) : (∑ i, ∑ j, K block sgn w i j) = k block sgn w := by
  have h := quad_K block sgn w (fun _ => 1)
  simpa [quad, k, imbalance, sq_abs] using h

/-- The all-ones energy of `U` is the weighted squared size. -/
theorem sum_U (block : P → B → Finset V) (w : P → B → ℝ) :
    (∑ i, ∑ j, U block w i j) = u block w := by
  have h : quad (U block w) (fun _ => 1) = u block w := by
    unfold U u
    rw [quad_sum]
    apply Finset.sum_congr rfl
    intro p _
    rw [quad_sum]
    apply Finset.sum_congr rfl
    intro b _
    rw [quad_rankOne]
    simp
  simpa [quad] using h

/-- Total opposite-sign energy. -/
theorem two_sum_C (block : P → B → Finset V) (sgn : P → V → Bool)
    (w : P → B → ℝ) :
    2 * (∑ i, ∑ j, C block sgn w i j) = u block w - k block sgn w := by
  simp_rw [C, ← Finset.sum_div, Finset.sum_sub_distrib]
  rw [sum_U, sum_K]
  ring

/-- The contribution of a single block to the opposite-sign kernel. -/
def cut (s : V → Bool) (A : Finset V) (i j : V) : ℝ :=
  if i ∈ A ∧ j ∈ A ∧ s i ≠ s j then 1 else 0

private theorem cut_identity (s : V → Bool) (A : Finset V) (i j : V) :
    (indicator A i * indicator A j -
      signedIndicator s A i * signedIndicator s A j) / 2 = cut s A i j := by
  by_cases hi : i ∈ A <;> by_cases hj : j ∈ A <;>
    cases hsi : s i <;> cases hsj : s j <;>
    norm_num [indicator, signedIndicator, signVal, cut, hi, hj, hsi, hsj]

theorem cut_nonneg (s : V → Bool) (A : Finset V) (i j : V) :
    0 ≤ cut s A i j := by
  unfold cut
  split_ifs <;> norm_num

/-- `C` is the indexed sum of the nonnegative block cut kernels. -/
theorem C_eq_sum_cut (block : P → B → Finset V) (sgn : P → V → Bool)
    (w : P → B → ℝ) (i j : V) :
    C block sgn w i j = ∑ p, ∑ b, w p b * cut (sgn p) (block p b) i j := by
  unfold C U K
  rw [← Finset.sum_sub_distrib, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro p _
  rw [← Finset.sum_sub_distrib, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro b _
  rw [← cut_identity]
  ring

theorem C_nonneg (block : P → B → Finset V) (sgn : P → V → Bool)
    (w : P → B → ℝ) (hw : ∀ p b, 0 ≤ w p b) (i j : V) :
    0 ≤ C block sgn w i j := by
  rw [C_eq_sum_cut]
  exact Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun b _ =>
    mul_nonneg (hw p b) (cut_nonneg _ _ _ _)

private theorem family_cut_le_C (block : P → B → Finset V) (sgn : P → V → Bool)
    (w : P → B → ℝ) (hw : ∀ p b, 0 ≤ w p b) (p : P) (i j : V) :
    (∑ b, w p b * cut (sgn p) (block p b) i j) ≤ C block sgn w i j := by
  rw [C_eq_sum_cut]
  exact Finset.single_le_sum
    (fun q _ => Finset.sum_nonneg fun b _ =>
      mul_nonneg (hw q b) (cut_nonneg (sgn q) (block q b) i j)) (Finset.mem_univ p)

/-- For a signed involution the cut sum counts internal matched endpoints. -/
private theorem sum_cut_perm (s : V → Bool) (A : Finset V) (e : V ≃ V)
    (hs : ∀ i, e i ≠ i → s (e i) ≠ s i) :
    (∑ i, cut s A i (e i)) =
      ((A.filter (fun i => e i ∈ A ∧ e i ≠ i)).card : ℝ) := by
  have heq (i : V) : cut s A i (e i) =
      if i ∈ A ∧ e i ∈ A ∧ e i ≠ i then 1 else 0 := by
    unfold cut
    by_cases hi : e i = i
    · simp [hi]
    · simp [hi, (hs i hi).symm]
  simp_rw [heq]
  simp only [Finset.sum_boole]
  congr 2
  ext i
  simp

/-- The matched-endpoint mass can be summed block by block. -/
theorem M_eq_sum (block : P → B → Finset V) (sgn : P → V → Bool)
    (w : P → B → ℝ) :
    M block sgn w =
      ∑ p, ∑ b, w p b * (ell (block p b) - imbalance (sgn p) (block p b)) := by
  simp [M, T, E, mul_sub, Finset.sum_sub_distrib]

/-- For each family, laminarity produces a permutation realizing its whole
matched-endpoint mass at once. Duplicate indexed blocks cause no problem. -/
theorem exists_family_matching (block : P → B → Finset V) (sgn : P → V → Bool)
    (w : P → B → ℝ)
    (hlam : ∀ p b c, block p b ⊆ block p c ∨ block p c ⊆ block p b ∨
      Disjoint (block p b) (block p c))
    (hw : ∀ p b, 0 ≤ w p b) (p : P) :
    ∃ e : V ≃ V, Function.Involutive e ∧
      (∑ i, ∑ b, w p b * cut (sgn p) (block p b) i (e i)) =
        ∑ b, w p b * (ell (block p b) - imbalance (sgn p) (block p b)) := by
  classical
  let F : Finset (Finset V) := (Finset.univ.filter (fun b => 0 < w p b)).image (block p)
  have hF : LaminarMatching.IsLaminar F := by
    intro A hA D hD
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hD
    exact hlam p b c
  obtain ⟨e, hinv, hsign, hsat⟩ :=
    LaminarMatching.exists_involutive_perm F (sgn p) hF
  refine ⟨e, hinv, ?_⟩
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  rw [← Finset.mul_sum]
  by_cases hb : 0 < w p b
  · have hmem : block p b ∈ F :=
      Finset.mem_image.mpr ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ b, hb⟩, rfl⟩
    rw [sum_cut_perm _ _ e hsign, hsat _ hmem, ell_sub_imbalance]
    push_cast
    rfl
  · have hz : w p b = 0 := le_antisymm (le_of_not_gt hb) (hw p b)
    simp [hz]

/-- The matching hypothesis bounds the total matched-endpoint mass. Only
involutive permutations are needed here. -/
theorem matching_mass_bound (block : P → B → Finset V) (sgn : P → V → Bool)
    (w : P → B → ℝ)
    (hlam : ∀ p b c, block p b ⊆ block p c ∨ block p c ⊆ block p b ∨
      Disjoint (block p b) (block p c))
    (hw : ∀ p b, 0 ≤ w p b)
    (hmatch : ∀ e : V ≃ V, Function.Involutive e →
      (Fintype.card V : ℝ) * (∑ i, C block sgn w i (e i)) ≤
        2 * ∑ i, ∑ j, C block sgn w i j) :
    (Fintype.card V : ℝ) * M block sgn w ≤
      (Fintype.card P : ℝ) * (u block w - k block sgn w) := by
  have hp (p : P) :
      (Fintype.card V : ℝ) *
          (∑ b, w p b * (ell (block p b) - imbalance (sgn p) (block p b))) ≤
        u block w - k block sgn w := by
    obtain ⟨e, hinv, heq⟩ := exists_family_matching block sgn w hlam hw p
    rw [← heq]
    calc
      _ ≤ (Fintype.card V : ℝ) * (∑ i, C block sgn w i (e i)) := by
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        exact Finset.sum_le_sum fun i _ => family_cut_le_C block sgn w hw p i (e i)
      _ ≤ 2 * ∑ i, ∑ j, C block sgn w i j := hmatch e hinv
      _ = _ := two_sum_C block sgn w
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun p _ => hp p)
  rw [M_eq_sum]
  simpa only [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    using hsum

/-- A sign vector tested against a kernel with nonpositive off-diagonal
entries is bounded by twice the trace minus the all-ones energy. -/
private theorem quad_sign_le (A : V → V → ℝ)
    (hneg : ∀ i j, i ≠ j → A i j ≤ 0) (s : V → Bool) :
    quad A (fun i => signVal (s i)) ≤
      2 * (∑ i, A i i) - ∑ i, ∑ j, A i j := by
  unfold quad
  calc
    _ ≤ ∑ i, ∑ j, (2 * (if j = i then A i i else 0) - A i j) := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      by_cases hij : i = j
      · subst j
        cases hsi : s i <;> simp [signVal, hsi] <;> linarith
      · have h := hneg i j hij
        cases hsi : s i <;> cases hsj : s j <;>
          simp [signVal, hsi, hsj, Ne.symm hij] <;> linarith
    _ = _ := by
      simp [Finset.sum_sub_distrib, ← Finset.mul_sum]

/-- Strict off-diagonal negativity and the sum-of-squares formula bound the
unsigned energy. No spectral theory, laminarity, or matching assumption is used. -/
theorem unsigned_energy_bound (block : P → B → Finset V) (sgn : P → V → Bool)
    (w : P → B → ℝ) (hw : ∀ p b, 0 ≤ w p b)
    (hneg : ∀ i j, i ≠ j → K block sgn w i j < 0) :
    u block w ≤ (Fintype.card P : ℝ) * (2 * T block w - k block sgn w) := by
  have hp (p : P) :
      (∑ b, w p b * ell (block p b) ^ 2) ≤ 2 * T block w - k block sgn w := by
    have hnonneg (q : P) : 0 ≤
        ∑ b, w q b *
          (∑ i, signedIndicator (sgn q) (block q b) i * signVal (sgn p i)) ^ 2 :=
      Finset.sum_nonneg fun b _ => mul_nonneg (hw q b) (sq_nonneg _)
    calc
      _ = ∑ b, w p b *
          (∑ i, signedIndicator (sgn p) (block p b) i * signVal (sgn p i)) ^ 2 := by
        simp
      _ ≤ ∑ q, ∑ b, w q b *
          (∑ i, signedIndicator (sgn q) (block q b) i * signVal (sgn p i)) ^ 2 :=
        Finset.single_le_sum (fun q _ => hnonneg q) (Finset.mem_univ p)
      _ = quad (K block sgn w) (fun i => signVal (sgn p i)) :=
        (quad_K block sgn w _).symm
      _ ≤ 2 * (∑ i, K block sgn w i i) - ∑ i, ∑ j, K block sgn w i j :=
        quad_sign_le _ (fun i j hij => (hneg i j hij).le) _
      _ = _ := by rw [trace_K, sum_K]
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun p _ => hp p)
  simpa only [u, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using hsum

/-- Nonnegativity of the signed all-ones energy, directly from its squares. -/
theorem k_nonneg (block : P → B → Finset V) (sgn : P → V → Bool)
    (w : P → B → ℝ) (hw : ∀ p b, 0 ≤ w p b) : 0 ≤ k block sgn w := by
  exact Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun b _ =>
    mul_nonneg (hw p b) (sq_nonneg _)

/-- A convenient scalar certificate: mixed blocks satisfy `3m ≤ ℓ + m²`.
This yields the constant `3` without any integrality argument for imbalance. -/
theorem imbalance_estimate (block : P → B → Finset V) (sgn : P → V → Bool)
    (w : P → B → ℝ) (hw : ∀ p b, 0 ≤ w p b)
    (hmixed : ∀ p b, 0 < w p b →
      (∃ i ∈ block p b, sgn p i = true) ∧ (∃ j ∈ block p b, sgn p j = false)) :
    3 * E block sgn w ≤ T block w + k block sgn w := by
  have hp (p : P) (b : B) :
      3 * (w p b * imbalance (sgn p) (block p b)) ≤
        w p b * ell (block p b) + w p b * imbalance (sgn p) (block p b) ^ 2 := by
    by_cases hb : 0 < w p b
    · have hgap := mixed_gap (sgn p) (block p b) (hmixed p b hb)
      have hm : 3 * imbalance (sgn p) (block p b) ≤
          ell (block p b) + imbalance (sgn p) (block p b) ^ 2 := by
        nlinarith [sq_nonneg (imbalance (sgn p) (block p b) - 1)]
      have h := mul_le_mul_of_nonneg_left hm (hw p b)
      nlinarith only [h]
    · have hz : w p b = 0 := le_antisymm (le_of_not_gt hb) (hw p b)
      simp [hz]
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun p _ =>
    Finset.sum_le_sum (s := Finset.univ) (fun b _ => hp p b))
  simpa only [E, T, k, Finset.sum_add_distrib, ← Finset.mul_sum] using hsum

/-- There must be a positive weight once there are two distinct vertices. -/
private theorem exists_positive_weight (block : P → B → Finset V)
    (sgn : P → V → Bool) (w : P → B → ℝ) (hw : ∀ p b, 0 ≤ w p b)
    (hneg : ∀ i j, i ≠ j → K block sgn w i j < 0)
    (hn : 2 ≤ Fintype.card V) : ∃ p b, 0 < w p b := by
  obtain ⟨i, j, hij⟩ := Fintype.one_lt_card_iff.mp (show 1 < Fintype.card V by omega)
  by_contra! h
  have hz (p : P) (b : B) : w p b = 0 := le_antisymm (h p b) (hw p b)
  have hK : K block sgn w i j = 0 := by simp [K, hz]
  have := hneg i j hij
  linarith

/-- The mass by which we cancel at the end is strictly positive. -/
theorem M_pos (block : P → B → Finset V) (sgn : P → V → Bool)
    (w : P → B → ℝ) (hw : ∀ p b, 0 ≤ w p b)
    (hmixed : ∀ p b, 0 < w p b →
      (∃ i ∈ block p b, sgn p i = true) ∧ (∃ j ∈ block p b, sgn p j = false))
    (hneg : ∀ i j, i ≠ j → K block sgn w i j < 0)
    (hn : 2 ≤ Fintype.card V) : 0 < M block sgn w := by
  obtain ⟨p, b, hpb⟩ := exists_positive_weight block sgn w hw hneg hn
  have hnonneg (p : P) (b : B) :
      0 ≤ w p b * (ell (block p b) - imbalance (sgn p) (block p b)) :=
    mul_nonneg (hw p b) (ell_sub_imbalance_nonneg _ _)
  have hgap := mixed_gap (sgn p) (block p b) (hmixed p b hpb)
  have hpos : 0 < w p b * (ell (block p b) - imbalance (sgn p) (block p b)) :=
    mul_pos hpb (by linarith)
  rw [M_eq_sum]
  apply hpos.trans_le
  calc
    _ ≤ ∑ c, w p c * (ell (block p c) - imbalance (sgn p) (block p c)) :=
      Finset.single_le_sum (fun c _ => hnonneg p c) (Finset.mem_univ b)
    _ ≤ ∑ q, ∑ c, w q c * (ell (block q c) - imbalance (sgn q) (block q c)) :=
      Finset.single_le_sum
        (fun q _ => Finset.sum_nonneg (fun c _ => hnonneg q c)) (Finset.mem_univ p)

/-- **Abstract quadratic bound**, in the slightly stronger formulation that
requires the matching inequality only for involutive permutations. -/
theorem card_le_three_mul_sq_of_involutive
    (block : P → B → Finset V) (sgn : P → V → Bool) (w : P → B → ℝ)
    (hlam : ∀ p b c, block p b ⊆ block p c ∨ block p c ⊆ block p b ∨
      Disjoint (block p b) (block p c))
    (hw : ∀ p b, 0 ≤ w p b)
    (hmixed : ∀ p b, 0 < w p b →
      (∃ i ∈ block p b, sgn p i = true) ∧ (∃ j ∈ block p b, sgn p j = false))
    (hneg : ∀ i j, i ≠ j → K block sgn w i j < 0)
    (hmatch : ∀ e : V ≃ V, Function.Involutive e →
      (Fintype.card V : ℝ) * (∑ i, C block sgn w i (e i)) ≤
        2 * ∑ i, ∑ j, C block sgn w i j)
    (hn : 2 ≤ Fintype.card V) :
    Fintype.card V ≤ 3 * (Fintype.card P) ^ 2 := by
  have hmass := matching_mass_bound block sgn w hlam hw hmatch
  have henergy := unsigned_energy_bound block sgn w hw hneg
  have himbalance := imbalance_estimate block sgn w hw hmixed
  have hk := k_nonneg block sgn w hw
  have hM := M_pos block sgn w hw hmixed hneg hn
  have hr : (0 : ℝ) ≤ Fintype.card P := Nat.cast_nonneg _
  have hscalar : u block w - k block sgn w ≤
      3 * (Fintype.card P : ℝ) * M block sgn w := by
    have h := mul_le_mul_of_nonneg_left himbalance hr
    dsimp only [M]
    nlinarith only [henergy, h, hk]
  have hfinal : (Fintype.card V : ℝ) * M block sgn w ≤
      (3 * (Fintype.card P : ℝ) ^ 2) * M block sgn w := by
    calc
      _ ≤ (Fintype.card P : ℝ) * (u block w - k block sgn w) := hmass
      _ ≤ (Fintype.card P : ℝ) *
          (3 * (Fintype.card P : ℝ) * M block sgn w) :=
        mul_le_mul_of_nonneg_left hscalar hr
      _ = _ := by ring
  have hreal := le_of_mul_le_mul_right hfinal hM
  exact_mod_cast hreal

/-- **The signed-laminar quadratic bound.** The input consists precisely of
laminar indexed blocks (duplicates allowed), nonnegative weights, mixedness of
positive-weight blocks, strict negativity of `K` off the diagonal, and the
matching inequality for every permutation. -/
theorem card_le_three_mul_sq
    (block : P → B → Finset V) (sgn : P → V → Bool) (w : P → B → ℝ)
    (hlam : ∀ p b c, block p b ⊆ block p c ∨ block p c ⊆ block p b ∨
      Disjoint (block p b) (block p c))
    (hw : ∀ p b, 0 ≤ w p b)
    (hmixed : ∀ p b, 0 < w p b →
      (∃ i ∈ block p b, sgn p i = true) ∧ (∃ j ∈ block p b, sgn p j = false))
    (hneg : ∀ i j, i ≠ j → K block sgn w i j < 0)
    (hmatch : ∀ e : V ≃ V,
      (Fintype.card V : ℝ) * (∑ i, C block sgn w i (e i)) ≤
        2 * ∑ i, ∑ j, C block sgn w i j)
    (hn : 2 ≤ Fintype.card V) :
    Fintype.card V ≤ 3 * (Fintype.card P) ^ 2 :=
  card_le_three_mul_sq_of_involutive block sgn w hlam hw hmixed hneg
    (fun e _ => hmatch e) hn

/-- A version with no lower-cardinality hypothesis. -/
theorem card_le_three_mul_sq_add_one
    (block : P → B → Finset V) (sgn : P → V → Bool) (w : P → B → ℝ)
    (hlam : ∀ p b c, block p b ⊆ block p c ∨ block p c ⊆ block p b ∨
      Disjoint (block p b) (block p c))
    (hw : ∀ p b, 0 ≤ w p b)
    (hmixed : ∀ p b, 0 < w p b →
      (∃ i ∈ block p b, sgn p i = true) ∧ (∃ j ∈ block p b, sgn p j = false))
    (hneg : ∀ i j, i ≠ j → K block sgn w i j < 0)
    (hmatch : ∀ e : V ≃ V,
      (Fintype.card V : ℝ) * (∑ i, C block sgn w i (e i)) ≤
        2 * ∑ i, ∑ j, C block sgn w i j) :
    Fintype.card V ≤ 3 * (Fintype.card P) ^ 2 + 1 := by
  by_cases hn : 2 ≤ Fintype.card V
  · have h := card_le_three_mul_sq block sgn w hlam hw hmixed hneg hmatch hn
    omega
  · omega

end
end SignedLaminar

#print axioms SignedLaminar.card_le_three_mul_sq_of_involutive
#print axioms SignedLaminar.card_le_three_mul_sq
#print axioms SignedLaminar.card_le_three_mul_sq_add_one
