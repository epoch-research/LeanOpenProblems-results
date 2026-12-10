import Submission.Kernel

/-!
# Elementary bounds for centered kernels

The estimates here use only finite sums and positivity of quadratic forms.
In particular, no spectral theorem is needed for the bound on centered rows.
-/

namespace SumPrime

open scoped BigOperators

namespace KernelBounds

variable {ι : Type*} [Fintype ι]

/-- The bilinear expression associated to a finite real kernel. -/
def form (K : ι → ι → ℝ) (x y : ι → ℝ) : ℝ :=
  ∑ i, ∑ j, x i * y j * K i j

lemma form_self (K : ι → ι → ℝ) (x : ι → ℝ) : form K x x = quad K x := rfl

lemma form_add_left (K : ι → ι → ℝ) (x y z : ι → ℝ) :
    form K (fun i => x i + y i) z = form K x z + form K y z := by
  simp [form, add_mul, Finset.sum_add_distrib]

lemma form_add_right (K : ι → ι → ℝ) (x y z : ι → ℝ) :
    form K x (fun i => y i + z i) = form K x y + form K x z := by
  simp [form, mul_add, add_mul, Finset.sum_add_distrib]

lemma form_sub_left (K : ι → ι → ℝ) (x y z : ι → ℝ) :
    form K (fun i => x i - y i) z = form K x z - form K y z := by
  simp [form, sub_mul, Finset.sum_sub_distrib]

lemma form_sub_right (K : ι → ι → ℝ) (x y z : ι → ℝ) :
    form K x (fun i => y i - z i) = form K x y - form K x z := by
  simp [form, mul_sub, sub_mul, Finset.sum_sub_distrib]

lemma form_smul_left (K : ι → ι → ℝ) (a : ℝ) (x y : ι → ℝ) :
    form K (fun i => a * x i) y = a * form K x y := by
  simp only [form, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  ring

lemma form_smul_right (K : ι → ι → ℝ) (a : ℝ) (x y : ι → ℝ) :
    form K x (fun i => a * y i) = a * form K x y := by
  simp only [form, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  ring

lemma form_symm (K : ι → ι → ℝ) (hK : ∀ i j, K i j = K j i)
    (x y : ι → ℝ) : form K x y = form K y x := by
  unfold form
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  rw [hK j i]
  ring

/-- A coordinate vector, including on arbitrary finite index types. -/
noncomputable def delta (i j : ι) : ℝ := by
  classical
  exact if j = i then 1 else 0

@[simp] lemma sum_delta (i : ι) : ∑ j, delta i j = 1 := by
  classical
  simp [delta]

@[simp] lemma form_delta_left (K : ι → ι → ℝ) (i : ι) (y : ι → ℝ) :
    form K (delta i) y = ∑ j, y j * K i j := by
  classical
  simp [form, delta, ite_mul]

@[simp] lemma form_delta_right (K : ι → ι → ℝ) (x : ι → ℝ) (j : ι) :
    form K x (delta j) = ∑ i, x i * K i j := by
  classical
  simp [form, delta, mul_ite, ite_mul]

@[simp] lemma form_delta_delta (K : ι → ι → ℝ) (i j : ι) :
    form K (delta i) (delta j) = K i j := by
  classical
  simp [delta, ite_mul]

@[simp] lemma quad_delta (K : ι → ι → ℝ) (i : ι) : quad K (delta i) = K i i :=
  form_delta_delta K i i

lemma quad_add_smul (K : ι → ι → ℝ) (hK : ∀ i j, K i j = K j i)
    (x y : ι → ℝ) (a : ℝ) :
    quad K (fun i => a * x i + y i) =
      a ^ 2 * quad K x + 2 * a * form K x y + quad K y := by
  change form K (fun i => a * x i + y i) (fun i => a * x i + y i) = _
  rw [form_add_left, form_add_right, form_add_right,
    form_smul_left, form_smul_right, form_smul_left, form_smul_right]
  rw [form_symm K hK y x]
  simp only [form_self]
  ring

/-- A PSD kernel with nonpositive off-diagonal entries has a simple quadratic
upper bound, without any appeal to eigenvalues. -/
theorem quad_le_twice_diag (B : ι → ι → ℝ) (s : ℝ)
    (hB : PSD B) (hoff : ∀ i j, i ≠ j → B i j ≤ 0)
    (hdiag : ∀ i, B i i ≤ s) (x : ι → ℝ) :
    quad B x ≤ 2 * s * ∑ i, (x i) ^ 2 := by
  classical
  have hentry : ∀ i j,
      x i * x j * B i j + |x i| * |x j| * B i j ≤
        if i = j then 2 * s * (x i) ^ 2 else 0 := by
    intro i j
    by_cases hij : i = j
    · subst j
      rw [if_pos rfl]
      have habs : |x i| * |x i| = (x i) ^ 2 := by rw [← sq, sq_abs]
      rw [habs]
      nlinarith [mul_le_mul_of_nonneg_right (hdiag i) (sq_nonneg (x i))]
    · rw [if_neg hij]
      have hsign : 0 ≤ x i * x j + |x i| * |x j| := by
        rw [← abs_mul]
        linarith [neg_abs_le (x i * x j)]
      have := mul_nonpos_of_nonneg_of_nonpos hsign (hoff i j hij)
      nlinarith
  have htotal := Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset ι)) =>
    Finset.sum_le_sum fun j (_ : j ∈ (Finset.univ : Finset ι)) => hentry i j
  have hbound : quad B x + quad B (fun i => |x i|) ≤ 2 * s * ∑ i, (x i) ^ 2 := by
    simpa [quad, Finset.sum_add_distrib, ← Finset.mul_sum] using htotal
  linarith [hB (fun i => |x i|)]

/-- The row-square estimate for a symmetric PSD kernel bounded above as a
quadratic form.  This version also permits the upper bound to be zero. -/
theorem row_square_le (R : ι → ι → ℝ) (K : ℝ) (hK : 0 ≤ K)
    (hsymm : ∀ i j, R i j = R j i) (hpsd : PSD R)
    (hupper : ∀ x, quad R x ≤ K * ∑ j, (x j) ^ 2) (i : ι) :
    ∑ j, (R i j) ^ 2 ≤ K * R i i := by
  let S : ℝ := ∑ j, (R i j) ^ 2
  have hS : 0 ≤ S := Finset.sum_nonneg fun j _ => sq_nonneg _
  have hdiag : 0 ≤ R i i := by simpa using hpsd (delta i)
  have hcross : form R (delta i) (R i) = S := by
    simp [S, pow_two]
  have hpoly : ∀ t : ℝ, 0 ≤ R i i * (t * t) + (2 * S) * t + quad R (R i) := by
    intro t
    have h := hpsd (fun j => t * delta i j + R i j)
    rw [quad_add_smul R hsymm, quad_delta, hcross] at h
    nlinarith
  have hdisc := discrim_le_zero hpoly
  have hcs : S ^ 2 ≤ R i i * quad R (R i) := by
    dsimp [discrim] at hdisc
    nlinarith
  have hu : quad R (R i) ≤ K * S := hupper (R i)
  have hprod := mul_le_mul_of_nonneg_left hu hdiag
  by_cases hz : S = 0
  · change S ≤ _
    rw [hz]
    exact mul_nonneg hK hdiag
  · have hp : 0 < S := lt_of_le_of_ne hS (Ne.symm hz)
    change S ≤ _
    nlinarith

lemma form_add_kernel (K L : ι → ι → ℝ) (x y : ι → ℝ) :
    form (fun i j => K i j + L i j) x y = form K x y + form L x y := by
  simp [form, mul_add, Finset.sum_add_distrib]

lemma form_sub_kernel (K L : ι → ι → ℝ) (x y : ι → ℝ) :
    form (fun i j => K i j - L i j) x y = form K x y - form L x y := by
  simp [form, mul_sub, Finset.sum_sub_distrib]

lemma form_const_left (K : ι → ι → ℝ) (a : ℝ) (y : ι → ℝ) :
    form K (fun _ => a) y = a * form K (fun _ => 1) y := by
  simpa using form_smul_left K a (fun _ => 1) y

lemma form_const_right (K : ι → ι → ℝ) (a : ℝ) (x : ι → ℝ) :
    form K x (fun _ => a) = a * form K x (fun _ => 1) := by
  simpa using form_smul_right K a x (fun _ => 1)

lemma form_row_kernel (f x y : ι → ℝ) :
    form (fun i _ => f i) x y = (∑ i, x i * f i) * (∑ j, y j) := by
  simp only [form, Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  ring

lemma form_col_kernel (f x y : ι → ℝ) :
    form (fun _ j => f j) x y = (∑ i, x i) * (∑ j, y j * f j) := by
  simp only [form, Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  ring

lemma form_const_kernel (a : ℝ) (x y : ι → ℝ) :
    form (fun _ _ => a) x y = a * (∑ i, x i) * (∑ j, y j) := by
  rw [form_row_kernel]
  rw [← Finset.sum_mul]
  ring

/-- The arithmetic mean of the coordinates. -/
noncomputable def mean (x : ι → ℝ) : ℝ := (∑ i, x i) / Fintype.card ι

/-- Subtracting the mean projects onto the vectors of sum zero. -/
noncomputable def project (x : ι → ℝ) (i : ι) : ℝ := x i - mean x

lemma form_center (K : ι → ι → ℝ) (x y : ι → ℝ) :
    form (center K) x y = form K (project x) (project y) := by
  have hr : form (fun i _ => (∑ k, K i k) / Fintype.card ι) x y =
      mean y * form K x (fun _ => 1) := by
    rw [form_row_kernel]
    simp only [← mul_div_assoc, ← Finset.sum_div]
    have h : (∑ i, x i * ∑ k, K i k) = form K x (fun _ => 1) := by
      simp [form, Finset.mul_sum]
    rw [h]
    unfold mean
    ring
  have hc : form (fun _ j => (∑ k, K k j) / Fintype.card ι) x y =
      mean x * form K (fun _ => 1) y := by
    rw [form_col_kernel]
    simp only [← mul_div_assoc, ← Finset.sum_div]
    have h : (∑ j, y j * ∑ k, K k j) = form K (fun _ => 1) y := by
      simp only [form, Finset.mul_sum, one_mul]
      rw [Finset.sum_comm]
    rw [h]
    unfold mean
    ring
  have hg : form (fun _ _ => (∑ k, ∑ l, K k l) / (Fintype.card ι : ℝ) ^ 2) x y =
      mean x * mean y * form K (fun _ => 1) (fun _ => 1) := by
    rw [form_const_kernel]
    simp only [mean, form, one_mul, div_eq_mul_inv]
    ring
  change form (fun i j =>
      K i j - (∑ k, K i k) / Fintype.card ι - (∑ k, K k j) / Fintype.card ι +
        (∑ k, ∑ l, K k l) / (Fintype.card ι : ℝ) ^ 2) x y = _
  rw [form_add_kernel, form_sub_kernel, form_sub_kernel, hr, hc, hg]
  change _ = form K (fun i => x i - mean x) (fun j => y j - mean y)
  rw [form_sub_left, form_sub_right, form_sub_right]
  rw [form_const_right K (mean y) x, form_const_left K (mean x) y,
    form_const_left K (mean x) (fun _ => mean y),
    form_const_right K (mean y) (fun _ => 1)]
  ring

lemma quad_center (K : ι → ι → ℝ) (x : ι → ℝ) :
    quad (center K) x = quad K (project x) := form_center K x x

lemma center_psd (K : ι → ι → ℝ) (hK : PSD K) : PSD (center K) := by
  intro x
  rw [quad_center]
  exact hK (project x)

lemma center_symm (K : ι → ι → ℝ) (hK : ∀ i j, K i j = K j i) :
    ∀ i j, center K i j = center K j i := by
  intro i j
  have hcol (a : ι) : (∑ k, K k a) = ∑ k, K a k :=
    Finset.sum_congr rfl (fun k _ => hK k a)
  simp only [center, hcol]
  rw [hK i j]
  ring

lemma form_smul_kernel (K : ι → ι → ℝ) (a : ℝ) (x y : ι → ℝ) :
    form (fun i j => a * K i j) x y = a * form K x y := by
  simp only [form, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  ring

lemma quad_add_smul_kernel (K L : ι → ι → ℝ) (a : ℝ) (x : ι → ℝ) :
    quad (fun i j => K i j + a * L i j) x = quad K x + a * quad L x := by
  change form (fun i j => K i j + a * L i j) x x = _
  rw [form_add_kernel, form_smul_kernel]
  rfl

lemma quad_sum_kernel {σ : Type*} [Fintype σ] (Q : σ → ι → ι → ℝ) (x : ι → ℝ) :
    quad (fun i j => ∑ p, Q p i j) x = ∑ p, quad (Q p) x := by
  simp only [quad, Finset.mul_sum]
  calc
    (∑ i, ∑ j, ∑ p, x i * x j * Q p i j) =
        ∑ i, ∑ p, ∑ j, x i * x j * Q p i j := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.sum_comm]
    _ = _ := Finset.sum_comm

lemma quad_twist (e : ι → ℝ) (Q : ι → ι → ℝ) (x : ι → ℝ) :
    quad (twist e Q) x = quad Q (fun i => e i * x i) := by
  unfold quad twist
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  ring

lemma sum_psd {σ : Type*} [Fintype σ] (Q : σ → ι → ι → ℝ) (hQ : ∀ p, PSD (Q p)) :
    PSD (fun i j => ∑ p, Q p i j) := by
  intro x
  rw [quad_sum_kernel]
  exact Finset.sum_nonneg fun p _ => hQ p x

lemma twist_psd (e : ι → ℝ) (Q : ι → ι → ℝ) (hQ : PSD Q) : PSD (twist e Q) := by
  intro x
  rw [quad_twist]
  exact hQ _

omit [Fintype ι] in
lemma eq_twist_add_cut (e : ι → ℝ) (Q : ι → ι → ℝ)
    (he : ∀ i, e i = 1 ∨ e i = -1) (i j : ι) :
    Q i j = twist e Q i j + 2 * cut e Q i j := by
  rcases he i with hi | hi <;> rcases he j with hj | hj <;>
    norm_num [twist, cut, hi, hj] <;> ring

variable [Nonempty ι]

lemma card_pos_real : (0 : ℝ) < Fintype.card ι := by
  exact_mod_cast Fintype.card_pos

lemma card_mul_mean (x : ι → ℝ) : (Fintype.card ι : ℝ) * mean x = ∑ i, x i := by
  have hn : (Fintype.card ι : ℝ) ≠ 0 := ne_of_gt (card_pos_real (ι := ι))
  simp [mean, mul_div_cancel₀, hn]

lemma sum_project (x : ι → ℝ) : (∑ i, project x i) = 0 := by
  simp only [project, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, card_mul_mean, sub_self]

lemma project_square_le (x : ι → ℝ) : ∑ i, (project x i) ^ 2 ≤ ∑ i, (x i) ^ 2 := by
  have hexpand : (∑ i, (project x i) ^ 2) =
      (∑ i, (x i) ^ 2) - 2 * mean x * (∑ i, x i) +
        (Fintype.card ι : ℝ) * (mean x) ^ 2 := by
    calc
      (∑ i, (project x i) ^ 2) =
          ∑ i, ((x i) ^ 2 - 2 * mean x * x i + (mean x) ^ 2) := by
        apply Finset.sum_congr rfl
        intro i hi
        dsimp [project]
        ring
      _ = _ := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [hexpand, ← card_mul_mean x]
  nlinarith [mul_nonneg (card_pos_real (ι := ι)).le (sq_nonneg (mean x))]

lemma center_diag_le_two (K : ι → ι → ℝ)
    (hK : ∀ i j, 0 ≤ K i j ∧ K i j ≤ 1) (i : ι) : center K i i ≤ 2 := by
  have hn := card_pos_real (ι := ι)
  have hr : 0 ≤ (∑ k, K i k) / Fintype.card ι :=
    div_nonneg (Finset.sum_nonneg (fun k _ => (hK i k).1)) hn.le
  have hc : 0 ≤ (∑ k, K k i) / Fintype.card ι :=
    div_nonneg (Finset.sum_nonneg (fun k _ => (hK k i).1)) hn.le
  have ht : (∑ k, ∑ l, K k l) ≤ (Fintype.card ι : ℝ) ^ 2 := by
    calc
      (∑ k, ∑ l, K k l) ≤ ∑ _k : ι, ∑ _l : ι, (1 : ℝ) :=
        Finset.sum_le_sum (fun k _ => Finset.sum_le_sum (fun l _ => (hK k l).2))
      _ = _ := by simp [pow_two]
  have hg : (∑ k, ∑ l, K k l) / (Fintype.card ι : ℝ) ^ 2 ≤ 1 :=
    (div_le_one (sq_pos_of_pos hn)).mpr ht
  dsimp [center]
  linarith [(hK i i).2]

end KernelBounds

open KernelBounds

variable {ι σ : Type*} [Fintype ι]

/-- The elementary weak triangle inequality for a symmetric zero-diagonal CND
kernel.  The indices need not be distinct. -/
theorem cnd_weak_triangle (C : ι → ι → ℝ)
    (hsymm : ∀ i j, C i j = C j i) (hdiag : ∀ i, C i i = 0)
    (hC : CND C) (i j k : ι) : C i k ≤ 2 * C i j + 2 * C j k := by
  classical
  let v : ι → ℝ := fun a => delta i a - 2 * delta j a + delta k a
  have hv : (∑ a, v a) = 0 := by
    norm_num [v, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have h := hC v hv
  change form C v v ≤ 0 at h
  dsimp [v] at h
  simp only [form_add_left, form_add_right, form_sub_left, form_sub_right,
    form_smul_left, form_smul_right, form_delta_delta] at h
  rw [hdiag i, hdiag j, hdiag k, hsymm j i, hsymm k i, hsymm k j] at h
  linarith

variable [Nonempty ι] [Fintype σ]

/-- The centered kernels are individually bounded by twice the number of sign
coordinates.  Only a diagonal bound is needed at this stage. -/
theorem center_quad_bound (Q : σ → ι → ι → ℝ) (e : σ → ι → ℝ)
    (hQpsd : ∀ p, PSD (Q p)) (hQdiag : ∀ p i, Q p i i ≤ 1)
    (he : ∀ p i, e p i = 1 ∨ e p i = -1)
    (hB : ∀ i j, i ≠ j → (∑ p, e p i * e p j * Q p i j) ≤ 0)
    (hC : CND (fun i j => ∑ p, cut (e p) (Q p) i j)) :
    ∀ p x, quad (center (Q p)) x ≤ 2 * (Fintype.card σ : ℝ) * ∑ i, (x i) ^ 2 := by
  classical
  let A : ι → ι → ℝ := fun i j => ∑ p, Q p i j
  let B : ι → ι → ℝ := fun i j => ∑ p, e p i * e p j * Q p i j
  let C : ι → ι → ℝ := fun i j => ∑ p, cut (e p) (Q p) i j
  have hBpsd : PSD B :=
    sum_psd (fun p => twist (e p) (Q p)) (fun p => twist_psd (e p) (Q p) (hQpsd p))
  have hBdiag : ∀ i, B i i ≤ (Fintype.card σ : ℝ) := by
    intro i
    calc
      B i i = ∑ p, Q p i i := by
        apply Finset.sum_congr rfl
        intro p hp
        rcases he p i with h | h <;> simp [h]
      _ ≤ ∑ _p : σ, (1 : ℝ) := Finset.sum_le_sum (fun p _ => hQdiag p i)
      _ = _ := by simp
  have hrel : ∀ i j, A i j = B i j + 2 * C i j := by
    intro i j
    dsimp [A, B, C]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p hp
    exact eq_twist_add_cut (e p) (Q p) (he p) i j
  have hquad : ∀ y, quad A y = quad B y + 2 * quad C y := by
    intro y
    calc
      quad A y = quad (fun i j => B i j + 2 * C i j) y := by
        congr 1
        funext i j
        exact hrel i j
      _ = _ := quad_add_smul_kernel B C 2 y
  intro p x
  rw [quad_center]
  calc
    quad (Q p) (project x) ≤ quad A (project x) := by
      change quad (Q p) (project x) ≤ quad (fun i j => ∑ p, Q p i j) (project x)
      rw [quad_sum_kernel]
      exact Finset.single_le_sum (fun q _ => hQpsd q (project x)) (Finset.mem_univ p)
    _ ≤ quad B (project x) := by
      rw [hquad]
      have hc : quad C (project x) ≤ 0 := hC (project x) (sum_project x)
      linarith
    _ ≤ 2 * (Fintype.card σ : ℝ) * ∑ i, (project x i) ^ 2 :=
      quad_le_twice_diag B (Fintype.card σ) hBpsd hB hBdiag (project x)
    _ ≤ 2 * (Fintype.card σ : ℝ) * ∑ i, (x i) ^ 2 :=
      mul_le_mul_of_nonneg_left (project_square_le x) (by positivity)

/-- Uniform square-sum bound for every row of every centered normalized kernel.
The sign index type may be empty; all inequalities are non-strict. -/
theorem center_row_square_bound (Q : σ → ι → ι → ℝ) (e : σ → ι → ℝ)
    (hQsym : ∀ p i j, Q p i j = Q p j i)
    (hQpsd : ∀ p, PSD (Q p))
    (hQ01 : ∀ p i j, 0 ≤ Q p i j ∧ Q p i j ≤ 1)
    (he : ∀ p i, e p i = 1 ∨ e p i = -1)
    (hB : ∀ i j, i ≠ j → (∑ p, e p i * e p j * Q p i j) ≤ 0)
    (hC : CND (fun i j => ∑ p, cut (e p) (Q p) i j)) :
    ∀ p i, ∑ j, (center (Q p) i j) ^ 2 ≤ 4 * (Fintype.card σ : ℝ) := by
  intro p i
  have hupper := center_quad_bound Q e hQpsd (fun p i => (hQ01 p i i).2) he hB hC p
  have hrow := row_square_le (center (Q p)) (2 * (Fintype.card σ : ℝ))
    (by positivity) (center_symm (Q p) (hQsym p)) (center_psd (Q p) (hQpsd p)) hupper i
  calc
    (∑ j, (center (Q p) i j) ^ 2) ≤
        (2 * (Fintype.card σ : ℝ)) * center (Q p) i i := hrow
    _ ≤ (2 * (Fintype.card σ : ℝ)) * 2 :=
      mul_le_mul_of_nonneg_left (center_diag_le_two (Q p) (hQ01 p) i) (by positivity)
    _ = 4 * (Fintype.card σ : ℝ) := by ring

end SumPrime
