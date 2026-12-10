import FormalConjecturesUtil

/-!
# Two-dimensional Abel summation on a finite box

A bound for the anchored partial sums of a complex kernel transfers to a bound for its
weighted sum, at the cost of the variation anchored at the *upper* corner. Separate marker
coefficients, sparse index sets and clipped endpoints are allowed. No arithmetic property
of the two index sets or of the kernel is needed.
-/

namespace AbelOne

open Finset

/-- Difference across a unit step; at the upper endpoint keep the boundary value. -/
def edgeDiff (b : ℕ) (w : ℕ → ℂ) (i : ℕ) : ℂ :=
  if i = b then w i else w i - w (i + 1)

/-- Mixed difference, including the two boundary edges and the upper corner. -/
def cell (b d : ℕ) (W : ℕ → ℕ → ℂ) (i j : ℕ) : ℂ :=
  edgeDiff b (fun p ↦ edgeDiff d (W p) j) i

/-- Variation on `[a,b] × [c,d]`; no values outside that rectangle contribute. -/
noncomputable def variation (a b c d : ℕ) (W : ℕ → ℕ → ℂ) : ℝ :=
  ∑ i ∈ Icc a b, ∑ j ∈ Icc c d, ‖cell b d W i j‖

/-- Anchored rectangular partial sum, restricted to the given marker sets. -/
noncomputable def prefixSum (s t : Finset ℕ) (K : ℕ → ℕ → ℂ) (i j : ℕ) : ℂ :=
  ∑ p ∈ s with p ≤ i, ∑ q ∈ t with q ≤ j, K p q

/-- An *unnormalized* bilinear bound on `s × t` for arbitrary separate 1-bounded masks. -/
def BilinearBound (s t : Finset ℕ) (K : ℕ → ℕ → ℂ) (B : ℝ) : Prop :=
  ∀ α β : ℕ → ℂ, (∀ p ∈ s, ‖α p‖ ≤ 1) → (∀ q ∈ t, ‖β q‖ ≤ 1) →
    ‖∑ p ∈ s, ∑ q ∈ t, α p * β q * K p q‖ ≤ B

section Discrete

private lemma sum_edgeDiff {p b : ℕ} (h : p ≤ b) (w : ℕ → ℂ) :
    ∑ i ∈ Icc p b, edgeDiff b w i = w p := by
  rw [Icc_eq_cons_Ico h, sum_cons]
  have e : ∑ i ∈ Ico p b, edgeDiff b w i = ∑ i ∈ Ico p b, (w i - w (i+1)) :=
    sum_congr rfl fun i hi ↦ if_neg (mem_Ico.mp hi).2.ne
  rw [e, show edgeDiff b w b = w b by simp [edgeDiff]]
  have htel := sum_Ico_sub (fun i ↦ - w i) h
  simp only [neg_sub_neg] at htel
  rw [htel]; abel

private lemma sum_cell {p b q d : ℕ} (hp : p ≤ b) (hq : q ≤ d) (W : ℕ → ℕ → ℂ) :
    ∑ i ∈ Icc p b, ∑ j ∈ Icc q d, cell b d W i j = W p q := by
  rw [sum_comm]
  simp only [cell, sum_edgeDiff hp, sum_edgeDiff hq]

private lemma swap_tail {s : Finset ℕ} {a b : ℕ} (hs : s ⊆ Icc a b) (g : ℕ → ℕ → ℂ) :
    ∑ p ∈ s, ∑ i ∈ Icc p b, g p i = ∑ i ∈ Icc a b, ∑ p ∈ s with p ≤ i, g p i := by
  simp_rw [sum_filter]
  rw [sum_comm (s := Icc a b)]
  refine sum_congr rfl fun p hp ↦ ?_
  rw [← sum_filter]
  congr 1
  ext i
  have h := mem_Icc.mp (hs hp)
  simp only [mem_Icc, mem_filter]; omega

/-- Exact two-dimensional partial summation identity. -/
theorem sum_mul_eq_prefix_cell {s t : Finset ℕ} {a b c d : ℕ}
    (hs : s ⊆ Icc a b) (ht : t ⊆ Icc c d) (K W : ℕ → ℕ → ℂ) :
    ∑ p ∈ s, ∑ q ∈ t, K p q * W p q =
      ∑ i ∈ Icc a b, ∑ j ∈ Icc c d, prefixSum s t K i j * cell b d W i j := by
  calc
    _ = ∑ p ∈ s, ∑ i ∈ Icc p b, ∑ q ∈ t, ∑ j ∈ Icc q d, K p q * cell b d W i j := by
      refine sum_congr rfl fun p hp ↦ ?_
      rw [sum_comm (s := Icc p b)]
      refine sum_congr rfl fun q hq ↦ ?_
      simp_rw [← mul_sum]
      rw [sum_cell (mem_Icc.mp (hs hp)).2 (mem_Icc.mp (ht hq)).2]
    _ = _ := by
      rw [swap_tail hs]
      refine sum_congr rfl fun i _ ↦ ?_
      simp_rw [swap_tail ht]
      rw [sum_comm]
      simp only [prefixSum, sum_mul]

/-- The only kernel estimates needed are those for *anchored prefixes*, not all subboxes. -/
theorem norm_sum_mul_le {s t : Finset ℕ} {a b c d : ℕ} {K : ℕ → ℕ → ℂ} {B : ℝ}
    (hs : s ⊆ Icc a b) (ht : t ⊆ Icc c d)
    (hB : ∀ i ∈ Icc a b, ∀ j ∈ Icc c d, ‖prefixSum s t K i j‖ ≤ B) (W : ℕ → ℕ → ℂ) :
    ‖∑ p ∈ s, ∑ q ∈ t, K p q * W p q‖ ≤ B * variation a b c d W := by
  rw [sum_mul_eq_prefix_cell hs ht, variation, mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i hi ↦ ?_)
  rw [mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun j hj ↦ ?_)
  rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hB i hi j hj) (norm_nonneg _)

/-- Full-interval version, taking the prefix hypothesis as ordinary nested `Icc` sums. -/
theorem norm_sum_Icc_mul_le {a b c d : ℕ} {K : ℕ → ℕ → ℂ} {B : ℝ}
    (hB : ∀ i ∈ Icc a b, ∀ j ∈ Icc c d, ‖∑ p ∈ Icc a i, ∑ q ∈ Icc c j, K p q‖ ≤ B) (W : ℕ → ℕ → ℂ) :
    ‖∑ p ∈ Icc a b, ∑ q ∈ Icc c d, K p q * W p q‖ ≤ B * variation a b c d W := by
  have cut {a b i : ℕ} (hi : i ∈ Icc a b) : {p ∈ Icc a b | p ≤ i} = Icc a i := by
    ext p; have e := mem_Icc.mp hi
    simp only [mem_filter, mem_Icc]; omega
  exact norm_sum_mul_le (Subset.rfl) (Subset.rfl) (fun i hi j hj ↦ by simpa only [prefixSum, cut hi, cut hj] using hB i hi j hj) W

variable {s t : Finset ℕ} {K : ℕ → ℕ → ℂ} {B B' : ℝ}

theorem BilinearBound.norm_sum_le (hB : BilinearBound s t K B) :
    ‖∑ p ∈ s, ∑ q ∈ t, K p q‖ ≤ B := by
  simpa using hB (fun _ ↦ 1) (fun _ ↦ 1) (by simp) (by simp)

theorem BilinearBound.nonneg (hB : BilinearBound s t K B) : 0 ≤ B :=
  (norm_nonneg _).trans hB.norm_sum_le

theorem BilinearBound.mono (hB : BilinearBound s t K B) (h : B ≤ B') : BilinearBound s t K B' :=
  fun α β hα hβ ↦ (hB α β hα hβ).trans h

/-- Use a hypothesis formulated with coefficients bounded *everywhere*: extend by zero off
`s,t`. The conclusion only requires local coefficient bounds on the two sets. -/
theorem BilinearBound.of_global (h : ∀ α β : ℕ → ℂ, (∀ p, ‖α p‖ ≤ 1) → (∀ q, ‖β q‖ ≤ 1) →
    ‖∑ p ∈ s, ∑ q ∈ t, α p * β q * K p q‖ ≤ B) : BilinearBound s t K B := by
  intro α β hα hβ
  have H := h (fun p ↦ if p ∈ s then α p else 0) (fun q ↦ if q ∈ t then β q else 0)
    (fun p ↦ by split_ifs with hp; exact hα _ hp; simp) (fun q ↦ by split_ifs with hq; exact hβ _ hq; simp)
  exact (le_of_eq (congrArg norm (sum_congr rfl fun p hp ↦ sum_congr rfl fun q hq ↦ by simp [hp, hq]))).trans H

/-- Restriction to arbitrary separate subsets (e.g. clipped primes or progression classes)
costs nothing. -/
theorem BilinearBound.restrict (hB : BilinearBound s t K B) {s' t' : Finset ℕ}
    (hs : s' ⊆ s) (ht : t' ⊆ t) : BilinearBound s' t' K B := by
  intro α β hα hβ
  have H := hB (fun p ↦ if p ∈ s' then α p else 0) (fun q ↦ if q ∈ t' then β q else 0)
    (fun p _ ↦ by split_ifs with hp; exact hα _ hp; simp) (fun q _ ↦ by split_ifs with hq; exact hβ _ hq; simp)
  apply le_trans (le_of_eq (congrArg norm ?_)) H
  apply sum_subset_zero_on_sdiff hs (fun p hp ↦ by simp [(mem_sdiff.mp hp).2])
  intro p hp
  exact sum_subset_zero_on_sdiff ht (fun q hq ↦ by simp [(mem_sdiff.mp hq).2]) (fun q hq ↦ by simp [hp, hq])

/-- Cutting each separate coefficient off at its own threshold yields a prefix bound. -/
theorem BilinearBound.prefix_le (hB : BilinearBound s t K B) {α β : ℕ → ℂ}
    (hα : ∀ p ∈ s, ‖α p‖ ≤ 1) (hβ : ∀ q ∈ t, ‖β q‖ ≤ 1) (i j : ℕ) :
    ‖prefixSum s t (fun p q ↦ α p * β q * K p q) i j‖ ≤ B := by
  have h := hB (fun p ↦ if p ≤ i then α p else 0) (fun q ↦ if q ≤ j then β q else 0)
    (fun p hp ↦ by split_ifs <;> simp [hα p hp]) (fun q hq ↦ by split_ifs <;> simp [hβ q hq])
  apply le_trans (le_of_eq ?_) h
  congr 1
  simp only [prefixSum, sum_filter]
  refine sum_congr rfl fun p _ ↦ ?_
  by_cases hp : p ≤ i
  · simp only [hp, if_true]
    refine sum_congr rfl fun q _ ↦ ?_
    split_ifs <;> simp
  · simp [hp]

/-- Weighting preserves the bilinear interface (including any additional separate masks). -/
theorem BilinearBound.weight (hB : BilinearBound s t K B) {a b c d : ℕ}
    (hs : s ⊆ Icc a b) (ht : t ⊆ Icc c d) (W : ℕ → ℕ → ℂ) :
    BilinearBound s t (fun p q ↦ K p q * W p q) (B * variation a b c d W) := by
  intro α β hα hβ
  simpa only [mul_assoc] using norm_sum_mul_le hs ht (fun i _ j _ ↦ hB.prefix_le hα hβ i j) W

/-- Actual interior four-term difference; its sign agrees with `cell`. -/
def mixedDiff (W : ℕ → ℕ → ℂ) (i j : ℕ) : ℂ :=
  (W i j - W i (j+1)) - (W (i+1) j - W (i+1) (j+1))

/-- Explicit upper-corner, two edge, and interior terms in the variation. -/
theorem variation_eq {a b c d : ℕ} (hab : a ≤ b) (hcd : c ≤ d) (W : ℕ → ℕ → ℂ) :
    variation a b c d W = ‖W b d‖ + (∑ i ∈ Ico a b, ‖W i d - W (i+1) d‖) +
      (∑ j ∈ Ico c d, ‖W b j - W b (j+1)‖) + ∑ i ∈ Ico a b, ∑ j ∈ Ico c d, ‖mixedDiff W i j‖ := by
  rw [variation, Icc_eq_cons_Ico hab, sum_cons, Icc_eq_cons_Ico hcd]
  simp_rw [sum_cons]; rw [sum_add_distrib]
  have hj (j) (hj : j ∈ Ico c d) : cell b d W b j = W b j - W b (j+1) := by
    simp [cell, edgeDiff, (mem_Ico.mp hj).2.ne]
  have hi (i) (hi : i ∈ Ico a b) : cell b d W i d = W i d - W (i+1) d := by
    simp [cell, edgeDiff, (mem_Ico.mp hi).2.ne]
  have hij (i) (hi : i ∈ Ico a b) (j) (hj : j ∈ Ico c d) : cell b d W i j = mixedDiff W i j := by
    simp [cell, edgeDiff, mixedDiff, (mem_Ico.mp hi).2.ne, (mem_Ico.mp hj).2.ne]
  simp_rw [show cell b d W b d = W b d by simp [cell, edgeDiff]]
  rw [sum_congr rfl (fun j h ↦ congrArg norm (hj j h)), sum_congr rfl (fun i h ↦ congrArg norm (hi i h)),
    sum_congr rfl (fun i h ↦ sum_congr rfl (fun j h' ↦ congrArg norm (hij i h j h')))]
  ring

/-- Finite-difference criterion with arbitrary mesh widths `dx,dy`. Constant widths give
cardinality bounds; telescoping nonuniform widths give bounds independent of the grid size. -/
theorem variation_le_of_differences {a b c d : ℕ} (hab : a ≤ b) (hcd : c ≤ d)
    {W : ℕ → ℕ → ℂ} {dx dy : ℕ → ℝ} {A X Y Z : ℝ}
    (h0 : ‖W b d‖ ≤ A)
    (hx : ∀ i ∈ Ico a b, ‖W i d - W (i+1) d‖ ≤ X * dx i)
    (hy : ∀ j ∈ Ico c d, ‖W b j - W b (j+1)‖ ≤ Y * dy j)
    (hxy : ∀ i ∈ Ico a b, ∀ j ∈ Ico c d, ‖mixedDiff W i j‖ ≤ Z * dx i * dy j) :
    variation a b c d W ≤ A + X * (∑ i ∈ Ico a b, dx i) + Y * (∑ j ∈ Ico c d, dy j) +
      Z * (∑ i ∈ Ico a b, dx i) * (∑ j ∈ Ico c d, dy j) := by
  rw [variation_eq hab hcd, mul_sum, mul_sum, mul_sum (Ico a b), sum_mul]
  simp_rw [mul_sum]
  exact add_le_add (add_le_add (add_le_add h0 (sum_le_sum hx)) (sum_le_sum hy))
    (sum_le_sum fun i hi ↦ sum_le_sum (hxy i hi))

end Discrete

section Calculus

/-- Total length of the mesh (in arbitrary coordinates, e.g. logarithms or reciprocals). -/
noncomputable def gridLength (a b : ℕ) (x : ℕ → ℝ) : ℝ := ∑ i ∈ Ico a b, |x i - x (i+1)|

private lemma rightNode {a b i : ℕ} (hi : i ∈ Ico a b) : i + 1 ∈ Icc a b :=
  mem_Icc.mpr ⟨(mem_Ico.mp hi).1.trans (Nat.le_succ i), (mem_Ico.mp hi).2⟩

theorem gridLength_of_monotoneOn {x : ℕ → ℝ} {a b : ℕ} (hab : a ≤ b)
    (h : MonotoneOn x (Set.Icc a b)) : gridLength a b x = x b - x a := by
  unfold gridLength
  refine (sum_congr rfl fun i hi ↦ ?_).trans (sum_Ico_sub x hab)
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ?_)]
  exact h (mem_Icc.mp (Ico_subset_Icc_self hi)) (mem_Icc.mp (rightNode hi)) (Nat.le_succ i)

theorem gridLength_of_antitoneOn {x : ℕ → ℝ} {a b : ℕ} (hab : a ≤ b)
    (h : AntitoneOn x (Set.Icc a b)) : gridLength a b x = x a - x b := by
  have e := gridLength_of_monotoneOn hab h.neg
  simpa only [gridLength, Pi.neg_apply, neg_sub_neg, abs_sub_comm (x (_ + 1))] using e

/-- The three partial derivatives needed for rectangular partial summation.
Only the indicated order of the mixed derivative is required, and all may be *within*
the coordinate intervals. In logarithmic coordinates these are exactly the log-derivatives. -/
structure BoxDerivs (U V : Set ℝ) (f fx fy fxy : ℝ → ℝ → ℂ) (X Y Z : ℝ) : Prop where
  dx : ∀ u ∈ U, ∀ v ∈ V, HasDerivWithinAt (f · v) (fx u v) U u
  dy : ∀ u ∈ U, ∀ v ∈ V, HasDerivWithinAt (f u) (fy u v) V v
  dxy : ∀ u ∈ U, ∀ v ∈ V, HasDerivWithinAt (fy · v) (fxy u v) U u
  bound_x : ∀ u ∈ U, ∀ v ∈ V, ‖fx u v‖ ≤ X
  bound_y : ∀ u ∈ U, ∀ v ∈ V, ‖fy u v‖ ≤ Y
  bound_xy : ∀ u ∈ U, ∀ v ∈ V, ‖fxy u v‖ ≤ Z

/-- Two successive one-variable mean value inequalities turn ordinary partial derivatives in
any convex coordinates into the mixed finite difference, with no derivative of order three. -/
theorem variation_le_of_partials {U V : Set ℝ} (hU : Convex ℝ U) (hV : Convex ℝ V)
    {f fx fy fxy : ℝ → ℝ → ℂ} {A X Y Z : ℝ} (h : BoxDerivs U V f fx fy fxy X Y Z)
    {a b c d : ℕ} (hab : a ≤ b) (hcd : c ≤ d) {x y : ℕ → ℝ}
    (hx : ∀ i ∈ Icc a b, x i ∈ U) (hy : ∀ j ∈ Icc c d, y j ∈ V) (h0 : ‖f (x b) (y d)‖ ≤ A) :
    variation a b c d (fun p q ↦ f (x p) (y q)) ≤ A + X * gridLength a b x + Y * gridLength c d y +
      Z * gridLength a b x * gridLength c d y := by
  have xb := hx b (right_mem_Icc.mpr hab)
  have yd := hy d (right_mem_Icc.mpr hcd)
  apply variation_le_of_differences hab hcd h0
  · intro i hi
    exact hU.norm_image_sub_le_of_norm_hasDerivWithin_le (fun u hu ↦ h.dx u hu _ yd)
      (fun u hu ↦ h.bound_x u hu _ yd) (hx _ (rightNode hi)) (hx _ (Ico_subset_Icc_self hi))
  · intro j hj
    exact hV.norm_image_sub_le_of_norm_hasDerivWithin_le (h.dy _ xb) (h.bound_y _ xb)
      (hy _ (rightNode hj)) (hy _ (Ico_subset_Icc_self hj))
  · intro i hi j hj
    have xi := hx i (Ico_subset_Icc_self hi)
    have xi' := hx (i+1) (rightNode hi)
    have H (v) (hv : v ∈ V) : ‖fy (x i) v - fy (x (i+1)) v‖ ≤ Z * |x i - x (i+1)| :=
      hU.norm_image_sub_le_of_norm_hasDerivWithin_le (fun u hu ↦ h.dxy u hu v hv)
        (fun u hu ↦ h.bound_xy u hu v hv) xi' xi
    have E := hV.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun v hv ↦ (h.dy _ xi v hv).sub (h.dy _ xi' v hv)) H (hy _ (rightNode hj))
      (hy _ (Ico_subset_Icc_self hj))
    apply le_trans (le_of_eq ?_) E
    congr 1; dsimp [mixedDiff]; abel

/-- Logarithmic coordinates normalized to a dyadic box: `log(p/P)`. -/
noncomputable def logCoord (P p : ℕ) : ℝ := Real.log ((p : ℝ)/P)

private lemma logCoord_mono (P : ℕ) (hP : 0 < P) : MonotoneOn (logCoord P) (Set.Icc P (2*P)) := by
  intro p hp q _ hpq
  have ep : 0 < (p : ℝ) := by exact_mod_cast lt_of_lt_of_le hP hp.1
  have eP : 0 < (P : ℝ) := by exact_mod_cast hP
  exact Real.log_le_log (div_pos ep eP) (div_le_div_of_nonneg_right (by exact_mod_cast hpq) eP.le)

private lemma logCoord_ends (P : ℕ) (hP : 0 < P) : logCoord P P = 0 ∧ logCoord P (2*P) = Real.log 2 := by
  have eP : (P : ℝ) ≠ 0 := by exact_mod_cast hP.ne'
  simp [logCoord, Nat.cast_mul, eP]

private lemma logCoord_mem {P : ℕ} (hP : 0 < P) {p : ℕ} (hp : p ∈ Icc P (2*P)) :
    logCoord P p ∈ Set.Icc 0 (Real.log 2) := by
  obtain ⟨e0, e1⟩ := logCoord_ends P hP
  have H := logCoord_mono P hP
  have hle : P ≤ 2*P := by omega
  rw [← e0, ← e1]
  exact ⟨H (Set.left_mem_Icc.mpr hle) (mem_Icc.mp hp) (mem_Icc.mp hp).1,
    H (mem_Icc.mp hp) (Set.right_mem_Icc.mpr hle) (mem_Icc.mp hp).2⟩

/-- Ordinary partials in `log(p/P),log(q/Q)` give the familiar log-derivative criterion,
with *exact* length `log 2` in each variable and a corner bound only at the top right. -/
theorem variation_logCoord {f fx fy fxy : ℝ → ℝ → ℂ} {A X Y Z : ℝ}
    (H : BoxDerivs (Set.Icc 0 (Real.log 2)) (Set.Icc 0 (Real.log 2)) f fx fy fxy X Y Z)
    (h0 : ‖f (Real.log 2) (Real.log 2)‖ ≤ A) {P Q : ℕ} (hP : 0 < P) (hQ : 0 < Q) :
    variation P (2*P) Q (2*Q) (fun p q ↦ f (logCoord P p) (logCoord Q q)) ≤
      A + (X+Y)*Real.log 2 + Z*(Real.log 2)^2 := by
  have E := variation_le_of_partials (convex_Icc ..) (convex_Icc ..) H (a := P) (b := 2*P)
    (c := Q) (d := 2*Q) (by omega) (by omega) (fun _ hp ↦ logCoord_mem hP hp) (fun _ hq ↦ logCoord_mem hQ hq)
    (by simpa only [(logCoord_ends P hP).2, (logCoord_ends Q hQ).2] using h0)
  have len (N : ℕ) (hN : 0 < N) : gridLength N (2*N) (logCoord N) = Real.log 2 := by
    rw [gridLength_of_monotoneOn (by omega) (logCoord_mono N hN), (logCoord_ends N hN).1, (logCoord_ends N hN).2, sub_zero]
  rw [len P hP, len Q hQ] at E
  exact E.trans_eq (by ring)

/-- Range of `z = (P/p)(Q/q)` on a full dyadic box. -/
def profileWindow : Set ℝ := Set.Icc (1/4) 1

/-- Ordinary, not logarithmic, derivative bounds for a complex profile on `[1/4,1]`.
Explicit witnesses avoid any need to differentiate identities known only on a closed set. -/
def ProfileBound (φ : ℝ → ℂ) (C0 C1 C2 : ℝ) : Prop :=
  ∃ φ₁ φ₂ : ℝ → ℂ, ∀ z ∈ profileWindow, HasDerivAt φ (φ₁ z) z ∧ HasDerivAt φ₁ (φ₂ z) z ∧
    ‖φ z‖ ≤ C0 ∧ ‖φ₁ z‖ ≤ C1 ∧ ‖φ₂ z‖ ≤ C2

theorem ProfileBound.of_deriv {φ : ℝ → ℂ} {C0 C1 C2 : ℝ}
    (h : ∀ z ∈ profileWindow, DifferentiableAt ℝ φ z ∧ DifferentiableAt ℝ (deriv φ) z ∧
      ‖φ z‖ ≤ C0 ∧ ‖deriv φ z‖ ≤ C1 ∧ ‖deriv (deriv φ) z‖ ≤ C2) : ProfileBound φ C0 C1 C2 :=
  ⟨deriv φ, deriv (deriv φ), fun z hz ↦ ⟨(h z hz).1.hasDerivAt, (h z hz).2.1.hasDerivAt,
    (h z hz).2.2⟩⟩

private abbrev halfUnit : Set ℝ := Set.Icc (1/2) 1

private lemma mul_mem_window {x y : ℝ} (hx : x ∈ halfUnit) (hy : y ∈ halfUnit) :
    x*y ∈ profileWindow := by
  obtain ⟨hx0, hx1⟩ := hx
  obtain ⟨hy0, hy1⟩ := hy
  constructor
  · calc _ = (1/2:ℝ)*(1/2) := by norm_num
         _ ≤ _ := mul_le_mul hx0 hy0 (by norm_num) (by linarith)
  · calc _ ≤ 1*1 := mul_le_mul hx1 hy1 (by linarith) zero_le_one
         _ = _ := one_mul _

private lemma norm_half_smul_le {x : ℝ} (hx : x ∈ halfUnit) (w : ℂ) : ‖x • w‖ ≤ ‖w‖ := by
  obtain ⟨hx0, hx1⟩ := hx
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ x)]
  exact mul_le_of_le_one_left (norm_nonneg _) hx1

theorem ProfileBound.nonneg {φ : ℝ → ℂ} {C0 C1 C2 : ℝ} (hφ : ProfileBound φ C0 C1 C2) :
    0 ≤ C0 ∧ 0 ≤ C1 ∧ 0 ≤ C2 := by
  obtain ⟨_, _, H⟩ := hφ
  obtain ⟨_, _, h0, h1, h2⟩ := H 1 (by norm_num [profileWindow])
  exact ⟨(norm_nonneg _).trans h0, (norm_nonneg _).trans h1, (norm_nonneg _).trans h2⟩

/-- The chain rule for `f(u,v)=φ(uv)` in reciprocal coordinates: the mixed derivative is
`uv • φ₂(uv) + φ₁(uv)`. Both coordinates lie in `[1/2,1]`. -/
theorem ProfileBound.product_derivs {φ : ℝ → ℂ} {C0 C1 C2 : ℝ} (hφ : ProfileBound φ C0 C1 C2) :
    ∃ fx fy fxy, BoxDerivs (Set.Icc (1/2) 1) (Set.Icc (1/2) 1) (fun u v ↦ φ (u*v)) fx fy fxy
      C1 C1 (C1+C2) := by
  obtain ⟨φ₁, φ₂, H⟩ := hφ
  refine ⟨fun u v ↦ v • φ₁ (u*v), fun u v ↦ u • φ₁ (u*v),
    fun u v ↦ u • (v • φ₂ (u*v)) + φ₁ (u*v), ?_⟩
  constructor
  · intro u hu v hv
    exact ((H _ (mul_mem_window hu hv)).1.scomp u (hasDerivAt_mul_const v)).hasDerivWithinAt
  · intro u hu v hv
    exact ((H _ (mul_mem_window hu hv)).1.scomp v (hasDerivAt_const_mul u)).hasDerivWithinAt
  · intro u hu v hv
    have E := (hasDerivAt_id u).fun_smul ((H _ (mul_mem_window hu hv)).2.1.scomp u (hasDerivAt_mul_const v))
    simpa only [id_eq, Function.comp_apply, one_smul] using E.hasDerivWithinAt (s := halfUnit)
  · intro u hu v hv
    exact (norm_half_smul_le hv _).trans (H _ (mul_mem_window hu hv)).2.2.2.1
  · intro u hu v hv
    exact (norm_half_smul_le hu _).trans (H _ (mul_mem_window hu hv)).2.2.2.1
  · intro u hu v hv
    rw [add_comm C1]; apply (norm_add_le _ _).trans (add_le_add _ (H _ (mul_mem_window hu hv)).2.2.2.1)
    exact ((norm_half_smul_le hu _).trans (norm_half_smul_le hv _)).trans (H _ (mul_mem_window hu hv)).2.2.2.2

/-- Sharp mesh-length cost for a reciprocal-coordinate profile (also useful with clipped
real dyadic scales). On a full dyadic grid, both mesh lengths are `1/2`. -/
theorem ProfileBound.variation_le {φ : ℝ → ℂ} {C0 C1 C2 : ℝ} (hφ : ProfileBound φ C0 C1 C2)
    {a b c d : ℕ} (hab : a ≤ b) (hcd : c ≤ d) {x y : ℕ → ℝ}
    (hx : ∀ i ∈ Icc a b, x i ∈ Set.Icc (1/2:ℝ) 1) (hy : ∀ j ∈ Icc c d, y j ∈ Set.Icc (1/2:ℝ) 1) :
    variation a b c d (fun p q ↦ φ (x p * y q)) ≤ C0 + C1 * gridLength a b x + C1 * gridLength c d y +
      (C1 + C2) * gridLength a b x * gridLength c d y := by
  obtain ⟨fx, fy, fxy, H⟩ := hφ.product_derivs
  refine variation_le_of_partials (convex_Icc ..) (convex_Icc ..) H hab hcd hx hy ?_
  obtain ⟨_, _, h⟩ := hφ
  exact (h _ (mul_mem_window (hx b (right_mem_Icc.mpr hab)) (hy d (right_mem_Icc.mpr hcd)))).2.2.1

/-- `P/p` on the natural grid; products of two such coordinates drive f129 §3. -/
noncomputable def recip (P p : ℕ) : ℝ := (P : ℝ) / p

private lemma recip_mem {P : ℕ} (hP : 0 < P) {p : ℕ} (hp : p ∈ Icc P (2*P)) :
    recip P p ∈ halfUnit := by
  obtain ⟨hp₁, hp₂⟩ := mem_Icc.mp hp
  have ep : 0 < (p : ℝ) := by exact_mod_cast lt_of_lt_of_le hP hp₁
  constructor
  · apply (le_div_iff₀ ep).2
    have : (p : ℝ) ≤ 2*P := by exact_mod_cast hp₂
    linarith
  · exact (div_le_one ep).2 (by exact_mod_cast hp₁)

private lemma gridLength_recip {P : ℕ} (hP : 0 < P) : gridLength P (2*P) (recip P) = 1/2 := by
  have eP : (P : ℝ) ≠ 0 := by exact_mod_cast hP.ne'
  rw [gridLength_of_antitoneOn (by omega)]
  · simp [recip, Nat.cast_mul, eP]; field_simp; norm_num
  · intro p hp q _ hpq
    have ep : 0 < (p : ℝ) := by exact_mod_cast lt_of_lt_of_le hP hp.1
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) ep (by exact_mod_cast hpq)

/-- Cost of a `C²` profile in `(P/p)(Q/q)` on a dyadic box, independent of `P,Q`. -/
theorem ProfileBound.variation_reciprocal {φ : ℝ → ℂ} {C0 C1 C2 : ℝ} (hφ : ProfileBound φ C0 C1 C2)
    {P Q : ℕ} (hP : 0 < P) (hQ : 0 < Q) :
    variation P (2*P) Q (2*Q) (fun p q ↦ φ (recip P p * recip Q q)) ≤ C0 + (5*C1 + C2)/4 := by
  have H := hφ.variation_le (a := P) (b := 2*P) (c := Q) (d := 2*Q) (by omega) (by omega)
    (fun _ hp ↦ recip_mem hP hp) (fun _ hq ↦ recip_mem hQ hq)
  rwa [gridLength_recip hP, gridLength_recip hQ, show C0 + C1*(1/2) + C1*(1/2) + (C1+C2)*(1/2)*(1/2) = C0 + (5*C1 + C2)/4
    by ring] at H

/-- Transfer a bilinear estimate to the smooth dyadic weight, retaining arbitrary separate
coefficients (so masks for endpoints, primality, residue classes etc. remain free). -/
theorem BilinearBound.reciprocal {s t : Finset ℕ} {K : ℕ → ℕ → ℂ} {B : ℝ} (hB : BilinearBound s t K B)
    {P Q : ℕ} (hP : 0 < P) (hQ : 0 < Q) (hs : s ⊆ Icc P (2*P)) (ht : t ⊆ Icc Q (2*Q))
    {φ : ℝ → ℂ} {C0 C1 C2 : ℝ} (hφ : ProfileBound φ C0 C1 C2) :
    BilinearBound s t (fun p q ↦ K p q * φ (recip P p * recip Q q)) (B * (C0 + (5*C1 + C2)/4)) :=
  (hB.weight hs ht _).mono (mul_le_mul_of_nonneg_left (hφ.variation_reciprocal hP hQ) hB.nonneg)

/-- The integer points of a closed dyadic interval with *real* scale `P`. -/
noncomputable def dyadic (P : ℝ) : Finset ℕ := Icc ⌈P⌉₊ ⌊2*P⌋₊

theorem mem_dyadic {P : ℝ} (hP : 0 ≤ P) {p : ℕ} : p ∈ dyadic P ↔ P ≤ (p : ℝ) ∧ (p : ℝ) ≤ 2*P := by
  rw [dyadic, mem_Icc, Nat.ceil_le]
  exact and_congr_right fun _ ↦ ⟨fun h ↦ (Nat.cast_le.mpr h).trans (Nat.floor_le (by positivity)), Nat.le_floor⟩

@[simp] theorem dyadic_natCast (N : ℕ) : dyadic (N : ℝ) = Icc N (2*N) := by
  unfold dyadic
  norm_cast; rw [Nat.ceil_natCast, Nat.floor_natCast]

private lemma real_recip_mem {P : ℝ} (hP : 0 < P) {p : ℕ} (hp : p ∈ dyadic P) :
    P / (p : ℝ) ∈ halfUnit := by
  obtain ⟨hl, hu⟩ := (mem_dyadic hP.le).mp hp
  have ep := hP.trans_le hl
  exact ⟨(le_div_iff₀ ep).2 (by linarith), (div_le_one ep).2 hl⟩

private lemma real_recip_length {P : ℝ} (hP : 0 < P) (hab : ⌈P⌉₊ ≤ ⌊2*P⌋₊) :
    gridLength ⌈P⌉₊ ⌊2*P⌋₊ (fun p ↦ P / p) ≤ 1/2 := by
  rw [gridLength_of_antitoneOn hab]
  · have e1 := (real_recip_mem hP (p := ⌈P⌉₊) (left_mem_Icc.mpr hab)).2
    have e2 := (real_recip_mem hP (p := ⌊2*P⌋₊) (right_mem_Icc.mpr hab)).1
    linarith
  · intro p hp q _ hpq
    have ep := hP.trans_le ((mem_dyadic hP.le).mp (mem_Icc.mpr hp)).1
    exact div_le_div_of_nonneg_left hP.le ep (by exact_mod_cast hpq)

/-- Real scales require no rounding loss: the total lengths of the two clipped reciprocal
meshes are at most `1/2`. This includes scales so small that the dyadic set is empty. -/
theorem ProfileBound.variation_reciprocal_real {φ : ℝ → ℂ} {C0 C1 C2 : ℝ} (hφ : ProfileBound φ C0 C1 C2)
    {P Q : ℝ} (hP : 0 < P) (hQ : 0 < Q) :
    variation ⌈P⌉₊ ⌊2*P⌋₊ ⌈Q⌉₊ ⌊2*Q⌋₊ (fun p q ↦ φ ((P/p)*(Q/q))) ≤ C0 + (5*C1+C2)/4 := by
  obtain ⟨nn0, nn1, nn2⟩ := hφ.nonneg
  by_cases hab : ⌈P⌉₊ ≤ ⌊2*P⌋₊
  · by_cases hcd : ⌈Q⌉₊ ≤ ⌊2*Q⌋₊
    · have hlen (a b : ℕ) (x : ℕ → ℝ) : 0 ≤ gridLength a b x := sum_nonneg fun i _ ↦ abs_nonneg _
      have E := hφ.variation_le hab hcd (fun _ hp ↦ real_recip_mem hP hp) (fun _ hq ↦ real_recip_mem hQ hq)
      refine E.trans (le_trans ?_ (le_of_eq (show C0 + C1*(1/2) + C1*(1/2) + (C1+C2)*(1/2)*(1/2) = C0 + (5*C1+C2)/4 by ring)))
      gcongr <;> first | exact hlen .. | exact real_recip_length hP hab | exact real_recip_length hQ hcd
    · simp only [variation, Icc_eq_empty_of_lt (lt_of_not_ge hcd), sum_empty, sum_const_zero]
      positivity
  · simp only [variation, Icc_eq_empty_of_lt (lt_of_not_ge hab), sum_empty]
    positivity

/-- Real dyadic scales, arbitrary (also empty) sparse subsets. -/
theorem BilinearBound.reciprocal_real {s t : Finset ℕ} {K : ℕ → ℕ → ℂ} {B : ℝ} (hB : BilinearBound s t K B)
    {P Q : ℝ} (hP : 0 < P) (hQ : 0 < Q) (hs : s ⊆ dyadic P) (ht : t ⊆ dyadic Q)
    {φ : ℝ → ℂ} {C0 C1 C2 : ℝ} (hφ : ProfileBound φ C0 C1 C2) :
    BilinearBound s t (fun p q ↦ K p q * φ ((P/p)*(Q/q))) (B * (C0 + (5*C1 + C2)/4)) :=
  (hB.weight hs ht _).mono (mul_le_mul_of_nonneg_left (hφ.variation_reciprocal_real hP hQ) hB.nonneg)

end Calculus

section Twist

variable {φ ψ : ℝ → ℂ} {A0 A1 A2 C0 C1 C2 : ℝ}

theorem ProfileBound.mono (h : ProfileBound φ A0 A1 A2) (h0 : A0 ≤ C0) (h1 : A1 ≤ C1)
    (h2 : A2 ≤ C2) : ProfileBound φ C0 C1 C2 := by
  obtain ⟨φ₁, φ₂, H⟩ := h
  refine ⟨φ₁, φ₂, fun z hz ↦ ?_⟩
  obtain ⟨d1, d2, n0, n1, n2⟩ := H z hz
  exact ⟨d1, d2, n0.trans h0, n1.trans h1, n2.trans h2⟩

private lemma norm_product_le {v w : ℂ} {V W : ℝ} (hv : ‖v‖ ≤ V) (hw : ‖w‖ ≤ W) :
    ‖v*w‖ ≤ V*W := by
  rw [norm_mul]; exact mul_le_mul hv hw (norm_nonneg _) ((norm_nonneg _).trans hv)

/-- Leibniz rule with the zeroth, first and second derivative costs separated. -/
theorem ProfileBound.mul (hφ : ProfileBound φ A0 A1 A2) (hψ : ProfileBound ψ C0 C1 C2) :
    ProfileBound (fun z ↦ φ z * ψ z) (A0*C0) (A1*C0 + A0*C1) (A2*C0 + 2*A1*C1 + A0*C2) := by
  obtain ⟨φ₁, φ₂, H⟩ := hφ
  obtain ⟨ψ₁, ψ₂, G⟩ := hψ
  refine ⟨fun z ↦ φ₁ z * ψ z + φ z * ψ₁ z,
    fun z ↦ (φ₂ z * ψ z + φ₁ z * ψ₁ z) + (φ₁ z * ψ₁ z + φ z * ψ₂ z), fun z hz ↦ ?_⟩
  obtain ⟨dφ, ddφ, p0, p1, p2⟩ := H z hz
  obtain ⟨dψ, ddψ, q0, q1, q2⟩ := G z hz
  refine ⟨dφ.fun_mul dψ, (ddφ.fun_mul dψ).add (dφ.fun_mul ddψ), norm_product_le p0 q0,
    (norm_add_le _ _).trans (add_le_add (norm_product_le p1 q0) (norm_product_le p0 q1)), ?_⟩
  calc _ ≤ (A2*C0 + A1*C1) + (A1*C1 + A0*C2) := (norm_add_le _ _).trans (add_le_add
        ((norm_add_le _ _).trans (add_le_add (norm_product_le p2 q0) (norm_product_le p1 q1)))
        ((norm_add_le _ _).trans (add_le_add (norm_product_le p1 q1) (norm_product_le p0 q2))))
       _ = _ := by ring

/-- Standard additive phase, with `2π` included: `phase k z = e(k z)`. -/
noncomputable def phase (k z : ℝ) : ℂ := Real.fourierChar (k*z)

/-- Angular frequency in the ordinary derivative estimates. -/
noncomputable def omegaAbs (k : ℝ) : ℝ := 2 * Real.pi * |k|

theorem profileBound_phase (k : ℝ) : ProfileBound (phase k) 1 (omegaAbs k) ((omegaAbs k)^2) := by
  let c : ℂ := (k : ℂ) * (2 * Real.pi * Complex.I)
  have hc : ‖c‖ = omegaAbs k := by
    simp [c, omegaAbs, Real.norm_eq_abs, abs_of_pos Real.pi_pos, mul_comm]
  have e (z : ℝ) : HasDerivAt (phase k) (c * phase k z) z := by
    change HasDerivAt (fun x ↦ (Real.fourierChar (k*x) : ℂ)) _ _
    simpa only [phase, c, Complex.real_smul, mul_assoc, Function.comp_def] using
      (Real.hasDerivAt_fourierChar (k*z)).scomp z (hasDerivAt_const_mul k)
  refine ⟨fun z ↦ c * phase k z, fun z ↦ c * (c * phase k z), fun z _ ↦ ⟨e z, (e z).const_mul c, ?_⟩⟩
  have e0 : ‖phase k z‖ = 1 := Circle.norm_coe _
  simp only [norm_mul, hc, e0, mul_one, pow_two, le_refl, and_self]

/-- Multiplication by the real twist inside partial summation; `k` may have either sign. -/
theorem ProfileBound.twist (h : ProfileBound φ C0 C1 C2) (k : ℝ) :
    ProfileBound (fun z ↦ φ z * phase k z) C0 (C1 + C0*omegaAbs k)
      (C2 + 2*C1*omegaAbs k + C0*(omegaAbs k)^2) := by
  simpa only [mul_one] using h.mul (profileBound_phase k)

private theorem twist_cost_le {U : ℝ} (hU : 0 ≤ U) (k : ℝ) :
    U + (5*(U + U*omegaAbs k) + (U + 2*U*omegaAbs k + U*(omegaAbs k)^2))/4 ≤
      16*U*(1+|k|)^2 := by
  have hn : 0 ≤ omegaAbs k := by unfold omegaAbs; positivity
  have hw : omegaAbs k ≤ 8*|k| := by
    unfold omegaAbs
    exact mul_le_mul_of_nonneg_right (by linarith [Real.pi_le_four]) (abs_nonneg k)
  calc
    _ = U*((10 + 7*omegaAbs k + (omegaAbs k)^2)/4) := by ring
    _ ≤ U*((10 + 7*(8*|k|) + (8*|k|)^2)/4) := by gcongr
    _ ≤ U*(16*(1+|k|)^2) := by
      apply mul_le_mul_of_nonneg_left _ hU
      nlinarith [abs_nonneg k]
    _ = _ := by ring

/-- Convenient uniform majorant with an explicit absolute constant, expressed using the
frequency in *cycles*, not the angular frequency. -/
theorem BilinearBound.reciprocal_twist {s t : Finset ℕ} {K : ℕ → ℕ → ℂ} {B : ℝ} (hB : BilinearBound s t K B)
    {P Q : ℕ} (hP : 0 < P) (hQ : 0 < Q) (hs : s ⊆ Icc P (2*P)) (ht : t ⊆ Icc Q (2*Q))
    {φ : ℝ → ℂ} {U : ℝ} (hφ : ProfileBound φ U U U) (k : ℝ) :
    BilinearBound s t (fun p q ↦ K p q * (φ (recip P p * recip Q q) * phase k (recip P p * recip Q q)))
      (B * (16 * U * (1+|k|)^2)) := by
  exact (hB.reciprocal hP hQ hs ht (hφ.twist k)).mono (mul_le_mul_of_nonneg_left (twist_cost_le hφ.nonneg.1 k) hB.nonneg)

theorem BilinearBound.reciprocal_twist_real {s t : Finset ℕ} {K : ℕ → ℕ → ℂ} {B : ℝ} (hB : BilinearBound s t K B)
    {P Q : ℝ} (hP : 0 < P) (hQ : 0 < Q) (hs : s ⊆ dyadic P) (ht : t ⊆ dyadic Q)
    {φ : ℝ → ℂ} {U : ℝ} (hφ : ProfileBound φ U U U) (k : ℝ) :
    BilinearBound s t (fun p q ↦ K p q * (φ ((P/p)*(Q/q)) * phase k ((P/p)*(Q/q))))
      (B * (16 * U * (1+|k|)^2)) :=
  (hB.reciprocal_real hP hQ hs ht (hφ.twist k)).mono (mul_le_mul_of_nonneg_left (twist_cost_le hφ.nonneg.1 k) hB.nonneg)

end Twist

section PoissonWeight

/-- Rescale a profile using just three scale-invariant, ordinary derivative majorants.
Unlike an estimate by unweighted sup norms before dilation this is uniform in `r`. -/
theorem profileBound_dilate {G G₁ G₂ : ℝ → ℂ} {M0 M1 M2 : ℝ}
    (dG : ∀ w, HasDerivAt G (G₁ w) w) (ddG : ∀ w, HasDerivAt G₁ (G₂ w) w)
    (h0 : ∀ w, ‖G w‖ ≤ M0) (h1 : ∀ w, |w| * ‖G₁ w‖ ≤ M1) (h2 : ∀ w, |w|^2 * ‖G₂ w‖ ≤ M2)
    (l r : ℝ) : ProfileBound (fun z ↦ l • G (r*z)) (|l| *M0) (|l| *(4*M1)) (|l| *(16*M2)) := by
  refine ⟨fun z ↦ l • r • G₁ (r*z), fun z ↦ l • r • r • G₂ (r*z), fun z hz ↦ ?_⟩
  have E1 := ((dG _).scomp z (hasDerivAt_const_mul r)).const_smul l
  have E2 := (((ddG _).scomp z (hasDerivAt_const_mul r)).const_smul r).const_smul l
  refine ⟨E1, E2, ?_, ?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs]; gcongr; exact h0 _
  all_goals
    obtain ⟨hz0, _⟩ := hz
    have hr : |r| ≤ 4*|r*z| := by
      rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ z)]
      nlinarith [mul_nonneg (abs_nonneg r) (sub_nonneg.mpr hz0)]
    simp only [norm_smul, Real.norm_eq_abs]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg l)
  · calc
      _ ≤ (4*|r*z|) * ‖G₁ (r*z)‖ := by gcongr
      _ = 4*(|r*z| *‖G₁ (r*z)‖) := by ring
      _ ≤ _ := by gcongr; exact h1 _
  · calc
      _ ≤ (4*|r*z|) * ((4*|r*z|)*‖G₂ (r*z)‖) := by gcongr
      _ = 16*(|r*z|^2*‖G₂ (r*z)‖) := by ring
      _ ≤ _ := by gcongr; exact h2 _

/-- A bundled Schwartz function automatically supplies the weighted ordinary derivatives
needed by `profileBound_dilate`, from just the three diagonal seminorms. -/
theorem profileBound_schwartz_dilate (G : SchwartzMap ℝ ℂ) (l r : ℝ) :
    ProfileBound (fun z ↦ l • G (r*z)) (|l| * SchwartzMap.seminorm ℝ 0 0 G)
      (|l| *(4*SchwartzMap.seminorm ℝ 1 1 G)) (|l| *(16*SchwartzMap.seminorm ℝ 2 2 G)) := by
  refine profileBound_dilate (G₁ := deriv G) (G₂ := iteratedDeriv 2 G) G.hasDerivAt ?_ (G.norm_le_seminorm ℝ) ?_
    (G.le_seminorm' ℝ 2 2) l r
  · have D := (G.smooth 2).differentiable_iteratedDeriv' 1
    intro w
    simpa only [iteratedDeriv_succ (n := 1), iteratedDeriv_one] using (D w).hasDerivAt
  · intro w; simpa only [pow_one, iteratedDeriv_one] using G.le_seminorm' ℝ 1 1 w

/-- The fixed Schwartz function `G(w) = w • ψ(w)` where `ψ` is the Fourier profile. -/
noncomputable def momentProfile (ψ : SchwartzMap ℝ ℂ) : SchwartzMap ℝ ℂ :=
  SchwartzMap.smulLeftCLM ℂ (fun w : ℝ ↦ w) ψ

theorem momentProfile_apply (ψ : SchwartzMap ℝ ℂ) (w : ℝ) : momentProfile ψ w = w • ψ w :=
  SchwartzMap.smulLeftCLM_apply_apply (by fun_prop) ψ w

/-- Constant depending *only* on the Fourier profile `ψ`, not on any arithmetic or scale
parameter. The seminorm `(j,j)` controls `|w|^j ‖G⁽ʲ⁾(w)‖` for `G=momentProfile ψ`. -/
noncomputable def amplitudeConstant (ψ : SchwartzMap ℝ ℂ) : ℝ :=
  let G := momentProfile ψ
  max (SchwartzMap.seminorm ℝ 0 0 G) (max (4*SchwartzMap.seminorm ℝ 1 1 G) (16*SchwartzMap.seminorm ℝ 2 2 G))

/-- The normalized dyadic Poisson amplitude `τ ψ(hτ)` where `τ = τ₀ z`. -/
noncomputable def amplitude (ψ : ℝ → ℂ) (h τ₀ z : ℝ) : ℂ := (τ₀*z) • ψ (h*(τ₀*z))

/-- Full uniform `1/|h|` bound for the amplitude and *both ordinary derivatives* in `z`.
For a window `W : SchwartzMap ℝ ℂ` simply take `ψ = 𝓕 W`; there are no Fourier hypotheses to prove. -/
theorem profileBound_amplitude (ψ : SchwartzMap ℝ ℂ) {h : ℝ} (hh : h ≠ 0) (τ₀ : ℝ) :
    ProfileBound (amplitude ψ h τ₀) (amplitudeConstant ψ / |h|)
      (amplitudeConstant ψ / |h|) (amplitudeConstant ψ / |h|) := by
  have H := profileBound_schwartz_dilate (momentProfile ψ) h⁻¹ (h*τ₀)
  have E : (fun z ↦ h⁻¹ • momentProfile ψ (h*τ₀*z)) = amplitude ψ h τ₀ := by
    funext z
    rw [momentProfile_apply, smul_smul, amplitude]
    simp [mul_assoc, hh]
  rw [E, abs_inv] at H
  simp only [mul_comm (|h|⁻¹), ← div_eq_mul_inv] at H
  refine H.mono (div_le_div_of_nonneg_right (le_max_left ..) (abs_nonneg _)) ?_ ?_
  · exact div_le_div_of_nonneg_right ((le_max_left ..).trans (le_max_right ..)) (abs_nonneg _)
  · exact div_le_div_of_nonneg_right ((le_max_right ..).trans (le_max_right ..)) (abs_nonneg _)

/-- Removing the common dyadic normalization is an identity even if the other denominators
vanish (Lean's total division). Only the dyadic scales must be nonzero. -/
theorem scale_mul_ratios {P Q : ℝ} (hP : P ≠ 0) (hQ : Q ≠ 0) (A D p q : ℝ) :
    A / (D*P*Q) * ((P/p)*(Q/q)) = A / (D*p*q) := by
  simp only [div_eq_mul_inv, mul_inv_rev]
  calc _ = (P⁻¹*P)*(Q⁻¹*Q)*(A*(q⁻¹*(p⁻¹*D⁻¹))) := by ring
       _ = _ := by simp [hP, hQ]

theorem scale_mul_recip {P Q : ℕ} (hP : 0 < P) (hQ : 0 < Q) (A D : ℝ) (p q : ℕ) :
    A / (D * P * Q) * (recip P p * recip Q q) = A / (D * p * q) :=
  scale_mul_ratios (by exact_mod_cast hP.ne') (by exact_mod_cast hQ.ne') A D p q

/-- Untwisted f129 §3 transfer for the literal Poisson weight with `τ=X/(dpq)`. In the
real-oscillation branch the real phase is part of `K` and pays *no* variation cost. -/
theorem BilinearBound.poisson {s t : Finset ℕ} {K : ℕ → ℕ → ℂ} {B : ℝ} (hB : BilinearBound s t K B)
    {P Q : ℕ} (hP : 0 < P) (hQ : 0 < Q) (hs : s ⊆ Icc P (2*P)) (ht : t ⊆ Icc Q (2*Q))
    (ψ : SchwartzMap ℝ ℂ) {h : ℝ} (hh : h ≠ 0) (X d : ℝ) :
    BilinearBound s t (fun p q ↦ K p q * ((X/(d*p*q)) • ψ (h*(X/(d*p*q)))))
      (B * ((5/2) * amplitudeConstant ψ / |h|)) := by
  have H := hB.reciprocal hP hQ hs ht (profileBound_amplitude ψ hh (X/(d*P*Q)))
  simpa only [amplitude, scale_mul_recip hP hQ, show amplitudeConstant ψ / |h| +
      (5*(amplitudeConstant ψ / |h|) + amplitudeConstant ψ / |h|)/4 = (5/2)*amplitudeConstant ψ / |h| by ring] using H

/-- Twisted f129 §3 transfer: `F=|h u/(v d P Q)|` in *cycles*, so the explicit cost is
`16 Cψ (1+F)^2 / |h|`. No bound, sign or integrality restriction on `u` is needed. -/
theorem BilinearBound.poisson_twist {s t : Finset ℕ} {K : ℕ → ℕ → ℂ} {B : ℝ} (hB : BilinearBound s t K B)
    {P Q : ℕ} (hP : 0 < P) (hQ : 0 < Q) (hs : s ⊆ Icc P (2*P)) (ht : t ⊆ Icc Q (2*Q))
    (ψ : SchwartzMap ℝ ℂ) {h : ℝ} (hh : h ≠ 0) (X d u v : ℝ) :
    BilinearBound s t (fun p q ↦ K p q *
      (((X/(d*p*q)) • ψ (h*(X/(d*p*q)))) * (Real.fourierChar (h*u/(v*d*p*q)) : ℂ)))
      (B * (16 * amplitudeConstant ψ * (1 + |h*u/(v*d*P*Q)|)^2 / |h|)) := by
  let k := h*u/(v*d*P*Q)
  have H := hB.reciprocal_twist hP hQ hs ht (profileBound_amplitude ψ hh (X/(d*P*Q))) k
  simpa only [k, phase, amplitude, scale_mul_recip hP hQ, show
    16*(amplitudeConstant ψ / |h|)*(1+|k|)^2 = 16*amplitudeConstant ψ*(1+|k|)^2/|h| by ring] using H

/-- Literal Poisson weight, real dyadic scales. `mem_dyadic` is the real-inequality interface. -/
theorem BilinearBound.poisson_real {s t : Finset ℕ} {K : ℕ → ℕ → ℂ} {B : ℝ} (hB : BilinearBound s t K B)
    {P Q : ℝ} (hP : 0 < P) (hQ : 0 < Q) (hs : s ⊆ dyadic P) (ht : t ⊆ dyadic Q)
    (ψ : SchwartzMap ℝ ℂ) {h : ℝ} (hh : h ≠ 0) (X d : ℝ) :
    BilinearBound s t (fun p q ↦ K p q * ((X/(d*p*q)) • ψ (h*(X/(d*p*q)))))
      (B * ((5/2) * amplitudeConstant ψ / |h|)) := by
  have H := hB.reciprocal_real hP hQ hs ht (profileBound_amplitude ψ hh (X/(d*P*Q)))
  simpa only [amplitude, scale_mul_ratios hP.ne' hQ.ne', show amplitudeConstant ψ / |h| +
      (5*(amplitudeConstant ψ / |h|) + amplitudeConstant ψ / |h|)/4 = (5/2)*amplitudeConstant ψ / |h| by ring] using H

/-- Literal twisted Poisson weight, real dyadic scales. -/
theorem BilinearBound.poisson_twist_real {s t : Finset ℕ} {K : ℕ → ℕ → ℂ} {B : ℝ} (hB : BilinearBound s t K B)
    {P Q : ℝ} (hP : 0 < P) (hQ : 0 < Q) (hs : s ⊆ dyadic P) (ht : t ⊆ dyadic Q)
    (ψ : SchwartzMap ℝ ℂ) {h : ℝ} (hh : h ≠ 0) (X d u v : ℝ) :
    BilinearBound s t (fun p q ↦ K p q *
      (((X/(d*p*q)) • ψ (h*(X/(d*p*q)))) * (Real.fourierChar (h*u/(v*d*p*q)) : ℂ)))
      (B * (16 * amplitudeConstant ψ * (1 + |h*u/(v*d*P*Q)|)^2 / |h|)) := by
  let k := h*u/(v*d*P*Q)
  have H := hB.reciprocal_twist_real hP hQ hs ht (profileBound_amplitude ψ hh (X/(d*P*Q))) k
  simpa only [k, phase, amplitude, scale_mul_ratios hP.ne' hQ.ne', show
    16*(amplitudeConstant ψ / |h|)*(1+|k|)^2 = 16*amplitudeConstant ψ*(1+|k|)^2/|h| by ring] using H

end PoissonWeight

end AbelOne
