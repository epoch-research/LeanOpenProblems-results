import Submission.HamSandwich

/-!
# Algebraic Geometry & Polynomial Partitioning Helpers for Erdős Problem 1083

This module proves the algebraic geometry lemmas in `Erdos1083`:
1. `card_signCell_line_inter_le`, `card_signCell_line_inter_le'`,
   `card_signCell_line_inter_le_sum`, `card_signCell_affineLine_inter_le`:
   Warren / Milnor–Thom 1D line-cell crossing bounds for `signCell`.
2. `isHomogeneous_totalDegree_of_dvd`, `isHomogeneous_of_dvd`,
   `eval_ne_zero_of_isHomogeneous_irreducible`:
   homogeneous component factorization and absence of real projective roots for irreducible
   homogeneous bivariate polynomials of degree `≥ 2`.
3. `card_common_zeros_le_mul_totalDegree`, `card_common_lines_le_mul_totalDegree`:
   bivariate coprime Bézout theorem and 3D coprime line Bézout theorem via Sylvester resultants.
4. `card_lines_through_point_in_irreducible_surface`, `cone_vertex_cubic_ten_lines`:
   cone-vertex bound for lines through a point on an irreducible algebraic surface in `ℝ³`.
5. `line_subset_zeroLocus_of_dvd_directional_deriv`:
   univariate polynomial ODE / vector-field line containment lemma.
-/

open scoped Finset Polynomial

namespace Erdos1083

/-
## Part 1: Line-Cell Crossing Bound for `signCell`
-/
section LineCellCrossing

/-- Restriction of a multivariate polynomial `P : MvPolynomial (Fin d) ℝ` to the parameterized line
`s ↦ x₀ + s • v`. -/
noncomputable def lineRestriction {d : ℕ} (x₀ v : Fin d → ℝ) :
    MvPolynomial (Fin d) ℝ →ₐ[ℝ] Polynomial ℝ :=
  MvPolynomial.aeval fun k ↦ Polynomial.C (x₀ k) + Polynomial.C (v k) * Polynomial.X

lemma eval_lineRestriction {d : ℕ} (x₀ v : Fin d → ℝ) (P : MvPolynomial (Fin d) ℝ) (s : ℝ) :
    Polynomial.eval s (lineRestriction x₀ v P) = MvPolynomial.eval (x₀ + s • v) P := by
  change (Polynomial.aeval s).comp (lineRestriction x₀ v) P = MvPolynomial.aeval (x₀ + s • v) P
  congr 1
  apply MvPolynomial.algHom_ext
  intro k
  simp only [lineRestriction, AlgHom.comp_apply, MvPolynomial.aeval_X, map_add, map_mul,
    Polynomial.aeval_C, Polynomial.aeval_X, Algebra.algebraMap_self, RingHom.id_apply,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

private lemma natDegree_finset_sum_le {ι R : Type*} [Semiring R] (s : Finset ι)
    (f : ι → Polynomial R) (D : ℕ) (h : ∀ i ∈ s, (f i).natDegree ≤ D) :
    (∑ i ∈ s, f i).natDegree ≤ D := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (Polynomial.natDegree_add_le _ _).trans
      (max_le (h a (Finset.mem_insert_self a s))
        (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi)))

private lemma natDegree_finset_prod_le {ι R : Type*} [CommSemiring R] (s : Finset ι)
    (f : ι → Polynomial R) :
    (∏ i ∈ s, f i).natDegree ≤ ∑ i ∈ s, (f i).natDegree := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact Polynomial.natDegree_mul_le.trans (Nat.add_le_add_left ih _)

lemma natDegree_lineRestriction_le {d : ℕ} (x₀ v : Fin d → ℝ) (P : MvPolynomial (Fin d) ℝ) :
    (lineRestriction x₀ v P).natDegree ≤ P.totalDegree := by
  classical
  conv_lhs => rw [P.as_sum, map_sum]
  refine natDegree_finset_sum_le P.support
    (fun m ↦ lineRestriction x₀ v (MvPolynomial.monomial m (MvPolynomial.coeff m P)))
    P.totalDegree fun m hm ↦ ?_
  rw [lineRestriction, MvPolynomial.aeval_monomial, Polynomial.algebraMap_eq]
  have hlin : ∀ k : Fin d,
      (Polynomial.C (x₀ k) + Polynomial.C (v k) * Polynomial.X).natDegree ≤ 1 := by
    intro k
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · simp
    · exact Polynomial.natDegree_mul_le.trans (by simp)
  have hprod : (m.prod fun k e ↦
      (Polynomial.C (x₀ k) + Polynomial.C (v k) * Polynomial.X) ^ e).natDegree ≤
        m.sum fun _ e ↦ e := by
    rw [Finsupp.prod, Finsupp.sum]
    refine (natDegree_finset_prod_le m.support _).trans ?_
    refine Finset.sum_le_sum fun k _ ↦ ?_
    exact (Polynomial.natDegree_pow_le).trans (by simpa using Nat.mul_le_mul_left (m k) (hlin k))
  exact Polynomial.natDegree_C_mul_le _ _ |>.trans (hprod.trans (MvPolynomial.le_totalDegree hm))

private lemma totalDegree_finset_prod_le {ι σ R : Type*} [CommSemiring R] (s : Finset ι)
    (f : ι → MvPolynomial σ R) :
    (∏ i ∈ s, f i).totalDegree ≤ ∑ i ∈ s, (f i).totalDegree := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add_left ih _)

private lemma signCell_disjoint {d t : ℕ} (A : Finset (Fin d → ℝ))
    (P : Fin t → MvPolynomial (Fin d) ℝ) {σ₁ σ₂ : Fin t → Bool} (hne : σ₁ ≠ σ₂) :
    Disjoint (signCell A P σ₁) (signCell A P σ₂) := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  have h1 := (Finset.mem_filter.mp hx₁).2 j
  have h2 := (Finset.mem_filter.mp hx₂).2 j
  cases hs₁ : σ₁ j <;> cases hs₂ : σ₂ j
  · exact hj (hs₁.trans hs₂.symm)
  · rw [hs₁] at h1; rw [hs₂] at h2; simp at h1 h2; linarith
  · rw [hs₁] at h1; rw [hs₂] at h2; simp at h1 h2; linarith
  · exact hj (hs₁.trans hs₂.symm)

/-- Parameterization of any 1-dimensional affine subspace `ℓ` in `Fin d → ℝ`. -/
lemma exists_line_param_of_finrank_eq_one {d : ℕ} (ℓ : AffineSubspace ℝ (Fin d → ℝ))
    (hℓ : Module.finrank ℝ ℓ.direction = 1) :
    ∃ x₀ v : Fin d → ℝ, x₀ ∈ ℓ ∧ v ≠ 0 ∧ v ∈ ℓ.direction ∧
      ∀ x : Fin d → ℝ, x ∈ ℓ ↔ ∃ s : ℝ, x = x₀ + s • v := by
  have hne_bot : ℓ ≠ ⊥ := by
    intro hbot
    rw [hbot, AffineSubspace.direction_bot, finrank_bot] at hℓ
    omega
  obtain ⟨x₀, hx₀⟩ := (AffineSubspace.nonempty_iff_ne_bot ℓ).mpr hne_bot
  obtain ⟨⟨v, hv_mem⟩, hv_ne, hv_span⟩ := finrank_eq_one_iff'.mp hℓ
  have hv_ne' : v ≠ 0 := fun h ↦ hv_ne (Subtype.ext h)
  refine ⟨x₀, v, hx₀, hv_ne', hv_mem, fun x ↦ ?_⟩
  constructor
  · intro hx
    have hsub : x - x₀ ∈ ℓ.direction := by
      simpa [vsub_eq_sub] using AffineSubspace.vsub_mem_direction hx hx₀
    obtain ⟨s, hs⟩ := hv_span ⟨x - x₀, hsub⟩
    have hs' : s • v = x - x₀ := congrArg Subtype.val hs
    exact ⟨s, by rw [hs', add_sub_cancel]⟩
  · rintro ⟨s, rfl⟩
    have hsmul : s • v ∈ ℓ.direction := ℓ.direction.smul_mem s hv_mem
    simpa [vadd_eq_add, add_comm] using AffineSubspace.vadd_mem_of_mem_direction hsmul hx₀

/-- **Line-Cell Crossing Bound for `signCell`**:
If each `P j` restricts to a non-identically-zero polynomial along `s ↦ x₀ + s • v`, then the
line `{x₀ + s • v | s : ℝ}` meets at most `1 + (∏ j, P j).totalDegree` open sign cells. -/
theorem card_signCell_line_inter_le {d t : ℕ} (A : Finset (Fin d → ℝ))
    (P : Fin t → MvPolynomial (Fin d) ℝ) (x₀ v : Fin d → ℝ)
    [DecidablePred fun σ : Fin t → Bool ↦ ∃ s : ℝ, x₀ + s • v ∈ signCell A P σ]
    (hP : ∀ j : Fin t, ∃ s : ℝ, MvPolynomial.eval (x₀ + s • v) (P j) ≠ 0) :
    #(Finset.univ.filter fun σ : Fin t → Bool ↦ ∃ s : ℝ, x₀ + s • v ∈ signCell A P σ) ≤
      1 + (∏ j : Fin t, P j).totalDegree := by
  let C : Finset (Fin t → Bool) :=
    Finset.univ.filter fun σ : Fin t → Bool ↦ ∃ s : ℝ, x₀ + s • v ∈ signCell A P σ
  change #C ≤ 1 + (∏ j : Fin t, P j).totalDegree
  classical
  rcases Nat.eq_zero_or_pos #C with hC0 | hCpos
  · omega
  obtain ⟨m, hm⟩ : ∃ m : ℕ, #C = m + 1 := ⟨#C - 1, by omega⟩
  let f : C → ℝ := fun σ ↦ Classical.choose (Finset.mem_filter.mp σ.2).2
  have hf_mem : ∀ σ : C, x₀ + f σ • v ∈ signCell A P σ.1 :=
    fun σ ↦ Classical.choose_spec (Finset.mem_filter.mp σ.2).2
  have hf_inj : Function.Injective f := by
    intro σ₁ σ₂ hfeq
    by_contra hne
    have hne_val : σ₁.1 ≠ σ₂.1 := fun h ↦ hne (Subtype.ext h)
    have hdisj := signCell_disjoint A P hne_val
    have hx₁ := hf_mem σ₁
    have hx₂ : x₀ + f σ₁ • v ∈ signCell A P σ₂.1 := hfeq ▸ hf_mem σ₂
    exact Finset.disjoint_left.mp hdisj hx₁ hx₂
  let S : Finset ℝ := Finset.univ.image f
  have hS_card : #S = m + 1 := by
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_coe, hm]
  let e : Fin (m + 1) ↪o ℝ := S.orderEmbOfFin hS_card
  have he_mem : ∀ k : Fin (m + 1), ∃ σ : C, f σ = e k := by
    intro k
    have hk_mem : e k ∈ S := S.orderEmbOfFin_mem hS_card k
    obtain ⟨σ, _, hσ⟩ := Finset.mem_image.mp hk_mem
    exact ⟨σ, hσ⟩
  let g : Fin (m + 1) → C := fun k ↦ Classical.choose (he_mem k)
  have hg_eq : ∀ k : Fin (m + 1), f (g k) = e k :=
    fun k ↦ Classical.choose_spec (he_mem k)
  have hg_cell : ∀ k : Fin (m + 1), x₀ + e k • v ∈ signCell A P (g k).1 := by
    intro k
    rw [← hg_eq k]
    exact hf_mem (g k)
  have hg_ne : ∀ i : Fin m, (g i.castSucc).1 ≠ (g i.succ).1 := by
    intro i hval
    have hsub : g i.castSucc = g i.succ := Subtype.ext hval
    have heq : e i.castSucc = e i.succ := by rw [← hg_eq, ← hg_eq, hsub]
    exact i.castSucc_lt_succ.ne (e.injective heq)
  let q : Polynomial ℝ := lineRestriction x₀ v (∏ j : Fin t, P j)
  have hq_ne : q ≠ 0 := by
    rw [show q = ∏ j : Fin t, lineRestriction x₀ v (P j) from map_prod _ _ _]
    rw [Finset.prod_ne_zero_iff]
    intro j _ hqj
    obtain ⟨s, hs⟩ := hP j
    rw [← eval_lineRestriction, hqj, Polynomial.eval_zero] at hs
    exact hs rfl
  have hex_root : ∀ i : Fin m, ∃ r : ℝ,
      e i.castSucc < r ∧ r < e i.succ ∧ q.eval r = 0 := by
    intro i
    obtain ⟨j, hj⟩ := Function.ne_iff.mp (hg_ne i)
    let qj : Polynomial ℝ := lineRestriction x₀ v (P j)
    have h1 := (Finset.mem_filter.mp (hg_cell i.castSucc)).2 j
    have h2 := (Finset.mem_filter.mp (hg_cell i.succ)).2 j
    rw [← eval_lineRestriction] at h1 h2
    have hlt : e i.castSucc < e i.succ := e.strictMono i.castSucc_lt_succ
    have hcont : ContinuousOn (fun s ↦ qj.eval s) (Set.Icc (e i.castSucc) (e i.succ)) :=
      qj.continuous.continuousOn
    have hex_qj : ∃ r ∈ Set.Icc (e i.castSucc) (e i.succ), qj.eval r = 0 := by
      cases hb₁ : (g i.castSucc).1 j <;> cases hb₂ : (g i.succ).1 j
      · exact (hj (hb₁.trans hb₂.symm)).elim
      · rw [hb₁] at h1; rw [hb₂] at h2; simp at h1 h2
        exact intermediate_value_Icc hlt.le hcont ⟨h1.le, h2.le⟩
      · rw [hb₁] at h1; rw [hb₂] at h2; simp at h1 h2
        exact intermediate_value_Icc' hlt.le hcont ⟨h2.le, h1.le⟩
      · exact (hj (hb₁.trans hb₂.symm)).elim
    obtain ⟨r, ⟨hr_lo, hr_hi⟩, hr0⟩ := hex_qj
    have hr_ne_lo : r ≠ e i.castSucc := by
      rintro rfl
      cases hb₁ : (g i.castSucc).1 j <;> rw [hb₁] at h1 <;> simp at h1 <;> linarith
    have hr_ne_hi : r ≠ e i.succ := by
      rintro rfl
      cases hb₂ : (g i.succ).1 j <;> rw [hb₂] at h2 <;> simp at h2 <;> linarith
    have hqj_dvd : qj ∣ q := by
      rw [show q = ∏ k : Fin t, lineRestriction x₀ v (P k) from map_prod _ _ _]
      exact Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
    obtain ⟨u, hu⟩ := hqj_dvd
    have hqr : q.eval r = 0 := by rw [hu, Polynomial.eval_mul, hr0, zero_mul]
    exact ⟨r, lt_of_le_of_ne hr_lo hr_ne_lo.symm, lt_of_le_of_ne hr_hi hr_ne_hi, hqr⟩
  let r : Fin m → ℝ := fun i ↦ Classical.choose (hex_root i)
  have hr_spec : ∀ i : Fin m,
      e i.castSucc < r i ∧ r i < e i.succ ∧ q.eval (r i) = 0 :=
    fun i ↦ Classical.choose_spec (hex_root i)
  have hr_strict : StrictMono r := by
    intro i₁ i₂ hi
    have hsucc_le : i₁.succ ≤ i₂.castSucc := hi
    calc r i₁ < e i₁.succ := (hr_spec i₁).2.1
      _ ≤ e i₂.castSucc := e.monotone hsucc_le
      _ < r i₂ := (hr_spec i₂).1
  have hsub_roots : Finset.univ.image r ⊆ q.roots.toFinset := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hq_ne]
    exact (hr_spec i).2.2
  have hm_le : m ≤ (∏ j : Fin t, P j).totalDegree := by
    calc m = #(Finset.univ.image r) := by
          rw [Finset.card_image_of_injective _ hr_strict.injective, Finset.card_fin]
      _ ≤ #q.roots.toFinset := Finset.card_le_card hsub_roots
      _ ≤ Multiset.card q.roots := Multiset.toFinset_card_le q.roots
      _ ≤ q.natDegree := Polynomial.card_roots' q
      _ ≤ (∏ j : Fin t, P j).totalDegree := natDegree_lineRestriction_le x₀ v _
  omega

/-- Sum-of-degrees bound for `card_signCell_line_inter_le`. -/
theorem card_signCell_line_inter_le_sum {d t : ℕ} (A : Finset (Fin d → ℝ))
    (P : Fin t → MvPolynomial (Fin d) ℝ) (x₀ v : Fin d → ℝ)
    [DecidablePred fun σ : Fin t → Bool ↦ ∃ s : ℝ, x₀ + s • v ∈ signCell A P σ]
    (hP : ∀ j : Fin t, ∃ s : ℝ, MvPolynomial.eval (x₀ + s • v) (P j) ≠ 0) :
    #(Finset.univ.filter fun σ : Fin t → Bool ↦ ∃ s : ℝ, x₀ + s • v ∈ signCell A P σ) ≤
      1 + ∑ j : Fin t, (P j).totalDegree :=
  (card_signCell_line_inter_le A P x₀ v hP).trans
    (Nat.add_le_add_left (totalDegree_finset_prod_le Finset.univ P) 1)

/-- Convenience wrapper for `card_signCell_line_inter_le` assuming `∏ j, P j` does not vanish
identically on the line `s ↦ x₀ + s • v`. -/
theorem card_signCell_line_inter_le' {d t : ℕ} (A : Finset (Fin d → ℝ))
    (P : Fin t → MvPolynomial (Fin d) ℝ) (x₀ v : Fin d → ℝ)
    [DecidablePred fun σ : Fin t → Bool ↦ ∃ s : ℝ, x₀ + s • v ∈ signCell A P σ]
    (hP : ∃ s : ℝ, MvPolynomial.eval (x₀ + s • v) (∏ j : Fin t, P j) ≠ 0) :
    #(Finset.univ.filter fun σ : Fin t → Bool ↦ ∃ s : ℝ, x₀ + s • v ∈ signCell A P σ) ≤
      1 + (∏ j : Fin t, P j).totalDegree := by
  obtain ⟨s, hs⟩ := hP
  rw [map_prod, Finset.prod_ne_zero_iff] at hs
  exact card_signCell_line_inter_le A P x₀ v fun j ↦ ⟨s, hs j (Finset.mem_univ j)⟩

/-- Convenience wrapper for `card_signCell_line_inter_le_sum` assuming `∏ j, P j` does not vanish
identically on the line `s ↦ x₀ + s • v`. -/
theorem card_signCell_line_inter_le_sum' {d t : ℕ} (A : Finset (Fin d → ℝ))
    (P : Fin t → MvPolynomial (Fin d) ℝ) (x₀ v : Fin d → ℝ)
    [DecidablePred fun σ : Fin t → Bool ↦ ∃ s : ℝ, x₀ + s • v ∈ signCell A P σ]
    (hP : ∃ s : ℝ, MvPolynomial.eval (x₀ + s • v) (∏ j : Fin t, P j) ≠ 0) :
    #(Finset.univ.filter fun σ : Fin t → Bool ↦ ∃ s : ℝ, x₀ + s • v ∈ signCell A P σ) ≤
      1 + ∑ j : Fin t, (P j).totalDegree :=
  (card_signCell_line_inter_le' A P x₀ v hP).trans
    (Nat.add_le_add_left (totalDegree_finset_prod_le Finset.univ P) 1)

/-- `AffineSubspace` version of `card_signCell_line_inter_le`: any affine line `ℓ` not contained in
the zero locus of `∏ j, P j` intersects at most `1 + (∏ j, P j).totalDegree` open sign cells. -/
theorem card_signCell_affineLine_inter_le {d t : ℕ} (A : Finset (Fin d → ℝ))
    (P : Fin t → MvPolynomial (Fin d) ℝ) (ℓ : AffineSubspace ℝ (Fin d → ℝ))
    [DecidablePred fun σ : Fin t → Bool ↦ ∃ x ∈ signCell A P σ, x ∈ ℓ]
    (hℓ : Module.finrank ℝ ℓ.direction = 1)
    (hP : ∃ x ∈ ℓ, MvPolynomial.eval x (∏ j : Fin t, P j) ≠ 0) :
    #(Finset.univ.filter fun σ : Fin t → Bool ↦ ∃ x ∈ signCell A P σ, x ∈ ℓ) ≤
      1 + (∏ j : Fin t, P j).totalDegree := by
  obtain ⟨x₀, v, _, _, _, hparam⟩ := exists_line_param_of_finrank_eq_one ℓ hℓ
  obtain ⟨x₁, hx₁_mem, hx₁_ne⟩ := hP
  obtain ⟨s₁, rfl⟩ := (hparam x₁).mp hx₁_mem
  let Cℓ : Finset (Fin t → Bool) :=
    Finset.univ.filter fun σ : Fin t → Bool ↦ ∃ x ∈ signCell A P σ, x ∈ ℓ
  change #Cℓ ≤ 1 + (∏ j : Fin t, P j).totalDegree
  classical
  have hfilter_eq : Cℓ =
      Finset.univ.filter fun σ : Fin t → Bool ↦ ∃ s : ℝ, x₀ + s • v ∈ signCell A P σ := by
    ext σ
    simp only [Cℓ, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨x, hx_cell, hx_line⟩
      obtain ⟨s, rfl⟩ := (hparam x).mp hx_line
      exact ⟨s, hx_cell⟩
    · rintro ⟨s, hs_cell⟩
      exact ⟨x₀ + s • v, hs_cell, (hparam _).mpr ⟨s, rfl⟩⟩
  rw [hfilter_eq]
  exact card_signCell_line_inter_le' A P x₀ v ⟨s₁, hx₁_ne⟩

/-- Sum-of-degrees `AffineSubspace` version of `card_signCell_affineLine_inter_le`. -/
theorem card_signCell_affineLine_inter_le_sum {d t : ℕ} (A : Finset (Fin d → ℝ))
    (P : Fin t → MvPolynomial (Fin d) ℝ) (ℓ : AffineSubspace ℝ (Fin d → ℝ))
    [DecidablePred fun σ : Fin t → Bool ↦ ∃ x ∈ signCell A P σ, x ∈ ℓ]
    (hℓ : Module.finrank ℝ ℓ.direction = 1)
    (hP : ∃ x ∈ ℓ, MvPolynomial.eval x (∏ j : Fin t, P j) ≠ 0) :
    #(Finset.univ.filter fun σ : Fin t → Bool ↦ ∃ x ∈ signCell A P σ, x ∈ ℓ) ≤
      1 + ∑ j : Fin t, (P j).totalDegree :=
  (card_signCell_affineLine_inter_le A P ℓ hℓ hP).trans
    (Nat.add_le_add_left (totalDegree_finset_prod_le Finset.univ P) 1)

end LineCellCrossing

/-
## Part 2: Homogeneous Component & Factorization Helpers
-/
section HomogeneousHelpers

/-- The top homogeneous component of any nonzero multivariate polynomial is nonzero. -/
lemma homogeneousComponent_totalDegree_ne_zero {σ R : Type*} [CommSemiring R]
    {P : MvPolynomial σ R} (hP : P ≠ 0) :
    MvPolynomial.homogeneousComponent P.totalDegree P ≠ 0 := by
  classical
  have hsup : P.support.Nonempty := MvPolynomial.support_nonempty.mpr hP
  obtain ⟨d, hd_mem, hd_eq⟩ :=
    Finset.exists_mem_eq_sup P.support hsup (fun s ↦ s.sum fun _ e ↦ e)
  intro hzero
  have hd_not : d ∉ (MvPolynomial.homogeneousComponent P.totalDegree P).support := by
    simp [hzero]
  rw [MvPolynomial.support_homogeneousComponent, Finset.mem_filter] at hd_not
  apply hd_not
  refine ⟨hd_mem, ?_⟩
  rw [MvPolynomial.totalDegree, hd_eq, Finsupp.degree_apply]
  rfl

/-- Evaluating a homogeneous polynomial of degree `D` on a scaled vector `c • v` scales by `c ^ D`. -/
lemma eval_smul_of_isHomogeneous {σ R : Type*} [CommSemiring R] {D : ℕ}
    {F : MvPolynomial σ R} (hF : F.IsHomogeneous D) (c : R) (v : σ → R) :
    MvPolynomial.eval (c • v) F = c ^ D * MvPolynomial.eval v F := by
  classical
  rw [← MvPolynomial.homogeneousComponent_eq_self hF, MvPolynomial.homogeneousComponent_apply,
    map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hd_deg : ∑ x ∈ d.support, d x = D := by
    rw [← Finsupp.degree_apply]
    exact (Finset.mem_filter.mp hd).2
  simp only [MvPolynomial.eval_monomial, Pi.smul_apply, smul_eq_mul]
  rw [← hd_deg, Finsupp.prod, Finsupp.prod]
  calc MvPolynomial.coeff d F * ∏ x ∈ d.support, (c * v x) ^ d x
      = MvPolynomial.coeff d F * ((∏ x ∈ d.support, c ^ d x) * ∏ x ∈ d.support, v x ^ d x) := by
        simp_rw [mul_pow, Finset.prod_mul_distrib]
    _ = c ^ (∑ x ∈ d.support, d x) * (MvPolynomial.coeff d F * ∏ x ∈ d.support, v x ^ d x) := by
        rw [Finset.prod_pow_eq_pow_sum]; ring

lemma eval_zero_of_isHomogeneous_pos {σ R : Type*} [CommSemiring R] {D : ℕ}
    {F : MvPolynomial σ R} (hF : F.IsHomogeneous D) (hD : 1 ≤ D) :
    MvPolynomial.eval 0 F = 0 := by
  have h := eval_smul_of_isHomogeneous hF (0 : R) (0 : σ → R)
  simpa [zero_pow (by omega : D ≠ 0)] using h

lemma not_isUnit_of_isHomogeneous_pos {σ R : Type*} [CommSemiring R] [Nontrivial R] {D : ℕ}
    {F : MvPolynomial σ R} (hF : F.IsHomogeneous D) (hD : 1 ≤ D) :
    ¬ IsUnit F := by
  intro hu
  have hu0 : IsUnit (MvPolynomial.eval 0 F) := hu.map (MvPolynomial.eval 0)
  rw [eval_zero_of_isHomogeneous_pos hF hD] at hu0
  exact not_isUnit_zero hu0

/-- Any divisor `P` of a nonzero homogeneous polynomial `F` over a domain is homogeneous of degree
`P.totalDegree`. -/
theorem isHomogeneous_totalDegree_of_dvd {σ R : Type*} [CommRing R] [IsDomain R] {D : ℕ}
    {F P : MvPolynomial σ R} (hF : F.IsHomogeneous D) (hF0 : F ≠ 0) (hdvd : P ∣ F) :
    P.IsHomogeneous P.totalDegree := by
  classical
  obtain ⟨Q, hF_eq⟩ := hdvd
  have hP0 : P ≠ 0 := fun h ↦ hF0 (by simp [hF_eq, h])
  have hQ0 : Q ≠ 0 := fun h ↦ hF0 (by simp [hF_eq, h])
  let SP : Finset ℕ :=
    (Finset.range (P.totalDegree + 1)).filter fun i ↦ MvPolynomial.homogeneousComponent i P ≠ 0
  let SQ : Finset ℕ :=
    (Finset.range (Q.totalDegree + 1)).filter fun j ↦ MvPolynomial.homogeneousComponent j Q ≠ 0
  have hSP_max : P.totalDegree ∈ SP :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self _),
      homogeneousComponent_totalDegree_ne_zero hP0⟩
  have hSQ_max : Q.totalDegree ∈ SQ :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self _),
      homogeneousComponent_totalDegree_ne_zero hQ0⟩
  let p_min : ℕ := SP.min' ⟨P.totalDegree, hSP_max⟩
  let q_min : ℕ := SQ.min' ⟨Q.totalDegree, hSQ_max⟩
  have hp_min_mem : p_min ∈ SP := Finset.min'_mem SP _
  have hq_min_mem : q_min ∈ SQ := Finset.min'_mem SQ _
  have hp_min_le : p_min ≤ P.totalDegree := Finset.min'_le SP _ hSP_max
  have hq_min_le : q_min ≤ Q.totalDegree := Finset.min'_le SQ _ hSQ_max
  have hP_sum : ∑ i ∈ SP, MvPolynomial.homogeneousComponent i P = P := by
    conv_rhs => rw [← MvPolynomial.sum_homogeneousComponent P]
    exact Finset.sum_subset (s₁ := SP) (Finset.filter_subset _ _) fun i hi hnot ↦ by
      by_contra hne
      exact hnot (Finset.mem_filter.mpr ⟨hi, hne⟩)
  have hQ_sum : ∑ j ∈ SQ, MvPolynomial.homogeneousComponent j Q = Q := by
    conv_rhs => rw [← MvPolynomial.sum_homogeneousComponent Q]
    exact Finset.sum_subset (s₁ := SQ) (Finset.filter_subset _ _) fun j hj hnot ↦ by
      by_contra hne
      exact hnot (Finset.mem_filter.mpr ⟨hj, hne⟩)
  have hcomp_mul : ∀ k : ℕ, MvPolynomial.homogeneousComponent k F =
      ∑ x ∈ SP ×ˢ SQ, if k = x.1 + x.2 then
        MvPolynomial.homogeneousComponent x.1 P * MvPolynomial.homogeneousComponent x.2 Q else 0 := by
    intro k
    conv_lhs => rw [hF_eq, ← hP_sum, ← hQ_sum, Finset.sum_mul_sum, ← Finset.sum_product']
    rw [map_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hhom : (MvPolynomial.homogeneousComponent x.1 P *
        MvPolynomial.homogeneousComponent x.2 Q).IsHomogeneous (x.1 + x.2) :=
      (MvPolynomial.homogeneousComponent_isHomogeneous x.1 P).mul
        (MvPolynomial.homogeneousComponent_isHomogeneous x.2 Q)
    exact MvPolynomial.homogeneousComponent_of_mem hhom
  -- Evaluate at `k = p_min + q_min`
  have hmin_eq_D : p_min + q_min = D := by
    have hne : MvPolynomial.homogeneousComponent (p_min + q_min) F ≠ 0 := by
      rw [hcomp_mul (p_min + q_min)]
      have hsingle : ∀ x ∈ SP ×ˢ SQ, x ≠ (p_min, q_min) →
          (if p_min + q_min = x.1 + x.2 then
            MvPolynomial.homogeneousComponent x.1 P * MvPolynomial.homogeneousComponent x.2 Q
          else 0) = 0 := by
        intro x hx hne_pair
        have hx1 : p_min ≤ x.1 := Finset.min'_le SP _ (Finset.mem_product.mp hx).1
        have hx2 : q_min ≤ x.2 := Finset.min'_le SQ _ (Finset.mem_product.mp hx).2
        have hsum_ne : p_min + q_min ≠ x.1 + x.2 := by
          intro hsum
          apply hne_pair
          ext <;> dsimp <;> omega
        simp [hsum_ne]
      rw [Finset.sum_eq_single (p_min, q_min) hsingle
        (fun hnot ↦ (hnot (Finset.mem_product.mpr ⟨hp_min_mem, hq_min_mem⟩)).elim)]
      simp only [↓reduceIte]
      exact mul_ne_zero (Finset.mem_filter.mp hp_min_mem).2 (Finset.mem_filter.mp hq_min_mem).2
    rw [MvPolynomial.homogeneousComponent_of_mem hF] at hne
    by_contra hneD
    simp [hneD] at hne
  -- Evaluate at `k = P.totalDegree + Q.totalDegree`
  have hmax_eq_D : P.totalDegree + Q.totalDegree = D := by
    have hne : MvPolynomial.homogeneousComponent (P.totalDegree + Q.totalDegree) F ≠ 0 := by
      rw [hcomp_mul (P.totalDegree + Q.totalDegree)]
      have hsingle : ∀ x ∈ SP ×ˢ SQ, x ≠ (P.totalDegree, Q.totalDegree) →
          (if P.totalDegree + Q.totalDegree = x.1 + x.2 then
            MvPolynomial.homogeneousComponent x.1 P * MvPolynomial.homogeneousComponent x.2 Q
          else 0) = 0 := by
        intro x hx hne_pair
        have hx1 : x.1 ≤ P.totalDegree := by
          have := (Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_product.mp hx).1).1)
          omega
        have hx2 : x.2 ≤ Q.totalDegree := by
          have := (Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_product.mp hx).2).1)
          omega
        have hsum_ne : P.totalDegree + Q.totalDegree ≠ x.1 + x.2 := by
          intro hsum
          apply hne_pair
          ext <;> dsimp <;> omega
        simp [hsum_ne]
      rw [Finset.sum_eq_single (P.totalDegree, Q.totalDegree) hsingle
        (fun hnot ↦ (hnot (Finset.mem_product.mpr ⟨hSP_max, hSQ_max⟩)).elim)]
      simp only [↓reduceIte]
      exact mul_ne_zero (Finset.mem_filter.mp hSP_max).2 (Finset.mem_filter.mp hSQ_max).2
    rw [MvPolynomial.homogeneousComponent_of_mem hF] at hne
    by_contra hneD
    simp [hneD] at hne
  have hp_eq : p_min = P.totalDegree := by omega
  have hSP_singleton : SP = {P.totalDegree} := by
    ext i
    simp only [Finset.mem_singleton]
    constructor
    · intro hi
      have h1 : P.totalDegree ≤ i := hp_eq ▸ Finset.min'_le SP i hi
      have h2 : i < P.totalDegree + 1 := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
      omega
    · rintro rfl
      exact hSP_max
  have hP_eq : P = MvPolynomial.homogeneousComponent P.totalDegree P := by
    conv_lhs => rw [← hP_sum]
    rw [hSP_singleton, Finset.sum_singleton]
  have hhom_top := MvPolynomial.homogeneousComponent_isHomogeneous P.totalDegree P
  rwa [← hP_eq] at hhom_top

/-- Existential form: any factor of a nonzero homogeneous polynomial over `ℝ` is homogeneous. -/
theorem isHomogeneous_of_dvd {σ : Type*} {D : ℕ} {F P : MvPolynomial σ ℝ}
    (hF : F.IsHomogeneous D) (hF0 : F ≠ 0) (hdvd : P ∣ F) :
    ∃ d : ℕ, P.IsHomogeneous d :=
  ⟨P.totalDegree, isHomogeneous_totalDegree_of_dvd hF hF0 hdvd⟩

/-- Every unit in `MvPolynomial σ R` (over an integral domain `R`) is a nonzero constant `C c`. -/
lemma eq_C_of_isUnit {σ R : Type*} [CommRing R] [IsDomain R] {U : MvPolynomial σ R}
    (hU : IsUnit U) : ∃ c : R, c ≠ 0 ∧ U = MvPolynomial.C c := by
  have hdvd : U ∣ (1 : MvPolynomial σ R) := hU.dvd
  have hhom : U.IsHomogeneous U.totalDegree :=
    isHomogeneous_totalDegree_of_dvd (MvPolynomial.isHomogeneous_one σ R) one_ne_zero hdvd
  have hdeg0 : U.totalDegree = 0 := by
    by_contra hne
    exact not_isUnit_of_isHomogeneous_pos hhom (by omega) hU
  have hUC : U = MvPolynomial.C (MvPolynomial.coeff 0 U) :=
    MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hdeg0
  refine ⟨MvPolynomial.coeff 0 U, ?_, hUC⟩
  intro hc0
  rw [hc0, map_zero] at hUC
  exact not_isUnit_zero (hUC ▸ hU)

/-- Homogenization of a univariate polynomial `q : Polynomial ℝ` to degree `m` in `Fin 2`. -/
private noncomputable def homog2 (m : ℕ) (q : Polynomial ℝ) : MvPolynomial (Fin 2) ℝ :=
  ∑ k ∈ Finset.range (m + 1),
    MvPolynomial.C (q.coeff k) * MvPolynomial.X (0 : Fin 2) ^ k *
      MvPolynomial.X (1 : Fin 2) ^ (m - k)

private lemma homog2_isHomogeneous (m : ℕ) (q : Polynomial ℝ) :
    (homog2 m q).IsHomogeneous m := by
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun k hk ↦ ?_
  have hk_le : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hX0 : (MvPolynomial.X (0 : Fin 2) ^ k : MvPolynomial (Fin 2) ℝ).IsHomogeneous k := by
    simpa using (MvPolynomial.isHomogeneous_X ℝ (0 : Fin 2)).pow k
  have hX1 :
      (MvPolynomial.X (1 : Fin 2) ^ (m - k) : MvPolynomial (Fin 2) ℝ).IsHomogeneous (m - k) := by
    simpa using (MvPolynomial.isHomogeneous_X ℝ (1 : Fin 2)).pow (m - k)
  have hmul : (MvPolynomial.C (q.coeff k) * MvPolynomial.X (0 : Fin 2) ^ k *
      MvPolynomial.X (1 : Fin 2) ^ (m - k)).IsHomogeneous (k + (m - k)) :=
    (hX0.C_mul (q.coeff k)).mul hX1
  rw [Nat.add_sub_of_le hk_le] at hmul
  exact hmul

private lemma homog2_dehomog_eq {D : ℕ} {F : MvPolynomial (Fin 2) ℝ} (hF : F.IsHomogeneous D) :
    homog2 D (MvPolynomial.aeval ![Polynomial.X, 1] F) = F := by
  classical
  have hlin : homog2 D (MvPolynomial.aeval ![Polynomial.X, 1] F) =
      ∑ d ∈ F.support.filter (fun c ↦ c.degree = D),
        homog2 D (MvPolynomial.aeval ![Polynomial.X, 1]
          (MvPolynomial.monomial d (MvPolynomial.coeff d F))) := by
    conv_lhs =>
      rw [← MvPolynomial.homogeneousComponent_eq_self hF, MvPolynomial.homogeneousComponent_apply,
        map_sum]
    unfold homog2
    simp_rw [Polynomial.finsetSum_coeff, map_sum, Finset.sum_mul]
    exact Finset.sum_comm
  rw [hlin]
  conv_rhs =>
    rw [← MvPolynomial.homogeneousComponent_eq_self hF, MvPolynomial.homogeneousComponent_apply]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hd_deg : d 0 + d 1 = D := by
    have h1 : d.degree = D := (Finset.mem_filter.mp hd).2
    rw [Finsupp.degree_apply] at h1
    have h2 : ∑ i ∈ d.support, d i = ∑ i : Fin 2, d i :=
      Finset.sum_subset (Finset.subset_univ _) fun i _ hnot ↦ Finsupp.notMem_support_iff.mp hnot
    rw [h2, Fin.sum_univ_two] at h1
    exact h1
  have haeval : MvPolynomial.aeval ![Polynomial.X, 1]
      (MvPolynomial.monomial d (MvPolynomial.coeff d F)) =
        Polynomial.C (MvPolynomial.coeff d F) * Polynomial.X ^ d 0 := by
    rw [MvPolynomial.aeval_monomial, Polynomial.algebraMap_eq,
      Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two]
    simp
  rw [haeval]
  unfold homog2
  have hd0_mem : d 0 ∈ Finset.range (D + 1) := Finset.mem_range.mpr (by omega)
  rw [Finset.sum_eq_single (d 0)]
  · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_pos rfl, mul_one,
      show D - d 0 = d 1 by omega, MvPolynomial.monomial_eq,
      Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two]
    ring
  · intro k _ hk_ne
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg hk_ne, mul_zero, map_zero,
      zero_mul, zero_mul]
  · intro hnot
    exact (hnot hd0_mem).elim

/-- Over `ℝ`, an irreducible homogeneous polynomial `F : MvPolynomial (Fin 2) ℝ` of degree `D ≥ 2`
has no nonzero real root. -/
theorem eval_ne_zero_of_isHomogeneous_irreducible {D : ℕ} {F : MvPolynomial (Fin 2) ℝ}
    (hF_hom : F.IsHomogeneous D) (hD : 2 ≤ D) (hF_irr : Irreducible F)
    (v : Fin 2 → ℝ) (hv : v ≠ 0) :
    MvPolynomial.eval v F ≠ 0 := by
  -- Helper assuming `w 1 ≠ 0`
  have aux : ∀ (G : MvPolynomial (Fin 2) ℝ), G.IsHomogeneous D → Irreducible G →
      ∀ w : Fin 2 → ℝ, w 1 ≠ 0 → MvPolynomial.eval w G ≠ 0 := by
    intro G hG_hom hG_irr w hw1 heval
    let t : ℝ := w 0 / w 1
    have hw_eq : w = w 1 • ![t, 1] := by
      ext i
      fin_cases i <;> simp [t, mul_div_cancel₀ _ hw1]
    rw [hw_eq, eval_smul_of_isHomogeneous hG_hom] at heval
    have ht0 : MvPolynomial.eval ![t, 1] G = 0 :=
      (mul_eq_zero.mp heval).resolve_left (pow_ne_zero D hw1)
    let p : Polynomial ℝ := MvPolynomial.aeval ![Polynomial.X, 1] G
    have hp_ne : p ≠ 0 := by
      intro hp0
      have hG0 : G = 0 := by
        rw [← homog2_dehomog_eq hG_hom]
        change homog2 D p = 0
        simp [homog2, hp0]
      exact hG_irr.ne_zero hG0
    have hp_deg : p.natDegree ≤ D := by
      have h1 : p = lineRestriction ![0, 1] ![1, 0] G := by
        dsimp only [p]
        congr 1
        apply MvPolynomial.algHom_ext
        intro i
        fin_cases i <;> simp [lineRestriction]
      rw [h1]
      exact (natDegree_lineRestriction_le _ _ G).trans hG_hom.totalDegree_le
    have hp_root : Polynomial.IsRoot p t := by
      change (Polynomial.aeval t).comp (MvPolynomial.aeval ![Polynomial.X, (1 : Polynomial ℝ)]) G = 0
      have hcomp :
          (Polynomial.aeval t).comp (MvPolynomial.aeval ![Polynomial.X, (1 : Polynomial ℝ)]) =
            MvPolynomial.aeval (![t, 1] : Fin 2 → ℝ) := by
        apply MvPolynomial.algHom_ext
        intro i
        fin_cases i <;> simp
      rw [hcomp]
      exact ht0
    obtain ⟨r, hr_eq⟩ := Polynomial.dvd_iff_isRoot.mpr hp_root
    have hr_ne : r ≠ 0 := fun hr0 ↦ hp_ne (by simp [hr_eq, hr0])
    have hr_deg : r.natDegree ≤ D - 1 := by
      have hmul_deg : p.natDegree = (Polynomial.X - Polynomial.C t).natDegree + r.natDegree := by
        rw [hr_eq, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero t) hr_ne]
      rw [Polynomial.natDegree_X_sub_C] at hmul_deg
      omega
    let L : MvPolynomial (Fin 2) ℝ :=
      MvPolynomial.X 0 - MvPolynomial.C t * MvPolynomial.X 1
    let R : MvPolynomial (Fin 2) ℝ := homog2 (D - 1) r
    have hL_hom : L.IsHomogeneous 1 :=
      (MvPolynomial.isHomogeneous_X ℝ 0).sub ((MvPolynomial.isHomogeneous_X ℝ 1).C_mul t)
    have hR_hom : R.IsHomogeneous (D - 1) := homog2_isHomogeneous (D - 1) r
    have hLR_hom : (L * R).IsHomogeneous D := by
      have h := hL_hom.mul hR_hom
      rwa [show 1 + (D - 1) = D by omega] at h
    have haeval_R : MvPolynomial.aeval ![Polynomial.X, 1] R = r := by
      change MvPolynomial.aeval ![Polynomial.X, 1] (homog2 (D - 1) r) = r
      unfold homog2
      rw [map_sum]
      have hsum : (∑ k ∈ Finset.range (D - 1 + 1),
          MvPolynomial.aeval ![Polynomial.X, 1]
            (MvPolynomial.C (r.coeff k) * MvPolynomial.X 0 ^ k *
              MvPolynomial.X 1 ^ (D - 1 - k))) =
          ∑ k ∈ Finset.range (D - 1 + 1), Polynomial.C (r.coeff k) * Polynomial.X ^ k := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp
      rw [hsum]
      exact (r.as_sum_range_C_mul_X_pow' (by omega : r.natDegree < D - 1 + 1)).symm
    have haeval_L : MvPolynomial.aeval ![Polynomial.X, 1] L = Polynomial.X - Polynomial.C t := by
      simp [L]
    have haeval_LR : MvPolynomial.aeval ![Polynomial.X, 1] (L * R) = p := by
      rw [map_mul, haeval_L, haeval_R, ← hr_eq]
    have hG_prod : G = L * R := by
      rw [← homog2_dehomog_eq hG_hom, ← homog2_dehomog_eq hLR_hom]
      change homog2 D p = homog2 D (MvPolynomial.aeval ![Polynomial.X, 1] (L * R))
      rw [haeval_LR]
    rcases hG_irr.isUnit_or_isUnit hG_prod with hLu | hRu
    · exact not_isUnit_of_isHomogeneous_pos hL_hom le_rfl hLu
    · exact not_isUnit_of_isHomogeneous_pos hR_hom (by omega) hRu
  by_cases hv1 : v 1 ≠ 0
  · exact aux F hF_hom hF_irr v hv1
  · push Not at hv1
    have hv0 : v 0 ≠ 0 := by
      intro hv0
      apply hv
      ext i
      fin_cases i <;> assumption
    let σ : Fin 2 ≃ Fin 2 := Equiv.swap 0 1
    let e := MvPolynomial.renameEquiv ℝ σ
    have hG_hom : (e F).IsHomogeneous D := hF_hom.rename_isHomogeneous
    have hG_irr : Irreducible (e F) := (MulEquiv.irreducible_iff e.toMulEquiv).mpr hF_irr
    have heval_eq : MvPolynomial.eval (v ∘ σ) (e F) = MvPolynomial.eval v F := by
      change MvPolynomial.eval (v ∘ σ) (MvPolynomial.rename σ F) = MvPolynomial.eval v F
      rw [MvPolynomial.eval_rename]
      have hcomp : (v ∘ σ) ∘ σ = v := by ext i; simp [σ]
      rw [hcomp]
    rw [← heval_eq]
    exact aux (e F) hG_hom hG_irr (v ∘ σ) (by simpa [σ] using hv0)

end HomogeneousHelpers

/-
## Part 3: Bivariate Coprime Bézout & 3D Line Bézout via Sylvester Resultant
-/
section Bezout

/-- Over `ℝ` (or any infinite domain), every nonzero multivariate polynomial evaluates to a nonzero
value at some point. -/
private lemma exists_eval_ne_zero {σ : Type*} {P : MvPolynomial σ ℝ} (hP : P ≠ 0) :
    ∃ x : σ → ℝ, MvPolynomial.eval x P ≠ 0 := by
  by_contra! hall
  exact hP (MvPolynomial.funext fun x ↦ by simp [hall x])

/-- Over a unique factorization domain `D`, the Sylvester resultant of two nonzero relatively prime
polynomials in `D[X]` is nonzero. -/
lemma resultant_ne_zero_of_isRelPrime {D : Type*} [CommRing D] [IsDomain D]
    [UniqueFactorizationMonoid D] {f g : D[X]} (hf : f ≠ 0) (_hg : g ≠ 0)
    (hrel : IsRelPrime f g) :
    f.resultant g ≠ 0 := by
  let K := FractionRing D
  have hinj : Function.Injective (algebraMap D K) := IsFractionRing.injective D K
  have hfK_ne : f.map (algebraMap D K) ≠ 0 :=
    fun h ↦ hf (Polynomial.map_injective _ hinj (by simpa using h))
  have hrel_K : IsRelPrime (f.map (algebraMap D K)) (g.map (algebraMap D K)) := by
    intro h hdf hdg
    have hh_ne : h ≠ 0 := ne_zero_of_dvd_ne_zero hfK_ne hdf
    let : NormalizedGCDMonoid D := Classical.arbitrary (NormalizedGCDMonoid D)
    let h_int : D[X] := IsLocalization.integerNormalization (nonZeroDivisors D) h
    obtain ⟨c, hc_mem, hc_eq⟩ :=
      IsLocalization.integerNormalization_spec (nonZeroDivisors D) h
    have hc_ne : (c : D) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hc_mem
    have hcK_ne : algebraMap D K c ≠ 0 := (map_ne_zero_iff (algebraMap D K) hinj).mpr hc_ne
    have hc_eq' : h_int.map (algebraMap D K) = Polynomial.C (algebraMap D K c) * h := by
      simpa [h_int, Algebra.smul_def, Polynomial.algebraMap_apply] using hc_eq
    have hhint_ne : h_int ≠ 0 := by
      intro hh0
      rw [hh0, Polynomial.map_zero] at hc_eq'
      exact mul_ne_zero (Polynomial.C_ne_zero.mpr hcK_ne) hh_ne hc_eq'.symm
    let p₀ : D[X] := h_int.primPart
    have hp₀_prim : p₀.IsPrimitive := h_int.isPrimitive_primPart
    have hcont_ne : h_int.content ≠ 0 := Polynomial.content_eq_zero_iff.not.mpr hhint_ne
    have hp₀_dvd_h : p₀.map (algebraMap D K) ∣ h := by
      refine ⟨Polynomial.C (algebraMap D K h_int.content) *
        Polynomial.C (algebraMap D K c)⁻¹, ?_⟩
      have hprim_eq := congrArg (Polynomial.map (algebraMap D K)) h_int.eq_C_content_mul_primPart
      rw [Polynomial.map_mul, Polynomial.map_C, hc_eq'] at hprim_eq
      symm
      calc p₀.map (algebraMap D K) *
            (Polynomial.C (algebraMap D K h_int.content) * Polynomial.C (algebraMap D K c)⁻¹)
          = Polynomial.C (algebraMap D K c)⁻¹ *
              (Polynomial.C (algebraMap D K h_int.content) * p₀.map (algebraMap D K)) := by ring
        _ = Polynomial.C (algebraMap D K c)⁻¹ * (Polynomial.C (algebraMap D K c) * h) := by
              rw [← hprim_eq]
        _ = (Polynomial.C (algebraMap D K c)⁻¹ * Polynomial.C (algebraMap D K c)) * h := by ring
        _ = h := by rw [← Polynomial.C_mul, inv_mul_cancel₀ hcK_ne, Polynomial.C_1, one_mul]
    have hp₀_dvd_f : p₀ ∣ f :=
      hp₀_prim.dvd_of_fraction_map_dvd_fraction_map (hp₀_dvd_h.trans hdf)
    have hp₀_dvd_g : p₀ ∣ g :=
      hp₀_prim.dvd_of_fraction_map_dvd_fraction_map (hp₀_dvd_h.trans hdg)
    have hp₀_unit : IsUnit p₀ := hrel hp₀_dvd_f hp₀_dvd_g
    exact Polynomial.isUnit_or_eq_zero_of_isUnit_integerNormalization_primPart hh_ne hp₀_unit
  have hcop_K : IsCoprime (f.map (algebraMap D K)) (g.map (algebraMap D K)) :=
    isRelPrime_iff_isCoprime.mp hrel_K
  have hres_K : (f.map (algebraMap D K)).resultant (g.map (algebraMap D K)) ≠ 0 :=
    Polynomial.resultant_ne_zero _ _ hcop_K
  rw [Polynomial.natDegree_map_eq_of_injective hinj f,
    Polynomial.natDegree_map_eq_of_injective hinj g, Polynomial.resultant_map_map] at hres_K
  exact fun h0 ↦ hres_K (by simp [h0])

private lemma totalDegree_finset_sum_le {ι σ R : Type*} [CommSemiring R] (s : Finset ι)
    (f : ι → MvPolynomial σ R) (D : ℕ) (h : ∀ i ∈ s, (f i).totalDegree ≤ D) :
    (∑ i ∈ s, f i).totalDegree ≤ D := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (MvPolynomial.totalDegree_add _ _).trans
      (max_le (h a (Finset.mem_insert_self a s))
        (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi)))

private lemma totalDegree_units_zsmul {σ R : Type*} [CommRing R] (u : ℤˣ)
    (P : MvPolynomial σ R) :
    (u • P).totalDegree ≤ P.totalDegree := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp [MvPolynomial.totalDegree_neg]

/-- Total-degree bound for the Sylvester resultant of `finSuccEquiv` polynomials whose `X 0`-degrees
equal their total degrees. -/
lemma totalDegree_resultant_finSuccEquiv_le {n : ℕ} (F G : MvPolynomial (Fin (n + 1)) ℝ)
    (hF : (MvPolynomial.finSuccEquiv ℝ n F).natDegree = F.totalDegree)
    (hG : (MvPolynomial.finSuccEquiv ℝ n G).natDegree = G.totalDegree) :
    ((MvPolynomial.finSuccEquiv ℝ n F).resultant
      (MvPolynomial.finSuccEquiv ℝ n G)).totalDegree ≤ F.totalDegree * G.totalDegree := by
  classical
  obtain ⟨f, hf_eq⟩ : ∃ f, f = MvPolynomial.finSuccEquiv ℝ n F := ⟨_, rfl⟩
  obtain ⟨g, hg_eq⟩ : ∃ g, g = MvPolynomial.finSuccEquiv ℝ n G := ⟨_, rfl⟩
  rw [← hf_eq] at hF ⊢
  rw [← hg_eq] at hG ⊢
  set m := F.totalDegree
  set k := G.totalDegree
  change (f.resultant g f.natDegree g.natDegree).totalDegree ≤ m * k
  rw [hF, hG, Polynomial.resultant, Matrix.det_apply]
  set M := Polynomial.sylvester f g m k
  refine totalDegree_finset_sum_le Finset.univ _ (m * k) fun σ _ ↦ ?_
  refine (totalDegree_units_zsmul (Equiv.Perm.sign σ) _).trans ?_
  by_cases hzero : ∃ j : Fin (m + k), M (σ j) j = 0
  · obtain ⟨j, hj⟩ := hzero
    rw [Finset.prod_eq_zero (f := fun i ↦ M (σ i) i) (Finset.mem_univ j) hj,
      MvPolynomial.totalDegree_zero]
    exact Nat.zero_le _
  · push Not at hzero
    let B : Fin (m + k) → ℕ :=
      fun j ↦ j.addCases (fun j₁ ↦ k + j₁.1) (fun j₂ ↦ m + j₂.1)
    have hentry : ∀ j : Fin (m + k), (M (σ j) j).totalDegree + (σ j).1 ≤ B j := by
      intro j
      have hne_j := hzero j
      revert hne_j
      refine j.addCases (fun j₁ hne_j ↦ ?_) (fun j₂ hne_j ↦ ?_)
      · simp only [M, Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left,
          Set.mem_Icc] at hne_j ⊢
        split_ifs at hne_j ⊢ with hIcc
        · simp only [B, Fin.addCases_left]
          rw [hg_eq] at hne_j
          have hdeg := MvPolynomial.totalDegree_coeff_finSuccEquiv_add_le G
            ((σ (Fin.castAdd k j₁)).1 - j₁.1) hne_j
          rw [← hg_eq] at hdeg
          omega
        · exact (hne_j rfl).elim
      · simp only [M, Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right,
          Set.mem_Icc] at hne_j ⊢
        split_ifs at hne_j ⊢ with hIcc
        · simp only [B, Fin.addCases_right]
          rw [hf_eq] at hne_j
          have hdeg := MvPolynomial.totalDegree_coeff_finSuccEquiv_add_le F
            ((σ (Fin.natAdd m j₂)).1 - j₂.1) hne_j
          rw [← hf_eq] at hdeg
          omega
        · exact (hne_j rfl).elim
    have hsum_le : (∑ j : Fin (m + k), (M (σ j) j).totalDegree) +
        ∑ j : Fin (m + k), (σ j).1 ≤ ∑ j : Fin (m + k), B j := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun j _ ↦ hentry j
    have hsum_perm : ∑ j : Fin (m + k), (σ j).1 = ∑ i : Fin (m + k), i.1 :=
      Fintype.sum_equiv σ (fun j ↦ (σ j).1) (fun i ↦ i.1) fun _ ↦ rfl
    have hsum_B : ∑ j : Fin (m + k), B j = m * k + ∑ i : Fin (m + k), i.1 := by
      rw [Fin.sum_univ_add, Fin.sum_univ_add]
      simp only [B, Fin.addCases_left, Fin.addCases_right, Fin.val_castAdd, Fin.val_natAdd]
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, smul_eq_mul, add_assoc]
    have hdeg_sum : ∑ j : Fin (m + k), (M (σ j) j).totalDegree ≤ m * k := by omega
    exact (totalDegree_finset_prod_le Finset.univ _).trans hdeg_sum

/-- Common zeros of `F` and `G` project to zeros of the Sylvester resultant of their `finSuccEquiv`
representations. -/
lemma eval_resultant_finSuccEquiv_eq_zero {n : ℕ} (F G : MvPolynomial (Fin (n + 1)) ℝ)
    (hf_pos : (MvPolynomial.finSuccEquiv ℝ n F).natDegree ≠ 0)
    (x : Fin (n + 1) → ℝ) (hxF : MvPolynomial.eval x F = 0) (hxG : MvPolynomial.eval x G = 0) :
    MvPolynomial.eval (Fin.tail x)
      ((MvPolynomial.finSuccEquiv ℝ n F).resultant (MvPolynomial.finSuccEquiv ℝ n G)) = 0 := by
  let f := MvPolynomial.finSuccEquiv ℝ n F
  let g := MvPolynomial.finSuccEquiv ℝ n G
  obtain ⟨p, q, _, _, hpq⟩ :=
    Polynomial.exists_mul_add_mul_eq_C_resultant f g le_rfl le_rfl (Or.inl hf_pos)
  let s : Fin n → ℝ := Fin.tail x
  let y : ℝ := x 0
  have hx_cons : Fin.cons y s = x := Fin.cons_self_tail x
  have hf_eval : Polynomial.eval y (Polynomial.map (MvPolynomial.eval s) f) = 0 := by
    rw [← MvPolynomial.eval_eq_eval_mv_eval' s y F, hx_cons, hxF]
  have hg_eval : Polynomial.eval y (Polynomial.map (MvPolynomial.eval s) g) = 0 := by
    rw [← MvPolynomial.eval_eq_eval_mv_eval' s y G, hx_cons, hxG]
  have h := congrArg (fun H : (MvPolynomial (Fin n) ℝ)[X] ↦
    Polynomial.eval y (Polynomial.map (MvPolynomial.eval s) H)) hpq
  simpa [Polynomial.map_add, Polynomial.map_mul, Polynomial.eval_add, Polynomial.eval_mul,
    hf_eval, hg_eval] using h.symm

/-- Total degree does not increase under `aeval` by polynomials of total degree at most `1`. -/
private lemma totalDegree_aeval_le_of_le_one {σ τ : Type*} (g : σ → MvPolynomial τ ℝ)
    (hg : ∀ i : σ, (g i).totalDegree ≤ 1) (P : MvPolynomial σ ℝ) :
    (MvPolynomial.aeval g P).totalDegree ≤ P.totalDegree := by
  classical
  conv_lhs => rw [P.as_sum, map_sum]
  refine totalDegree_finset_sum_le P.support
    (fun m ↦ MvPolynomial.aeval g (MvPolynomial.monomial m (MvPolynomial.coeff m P)))
    P.totalDegree fun m hm ↦ ?_
  rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq]
  have hC : (MvPolynomial.C (MvPolynomial.coeff m P) : MvPolynomial τ ℝ).totalDegree = 0 :=
    MvPolynomial.totalDegree_C _
  have hprod : (m.prod fun i e ↦ g i ^ e).totalDegree ≤ m.sum fun _ e ↦ e := by
    rw [Finsupp.prod, Finsupp.sum]
    refine (totalDegree_finset_prod_le m.support _).trans ?_
    refine Finset.sum_le_sum fun i _ ↦ ?_
    exact (MvPolynomial.totalDegree_pow _ _).trans
      (by simpa using Nat.mul_le_mul_left (m i) (hg i))
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [hC, zero_add]
  exact hprod.trans (MvPolynomial.le_totalDegree hm)

private noncomputable def shearMap {n : ℕ} (w : Fin n → ℝ) :
    Fin (n + 1) → MvPolynomial (Fin (n + 1)) ℝ :=
  Fin.cons (MvPolynomial.X 0) fun j ↦
    MvPolynomial.X j.succ + MvPolynomial.C (w j) * MvPolynomial.X 0

/-- Explicit invertible shear `(X 0, X 1 + w 0 * X 0, ..., X n + w (n-1) * X 0)`. -/
private noncomputable def shearAlgEquiv {n : ℕ} (w : Fin n → ℝ) :
    MvPolynomial (Fin (n + 1)) ℝ ≃ₐ[ℝ] MvPolynomial (Fin (n + 1)) ℝ :=
  AlgEquiv.ofAlgHom
    (MvPolynomial.aeval (shearMap w))
    (MvPolynomial.aeval (shearMap (-w)))
    (by
      apply MvPolynomial.algHom_ext
      intro i
      refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp [shearMap])
    (by
      apply MvPolynomial.algHom_ext
      intro i
      refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp [shearMap])

private lemma shearAlgEquiv_apply {n : ℕ} (w : Fin n → ℝ)
    (P : MvPolynomial (Fin (n + 1)) ℝ) :
    shearAlgEquiv w P = MvPolynomial.aeval (shearMap w) P := rfl

private def unShearPt {n : ℕ} (w : Fin n → ℝ) (x : Fin (n + 1) → ℝ) : Fin (n + 1) → ℝ :=
  Fin.cons (x 0) fun j ↦ x j.succ - w j * x 0

private lemma eval_unShearPt_shearAlgEquiv {n : ℕ} (w : Fin n → ℝ) (x : Fin (n + 1) → ℝ)
    (P : MvPolynomial (Fin (n + 1)) ℝ) :
    MvPolynomial.eval (unShearPt w x) (shearAlgEquiv w P) = MvPolynomial.eval x P := by
  have hcomp : (MvPolynomial.aeval (unShearPt w x)).comp (MvPolynomial.aeval (shearMap w)) =
      MvPolynomial.aeval x := by
    apply MvPolynomial.algHom_ext
    intro i
    refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp [shearMap, unShearPt]
  exact DFunLike.congr_fun hcomp P

private lemma eval_cons_zero_shearAlgEquiv {n : ℕ} (w : Fin n → ℝ) (t : ℝ)
    (P : MvPolynomial (Fin (n + 1)) ℝ) :
    MvPolynomial.eval (Fin.cons t (0 : Fin n → ℝ)) (shearAlgEquiv w P) =
      MvPolynomial.eval (t • Fin.cons 1 w) P := by
  have hcomp : (MvPolynomial.aeval (Fin.cons t (0 : Fin n → ℝ))).comp
      (MvPolynomial.aeval (shearMap w)) = MvPolynomial.aeval (t • Fin.cons 1 w) := by
    apply MvPolynomial.algHom_ext
    intro i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simp [shearMap]
    · simp [shearMap, mul_comm]
  exact DFunLike.congr_fun hcomp P

private lemma totalDegree_shearAlgEquiv {n : ℕ} (w : Fin n → ℝ)
    (P : MvPolynomial (Fin (n + 1)) ℝ) :
    (shearAlgEquiv w P).totalDegree = P.totalDegree := by
  have hle1 : ∀ u : Fin n → ℝ, ∀ i : Fin (n + 1), (shearMap u i).totalDegree ≤ 1 := by
    intro u i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simp [shearMap, MvPolynomial.totalDegree_X]
    · simp only [shearMap, Fin.cons_succ]
      refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
      · simp [MvPolynomial.totalDegree_X]
      · exact (MvPolynomial.totalDegree_mul _ _).trans (by simp [MvPolynomial.totalDegree_X])
  have h1 : (shearAlgEquiv w P).totalDegree ≤ P.totalDegree :=
    totalDegree_aeval_le_of_le_one _ (hle1 w) P
  have h2 : P.totalDegree ≤ (shearAlgEquiv w P).totalDegree := by
    conv_lhs => rw [← (shearAlgEquiv w).symm_apply_apply P]
    exact totalDegree_aeval_le_of_le_one _ (hle1 (-w)) (shearAlgEquiv w P)
  exact le_antisymm h1 h2

private lemma eval_aeval_cons_one {n : ℕ} (w : Fin n → ℝ)
    (H : MvPolynomial (Fin (n + 1)) ℝ) :
    MvPolynomial.eval w
      (MvPolynomial.aeval (Fin.cons (1 : MvPolynomial (Fin n) ℝ) MvPolynomial.X) H) =
      MvPolynomial.eval (Fin.cons 1 w) H := by
  have hcomp : (MvPolynomial.aeval w).comp
      (MvPolynomial.aeval (Fin.cons (1 : MvPolynomial (Fin n) ℝ) MvPolynomial.X)) =
      MvPolynomial.aeval (Fin.cons (1 : ℝ) w) := by
    apply MvPolynomial.algHom_ext
    intro i
    refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp
  exact DFunLike.congr_fun hcomp H

/-- Dehomogenizing `X 0 ↦ 1` preserves non-zeroness for any homogeneous polynomial. -/
private lemma aeval_cons_one_ne_zero_of_isHomogeneous {n D : ℕ}
    {H : MvPolynomial (Fin (n + 1)) ℝ} (hH_hom : H.IsHomogeneous D) (hH_ne : H ≠ 0) :
    MvPolynomial.aeval (Fin.cons (1 : MvPolynomial (Fin n) ℝ) MvPolynomial.X) H ≠ 0 := by
  intro hzero
  have hall : ∀ x : Fin (n + 1) → ℝ, MvPolynomial.eval x (MvPolynomial.X 0 * H) = 0 := by
    intro x
    rw [map_mul, MvPolynomial.eval_X]
    by_cases hx0 : x 0 = 0
    · simp [hx0]
    · let w : Fin n → ℝ := fun j ↦ x j.succ / x 0
      have hx_eq : x = x 0 • Fin.cons 1 w := by
        ext i
        refine Fin.cases ?_ (fun j ↦ ?_) i
        · simp
        · simp [w, mul_div_cancel₀ _ hx0]
      have heval_w : MvPolynomial.eval (Fin.cons 1 w) H = 0 := by
        rw [← eval_aeval_cons_one, hzero, map_zero]
      rw [hx_eq, eval_smul_of_isHomogeneous hH_hom, heval_w, mul_zero, mul_zero]
  have hmul0 : (MvPolynomial.X 0 * H : MvPolynomial (Fin (n + 1)) ℝ) = 0 :=
    MvPolynomial.funext fun x ↦ by simp [hall x]
  exact hH_ne ((mul_eq_zero.mp hmul0).resolve_left (MvPolynomial.X_ne_zero 0))

/-- When the top homogeneous part of `F` is nonzero at `Fin.cons 1 w`, `shearAlgEquiv w F` has
`X 0`-degree equal to `F.totalDegree`. -/
private lemma natDegree_finSuccEquiv_shearAlgEquiv {n : ℕ} (w : Fin n → ℝ)
    (F : MvPolynomial (Fin (n + 1)) ℝ)
    (hw : MvPolynomial.eval (Fin.cons 1 w)
      (MvPolynomial.homogeneousComponent F.totalDegree F) ≠ 0) :
    (MvPolynomial.finSuccEquiv ℝ n (shearAlgEquiv w F)).natDegree =
      (shearAlgEquiv w F).totalDegree := by
  set D := F.totalDegree
  obtain ⟨F', hF'_eq⟩ : ∃ F', F' = shearAlgEquiv w F := ⟨_, rfl⟩
  have hF'_deg : F'.totalDegree = D := by rw [hF'_eq, totalDegree_shearAlgEquiv]
  obtain ⟨f, hf_eq⟩ : ∃ f, f = MvPolynomial.finSuccEquiv ℝ n F' := ⟨_, rfl⟩
  rw [← hF'_eq, ← hf_eq, hF'_deg]
  have hf_le : f.natDegree ≤ D := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro N hN
    by_contra hne
    rw [hf_eq] at hne
    have h := MvPolynomial.totalDegree_coeff_finSuccEquiv_add_le F' N hne
    omega
  have hfD_ne : f.coeff D ≠ 0 := by
    obtain ⟨p₁, hp₁_eq⟩ : ∃ p₁, p₁ = Polynomial.map (MvPolynomial.eval (0 : Fin n → ℝ)) f :=
      ⟨_, rfl⟩
    let p₂ : Polynomial ℝ :=
      ∑ k ∈ Finset.range (D + 1),
        Polynomial.C (MvPolynomial.eval (Fin.cons 1 w)
          (MvPolynomial.homogeneousComponent k F)) * Polynomial.X ^ k
    have hp_eq : p₁ = p₂ := by
      apply Polynomial.funext
      intro t
      have h1 : p₁.eval t = MvPolynomial.eval (Fin.cons t (0 : Fin n → ℝ)) F' := by
        rw [hp₁_eq, hf_eq, ← MvPolynomial.eval_eq_eval_mv_eval' (0 : Fin n → ℝ) t F']
      have h2 : MvPolynomial.eval (Fin.cons t (0 : Fin n → ℝ)) F' =
          MvPolynomial.eval (t • Fin.cons 1 w) F := by
        rw [hF'_eq, eval_cons_zero_shearAlgEquiv]
      have h3 : MvPolynomial.eval (t • Fin.cons 1 w) F = p₂.eval t := by
        conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent F]
        rw [map_sum]
        dsimp only [p₂]
        rw [Polynomial.eval_finsetSum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [eval_smul_of_isHomogeneous (MvPolynomial.homogeneousComponent_isHomogeneous k F),
          Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
        ring
      rw [h1, h2, h3]
    have hcoeffD : p₁.coeff D =
        MvPolynomial.eval (Fin.cons 1 w) (MvPolynomial.homogeneousComponent D F) := by
      rw [hp_eq]
      dsimp only [p₂]
      rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single D]
      · simp
      · intro k _ hk_ne
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg hk_ne.symm, mul_zero]
      · intro hnot
        exact (hnot (Finset.mem_range.mpr (Nat.lt_succ_self D))).elim
    rw [hp₁_eq, Polynomial.coeff_map] at hcoeffD
    intro h0
    rw [h0, map_zero] at hcoeffD
    exact hw hcoeffD.symm
  exact le_antisymm hf_le (Polynomial.le_natDegree_of_ne_zero hfD_ne)

private lemma isRelPrime_algEquiv {R A B : Type*} [CommSemiring R] [CommSemiring A]
    [CommSemiring B] [Algebra R A] [Algebra R B] (e : A ≃ₐ[R] B) {x y : A}
    (h : IsRelPrime x y) : IsRelPrime (e x) (e y) := by
  intro d hdx hdy
  have h1 : e.symm d ∣ x := by
    obtain ⟨a, ha⟩ := hdx
    exact ⟨e.symm a, by rw [← map_mul, ← ha, e.symm_apply_apply]⟩
  have h2 : e.symm d ∣ y := by
    obtain ⟨b, hb⟩ := hdy
    exact ⟨e.symm b, by rw [← map_mul, ← hb, e.symm_apply_apply]⟩
  have hu : IsUnit (e.symm d) := h h1 h2
  simpa using hu.map e.toRingHom.toMonoidHom

private lemma fin2_ext {x y : Fin 2 → ℝ} (h0 : x 0 = y 0) (h1 : x 1 = y 1) : x = y := by
  ext i
  fin_cases i <;> simp [h0, h1]

private lemma fin3_ext {x y : Fin 3 → ℝ} (h0 : x 0 = y 0) (h1 : x 1 = y 1) (h2 : x 2 = y 2) :
    x = y := by
  ext i
  fin_cases i <;> simp [h0, h1, h2]

/-- **Bivariate Coprime Bézout Theorem**:
Two nonzero relatively prime polynomials `F, G : MvPolynomial (Fin 2) ℝ` have at most
`F.totalDegree * G.totalDegree` common real zeros. -/
theorem card_common_zeros_le_mul_totalDegree {F G : MvPolynomial (Fin 2) ℝ}
    (hF : F ≠ 0) (hG : G ≠ 0) (hrel : IsRelPrime F G)
    (S : Finset (Fin 2 → ℝ))
    (hS : ∀ p ∈ S, MvPolynomial.eval p F = 0 ∧ MvPolynomial.eval p G = 0) :
    #S ≤ F.totalDegree * G.totalDegree := by
  classical
  -- Trivial cases when `F` or `G` is constant (`totalDegree = 0`)
  rcases Nat.eq_zero_or_pos F.totalDegree with hFd0 | hFd_pos
  · have hS_empty : S = ∅ := by
      ext p
      simp only [Finset.notMem_empty, iff_false]
      intro hp
      have hFC : F = MvPolynomial.C (MvPolynomial.coeff 0 F) :=
        MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hFd0
      have hc0 : MvPolynomial.coeff 0 F = 0 := by
        have := (hS p hp).1
        rwa [hFC, MvPolynomial.eval_C] at this
      rw [hc0, map_zero] at hFC
      exact hF hFC
    simp [hS_empty]
  rcases Nat.eq_zero_or_pos G.totalDegree with hGd0 | hGd_pos
  · have hS_empty : S = ∅ := by
      ext p
      simp only [Finset.notMem_empty, iff_false]
      intro hp
      have hGC : G = MvPolynomial.C (MvPolynomial.coeff 0 G) :=
        MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hGd0
      have hc0 : MvPolynomial.coeff 0 G = 0 := by
        have := (hS p hp).2
        rwa [hGC, MvPolynomial.eval_C] at this
      rw [hc0, map_zero] at hGC
      exact hG hGC
    simp [hS_empty]
  -- Choose `w : Fin 1 → ℝ` avoiding bad directions and separating all points in `S`
  let HF : MvPolynomial (Fin 1) ℝ :=
    MvPolynomial.aeval (Fin.cons (1 : MvPolynomial (Fin 1) ℝ) MvPolynomial.X)
      (MvPolynomial.homogeneousComponent F.totalDegree F)
  let HG : MvPolynomial (Fin 1) ℝ :=
    MvPolynomial.aeval (Fin.cons (1 : MvPolynomial (Fin 1) ℝ) MvPolynomial.X)
      (MvPolynomial.homogeneousComponent G.totalDegree G)
  have hHF_ne : HF ≠ 0 := aeval_cons_one_ne_zero_of_isHomogeneous
    (MvPolynomial.homogeneousComponent_isHomogeneous _ F)
    (homogeneousComponent_totalDegree_ne_zero hF)
  have hHG_ne : HG ≠ 0 := aeval_cons_one_ne_zero_of_isHomogeneous
    (MvPolynomial.homogeneousComponent_isHomogeneous _ G)
    (homogeneousComponent_totalDegree_ne_zero hG)
  let pairs : Finset ((Fin 2 → ℝ) × (Fin 2 → ℝ)) :=
    (S ×ˢ S).filter fun pq ↦ pq.1 ≠ pq.2
  let sepPoly : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → MvPolynomial (Fin 1) ℝ := fun pq ↦
    MvPolynomial.C (pq.1 1 - pq.2 1) - MvPolynomial.C (pq.1 0 - pq.2 0) * MvPolynomial.X 0
  have hsep_ne : ∀ pq ∈ pairs, sepPoly pq ≠ 0 := by
    intro pq hpq h0
    have hne : pq.1 ≠ pq.2 := (Finset.mem_filter.mp hpq).2
    have he0 : MvPolynomial.eval (0 : Fin 1 → ℝ) (sepPoly pq) = 0 := by simp [h0]
    have he1 : MvPolynomial.eval (fun _ ↦ (1 : ℝ)) (sepPoly pq) = 0 := by simp [h0]
    dsimp only [sepPoly] at he0 he1
    simp only [map_sub, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
      Pi.zero_apply] at he0 he1
    exact hne (fin2_ext (by linarith) (by linarith))
  have hprod_ne : HF * HG * (∏ pq ∈ pairs, sepPoly pq) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hHF_ne hHG_ne) (Finset.prod_ne_zero_iff.mpr hsep_ne)
  obtain ⟨w, hw⟩ := exists_eval_ne_zero hprod_ne
  rw [map_mul, map_mul, map_prod] at hw
  have hw_HF : MvPolynomial.eval (Fin.cons 1 w)
      (MvPolynomial.homogeneousComponent F.totalDegree F) ≠ 0 := by
    rw [← eval_aeval_cons_one]
    exact left_ne_zero_of_mul (left_ne_zero_of_mul hw)
  have hw_HG : MvPolynomial.eval (Fin.cons 1 w)
      (MvPolynomial.homogeneousComponent G.totalDegree G) ≠ 0 := by
    rw [← eval_aeval_cons_one]
    exact right_ne_zero_of_mul (left_ne_zero_of_mul hw)
  have hw_sep : ∀ p₁ ∈ S, ∀ p₂ ∈ S, p₁ ≠ p₂ →
      p₁ 1 - w 0 * p₁ 0 ≠ p₂ 1 - w 0 * p₂ 0 := by
    intro p₁ hp₁ p₂ hp₂ hne heq
    have hmem : (p₁, p₂) ∈ pairs :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp₁, hp₂⟩, hne⟩
    have hval_ne : MvPolynomial.eval w (sepPoly (p₁, p₂)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hw) (p₁, p₂) hmem
    apply hval_ne
    dsimp only [sepPoly]
    simp only [map_sub, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
    linarith
  -- Apply Sylvester resultant to `F' = shearAlgEquiv w F` and `G' = shearAlgEquiv w G`
  obtain ⟨F', hF'_eq⟩ : ∃ F', F' = shearAlgEquiv w F := ⟨_, rfl⟩
  obtain ⟨G', hG'_eq⟩ : ∃ G', G' = shearAlgEquiv w G := ⟨_, rfl⟩
  have hF'_deg : F'.totalDegree = F.totalDegree := by rw [hF'_eq, totalDegree_shearAlgEquiv]
  have hG'_deg : G'.totalDegree = G.totalDegree := by rw [hG'_eq, totalDegree_shearAlgEquiv]
  obtain ⟨f, hf_eq⟩ : ∃ f, f = MvPolynomial.finSuccEquiv ℝ 1 F' := ⟨_, rfl⟩
  obtain ⟨g, hg_eq⟩ : ∃ g, g = MvPolynomial.finSuccEquiv ℝ 1 G' := ⟨_, rfl⟩
  have hf_deg : f.natDegree = F'.totalDegree := by
    rw [hf_eq, hF'_eq]
    exact natDegree_finSuccEquiv_shearAlgEquiv w F hw_HF
  have hg_deg : g.natDegree = G'.totalDegree := by
    rw [hg_eq, hG'_eq]
    exact natDegree_finSuccEquiv_shearAlgEquiv w G hw_HG
  have hf_ne : f ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero, hF'_deg] at hf_deg
    omega
  have hg_ne : g ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero, hG'_deg] at hg_deg
    omega
  have hrel_fg : IsRelPrime f g := by
    rw [hf_eq, hg_eq, hF'_eq, hG'_eq]
    exact isRelPrime_algEquiv (MvPolynomial.finSuccEquiv ℝ 1)
      (isRelPrime_algEquiv (shearAlgEquiv w) hrel)
  obtain ⟨R, hR_eq⟩ : ∃ R : MvPolynomial (Fin 1) ℝ, R = f.resultant g := ⟨_, rfl⟩
  have hR_ne : R ≠ 0 := by
    rw [hR_eq]
    exact resultant_ne_zero_of_isRelPrime hf_ne hg_ne hrel_fg
  have hR_deg : R.totalDegree ≤ F.totalDegree * G.totalDegree := by
    rw [hR_eq, hf_eq, hg_eq, ← hF'_deg, ← hG'_deg]
    exact totalDegree_resultant_finSuccEquiv_le F' G'
      (hf_eq ▸ hf_deg) (hg_eq ▸ hg_deg)
  -- Convert `R : MvPolynomial (Fin 1) ℝ` to a univariate polynomial `r : Polynomial ℝ`
  let r : Polynomial ℝ := lineRestriction 0 (fun _ ↦ 1) R
  have hr_eval : ∀ u : ℝ, r.eval u = MvPolynomial.eval (fun _ ↦ u) R := by
    intro u
    have hpt : (0 : Fin 1 → ℝ) + u • (fun _ : Fin 1 ↦ (1 : ℝ)) = fun _ ↦ u := by
      ext i
      simp
    rw [eval_lineRestriction, hpt]
  have hr_ne : r ≠ 0 := by
    obtain ⟨u_vec, hu_ne⟩ := exists_eval_ne_zero hR_ne
    intro hr0
    have h1 := hr_eval (u_vec 0)
    rw [hr0, Polynomial.eval_zero] at h1
    have hu_eq : (fun _ : Fin 1 ↦ u_vec 0) = u_vec := by
      ext i; rw [Subsingleton.elim i 0]
    rw [hu_eq] at h1
    exact hu_ne h1.symm
  have hr_deg : r.natDegree ≤ F.totalDegree * G.totalDegree :=
    (natDegree_lineRestriction_le _ _ R).trans hR_deg
  let proj : (Fin 2 → ℝ) → ℝ := fun p ↦ p 1 - w 0 * p 0
  have hsub_roots : S.image proj ⊆ r.roots.toFinset := by
    intro u hu
    obtain ⟨p, hpS, rfl⟩ := Finset.mem_image.mp hu
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hr_ne, Polynomial.IsRoot, hr_eval]
    have hpF : MvPolynomial.eval (unShearPt w p) F' = 0 := by
      rw [hF'_eq, eval_unShearPt_shearAlgEquiv, (hS p hpS).1]
    have hpG : MvPolynomial.eval (unShearPt w p) G' = 0 := by
      rw [hG'_eq, eval_unShearPt_shearAlgEquiv, (hS p hpS).2]
    have htail : Fin.tail (unShearPt w p) = fun _ : Fin 1 ↦ proj p := by
      ext i; rw [Subsingleton.elim i 0]; rfl
    rw [← htail, hR_eq, hf_eq, hg_eq]
    exact eval_resultant_finSuccEquiv_eq_zero F' G'
      (by rw [← hf_eq, hf_deg, hF'_deg]; omega) (unShearPt w p) hpF hpG
  have hinj_proj : Set.InjOn proj S := by
    intro p₁ hp₁ p₂ hp₂ heq
    by_contra hne
    exact hw_sep p₁ hp₁ p₂ hp₂ hne heq
  calc #S = #(S.image proj) := (Finset.card_image_of_injOn hinj_proj).symm
    _ ≤ #r.roots.toFinset := Finset.card_le_card hsub_roots
    _ ≤ Multiset.card r.roots := Multiset.toFinset_card_le r.roots
    _ ≤ r.natDegree := Polynomial.card_roots' r
    _ ≤ F.totalDegree * G.totalDegree := hr_deg

/-- 3D cross product on `Fin 3 → ℝ`. -/
private def cross3 (u v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]

private def dot3 (u v : Fin 3 → ℝ) : ℝ :=
  u 0 * v 0 + u 1 * v 1 + u 2 * v 2

private lemma dot3_cross3_left (u v : Fin 3 → ℝ) : dot3 (cross3 u v) u = 0 := by
  simp only [dot3, cross3]
  simp
  ring

private lemma dot3_cross3_right (u v : Fin 3 → ℝ) : dot3 (cross3 u v) v = 0 := by
  simp only [dot3, cross3]
  simp
  ring

private lemma exists_smul_of_cross3_eq_zero {u v : Fin 3 → ℝ} (hv : v ≠ 0)
    (hcross : cross3 u v = 0) : ∃ c : ℝ, u = c • v := by
  have h0 : u 1 * v 2 - u 2 * v 1 = 0 := by
    simpa [cross3] using congrFun hcross 0
  have h1 : u 2 * v 0 - u 0 * v 2 = 0 := by
    simpa [cross3] using congrFun hcross 1
  have h2 : u 0 * v 1 - u 1 * v 0 = 0 := by
    simpa [cross3] using congrFun hcross 2
  by_cases hv0 : v 0 ≠ 0
  · refine ⟨u 0 / v 0, fin3_ext ?_ ?_ ?_⟩ <;> simp only [Pi.smul_apply, smul_eq_mul]
    · exact (div_mul_cancel₀ _ hv0).symm
    · rw [div_mul_eq_mul_div, eq_div_iff hv0]; linarith
    · rw [div_mul_eq_mul_div, eq_div_iff hv0]; linarith
  · push Not at hv0
    by_cases hv1 : v 1 ≠ 0
    · rw [hv0, mul_zero, sub_zero] at h2
      refine ⟨u 1 / v 1, fin3_ext ?_ ?_ ?_⟩ <;> simp only [Pi.smul_apply, smul_eq_mul]
      · rw [hv0, mul_zero]
        exact (mul_eq_zero.mp h2).resolve_right hv1
      · exact (div_mul_cancel₀ _ hv1).symm
      · rw [div_mul_eq_mul_div, eq_div_iff hv1]; linarith
    · push Not at hv1
      have hv2 : v 2 ≠ 0 := fun hv2 ↦ hv (fin3_ext hv0 hv1 hv2)
      rw [hv0, mul_zero, zero_sub, neg_eq_zero] at h1
      rw [hv1, mul_zero, sub_zero] at h0
      refine ⟨u 2 / v 2, fin3_ext ?_ ?_ ?_⟩ <;> simp only [Pi.smul_apply, smul_eq_mul]
      · rw [hv0, mul_zero]
        exact (mul_eq_zero.mp h1).resolve_right hv2
      · rw [hv1, mul_zero]
        exact (mul_eq_zero.mp h0).resolve_right hv2
      · exact (div_mul_cancel₀ _ hv2).symm

/-- A nonzero bivariate polynomial `R : MvPolynomial (Fin 2) ℝ` vanishes identically on at most
`R.totalDegree` distinct parameterized lines in `ℝ²`. -/
private lemma card_lines_in_zeroLocus_fin_two_le {m : ℕ} {R : MvPolynomial (Fin 2) ℝ}
    (hR : R ≠ 0) (q v : Fin m → (Fin 2 → ℝ))
    (hv : ∀ i : Fin m, v i ≠ 0)
    (hdistinct : ∀ i j : Fin m, i ≠ j →
      {x : Fin 2 → ℝ | ∃ t : ℝ, x = q i + t • v i} ≠
        {x : Fin 2 → ℝ | ∃ t : ℝ, x = q j + t • v j})
    (hzero : ∀ i : Fin m, ∀ t : ℝ, MvPolynomial.eval (q i + t • v i) R = 0) :
    m ≤ R.totalDegree := by
  classical
  -- Step 1: Choose slope `c : ℝ` transverse to all `m` lines and to `R`'s top homogeneous part
  let HR : MvPolynomial (Fin 1) ℝ :=
    MvPolynomial.aeval (Fin.cons (1 : MvPolynomial (Fin 1) ℝ) MvPolynomial.X)
      (MvPolynomial.homogeneousComponent R.totalDegree R)
  have hHR_ne : HR ≠ 0 := aeval_cons_one_ne_zero_of_isHomogeneous
    (MvPolynomial.homogeneousComponent_isHomogeneous _ R)
    (homogeneousComponent_totalDegree_ne_zero hR)
  let dirPoly : Fin m → MvPolynomial (Fin 1) ℝ := fun i ↦
    MvPolynomial.C (v i 1) - MvPolynomial.C (v i 0) * MvPolynomial.X 0
  have hdir_ne : ∀ i ∈ (Finset.univ : Finset (Fin m)), dirPoly i ≠ 0 := by
    intro i _ h0
    have he0 : MvPolynomial.eval (0 : Fin 1 → ℝ) (dirPoly i) = 0 := by simp [h0]
    have he1 : MvPolynomial.eval (fun _ ↦ (1 : ℝ)) (dirPoly i) = 0 := by simp [h0]
    dsimp only [dirPoly] at he0 he1
    simp only [map_sub, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
      Pi.zero_apply] at he0 he1
    exact hv i (fin2_ext (by simp; linarith) (by simp; linarith))
  obtain ⟨wc, hwc⟩ := exists_eval_ne_zero
    (mul_ne_zero hHR_ne (Finset.prod_ne_zero_iff.mpr hdir_ne))
  rw [map_mul, map_prod] at hwc
  let c : ℝ := wc 0
  have hcons_wc : Fin.cons (1 : ℝ) wc = ![1, c] := fin2_ext rfl rfl
  have hc_HR : MvPolynomial.eval (Fin.cons 1 wc)
      (MvPolynomial.homogeneousComponent R.totalDegree R) ≠ 0 := by
    rw [← eval_aeval_cons_one]
    exact left_ne_zero_of_mul hwc
  have hc_dir : ∀ i : Fin m, v i 1 - c * v i 0 ≠ 0 := by
    intro i
    have hne := Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hwc) i (Finset.mem_univ i)
    intro h0
    apply hne
    dsimp only [dirPoly]
    simp only [map_sub, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
    dsimp only [c] at h0
    linarith
  -- Step 2: Choose intercept `y₀ : ℝ` so intersection parameters `s_i(y₀)` are pairwise distinct
  let δ : Fin m → ℝ := fun i ↦ v i 1 - c * v i 0
  let tParam (i : Fin m) (y₀ : ℝ) : ℝ := (y₀ + c * q i 0 - q i 1) / δ i
  let sParam (i : Fin m) (y₀ : ℝ) : ℝ := q i 0 + tParam i y₀ * v i 0
  have hpt_eq : ∀ (i : Fin m) (y₀ : ℝ),
      ![sParam i y₀, y₀ + c * sParam i y₀] = q i + tParam i y₀ • v i := by
    intro i y₀
    have hδ : δ i ≠ 0 := hc_dir i
    refine fin2_ext ?_ ?_
    · simp only [Matrix.cons_val_zero, Pi.add_apply, Pi.smul_apply, smul_eq_mul, sParam]
    · simp only [Matrix.cons_val_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul, sParam, tParam]
      have hrel_eq : (y₀ + c * q i 0 - q i 1) / δ i * δ i = y₀ + c * q i 0 - q i 1 :=
        div_mul_cancel₀ _ hδ
      calc y₀ + c * (q i 0 + (y₀ + c * q i 0 - q i 1) / δ i * v i 0)
          = q i 1 + (y₀ + c * q i 0 - q i 1) +
              c * ((y₀ + c * q i 0 - q i 1) / δ i * v i 0) := by ring
        _ = q i 1 + (y₀ + c * q i 0 - q i 1) / δ i * δ i +
              c * ((y₀ + c * q i 0 - q i 1) / δ i * v i 0) := by rw [hrel_eq]
        _ = q i 1 + (y₀ + c * q i 0 - q i 1) / δ i * v i 1 := by dsimp only [δ]; ring
  let ijPairs : Finset (Fin m × Fin m) :=
    (Finset.univ ×ˢ Finset.univ).filter fun ij ↦ ij.1 ≠ ij.2
  let sPoly : (Fin m × Fin m) → MvPolynomial (Fin 1) ℝ := fun ij ↦
    (MvPolynomial.C (q ij.1 0) +
      MvPolynomial.C (v ij.1 0 / δ ij.1) *
        (MvPolynomial.X 0 + MvPolynomial.C (c * q ij.1 0 - q ij.1 1))) -
    (MvPolynomial.C (q ij.2 0) +
      MvPolynomial.C (v ij.2 0 / δ ij.2) *
        (MvPolynomial.X 0 + MvPolynomial.C (c * q ij.2 0 - q ij.2 1)))
  have hsPoly_eval : ∀ ij : Fin m × Fin m, ∀ y : Fin 1 → ℝ,
      MvPolynomial.eval y (sPoly ij) = sParam ij.1 (y 0) - sParam ij.2 (y 0) := by
    intro ij y
    dsimp only [sPoly, sParam, tParam]
    simp only [map_sub, map_add, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
    ring
  have hsPoly_ne : ∀ ij ∈ ijPairs, sPoly ij ≠ 0 := by
    intro ij hij h0
    have hij_ne : ij.1 ≠ ij.2 := (Finset.mem_filter.mp hij).2
    have hall_y : ∀ y₀ : ℝ, sParam ij.1 y₀ = sParam ij.2 y₀ := by
      intro y₀
      have h := hsPoly_eval ij (fun _ ↦ y₀)
      rw [h0, map_zero] at h
      linarith
    apply hdistinct ij.1 ij.2 hij_ne
    ext x
    constructor
    · rintro ⟨t, rfl⟩
      let y₀ : ℝ := t * δ ij.1 - c * q ij.1 0 + q ij.1 1
      have ht1 : tParam ij.1 y₀ = t := by
        dsimp only [tParam, y₀]
        have hδ1 : δ ij.1 ≠ 0 := hc_dir ij.1
        field_simp
        ring
      refine ⟨tParam ij.2 y₀, ?_⟩
      rw [← ht1, ← hpt_eq ij.1 y₀, hall_y y₀, hpt_eq ij.2 y₀]
    · rintro ⟨t, rfl⟩
      let y₀ : ℝ := t * δ ij.2 - c * q ij.2 0 + q ij.2 1
      have ht2 : tParam ij.2 y₀ = t := by
        dsimp only [tParam, y₀]
        have hδ2 : δ ij.2 ≠ 0 := hc_dir ij.2
        field_simp
        ring
      refine ⟨tParam ij.1 y₀, ?_⟩
      rw [← ht2, ← hpt_eq ij.2 y₀, ← hall_y y₀, hpt_eq ij.1 y₀]
  obtain ⟨wy, hwy⟩ := exists_eval_ne_zero (Finset.prod_ne_zero_iff.mpr hsPoly_ne)
  rw [map_prod] at hwy
  let y₀ : ℝ := wy 0
  have hs_inj : Function.Injective (fun i : Fin m ↦ sParam i y₀) := by
    intro i₁ i₂ heq
    by_contra hne
    have hmem : (i₁, i₂) ∈ ijPairs :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hne⟩
    have hval := Finset.prod_ne_zero_iff.mp hwy (i₁, i₂) hmem
    rw [hsPoly_eval] at hval
    exact hval (sub_eq_zero.mpr heq)
  -- Step 3: Restrict `R` to `s ↦ ![0, y₀] + s • ![1, c]`
  let p : Polynomial ℝ := lineRestriction ![0, y₀] ![1, c] R
  have hp_ne : p ≠ 0 := by
    obtain ⟨R', hR'_eq⟩ : ∃ R', R' = shearAlgEquiv wc R := ⟨_, rfl⟩
    have hR'_deg : R'.totalDegree = R.totalDegree := by rw [hR'_eq, totalDegree_shearAlgEquiv]
    obtain ⟨fR, hfR_eq⟩ : ∃ fR, fR = MvPolynomial.finSuccEquiv ℝ 1 R' := ⟨_, rfl⟩
    have hfR_deg : fR.natDegree = R.totalDegree := by
      rw [hfR_eq, hR'_eq, ← totalDegree_shearAlgEquiv wc R]
      exact natDegree_finSuccEquiv_shearAlgEquiv wc R hc_HR
    have hfR_ne : fR ≠ 0 := by
      intro h0
      have hR'0 : R' = 0 :=
        (MvPolynomial.finSuccEquiv ℝ 1).injective (by rw [← hfR_eq, h0, map_zero])
      have hR0 : R = 0 :=
        (shearAlgEquiv wc).injective (by rw [← hR'_eq, hR'0, map_zero])
      exact hR hR0
    have hlead_ne : fR.coeff R.totalDegree ≠ 0 := by
      rw [← hfR_deg]
      exact Polynomial.leadingCoeff_ne_zero.mpr hfR_ne
    have hlead_deg0 : (fR.coeff R.totalDegree).totalDegree = 0 := by
      have hlead_ne' : (MvPolynomial.finSuccEquiv ℝ 1 R').coeff R.totalDegree ≠ 0 :=
        hfR_eq ▸ hlead_ne
      have h := MvPolynomial.totalDegree_coeff_finSuccEquiv_add_le R' R.totalDegree hlead_ne'
      rw [← hfR_eq] at h
      omega
    have hlead_C : fR.coeff R.totalDegree =
        MvPolynomial.C (MvPolynomial.coeff 0 (fR.coeff R.totalDegree)) :=
      MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hlead_deg0
    have ha0_ne : MvPolynomial.coeff 0 (fR.coeff R.totalDegree) ≠ 0 := by
      intro ha0
      rw [ha0, map_zero] at hlead_C
      exact hlead_ne hlead_C
    have hp_eq_map : p = Polynomial.map (MvPolynomial.eval (fun _ : Fin 1 ↦ y₀)) fR := by
      apply Polynomial.funext
      intro s
      rw [eval_lineRestriction, hfR_eq,
        ← MvPolynomial.eval_eq_eval_mv_eval' (fun _ : Fin 1 ↦ y₀) s R']
      have hpt : Fin.cons s (fun _ : Fin 1 ↦ y₀) = unShearPt wc (![0, y₀] + s • ![1, c]) :=
        fin2_ext (by simp [unShearPt]) (by simp [unShearPt, c]; ring)
      rw [hpt, hR'_eq, eval_unShearPt_shearAlgEquiv]
    intro hp0
    have hcoeff0 : p.coeff R.totalDegree = 0 := by simp [hp0]
    rw [hp_eq_map, Polynomial.coeff_map, hlead_C, MvPolynomial.eval_C] at hcoeff0
    exact ha0_ne hcoeff0
  have hsub_roots : (Finset.univ.image fun i : Fin m ↦ sParam i y₀) ⊆ p.roots.toFinset := by
    intro s hs
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hs
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hp_ne, Polynomial.IsRoot,
      eval_lineRestriction]
    have hpt : ![0, y₀] + sParam i y₀ • ![1, c] = ![sParam i y₀, y₀ + c * sParam i y₀] :=
      fin2_ext (by simp) (by simp [mul_comm])
    rw [hpt, hpt_eq, hzero i (tParam i y₀)]
  calc m = #(Finset.univ.image fun i : Fin m ↦ sParam i y₀) := by
        rw [Finset.card_image_of_injective _ hs_inj, Finset.card_fin]
    _ ≤ #p.roots.toFinset := Finset.card_le_card hsub_roots
    _ ≤ Multiset.card p.roots := Multiset.toFinset_card_le p.roots
    _ ≤ p.natDegree := Polynomial.card_roots' p
    _ ≤ R.totalDegree := natDegree_lineRestriction_le _ _ R

/-- **3D Line Bézout Theorem**:
Two nonzero relatively prime polynomials `F, G : MvPolynomial (Fin 3) ℝ` contain at most
`F.totalDegree * G.totalDegree` affine lines in their common real zero locus. -/
theorem card_common_lines_le_mul_totalDegree {F G : MvPolynomial (Fin 3) ℝ}
    (hF : F ≠ 0) (hG : G ≠ 0) (hrel : IsRelPrime F G)
    (L : Finset (AffineSubspace ℝ (Fin 3 → ℝ)))
    (hL : ∀ ℓ ∈ L, (ℓ : Set (Fin 3 → ℝ)).Nonempty ∧ Module.finrank ℝ ℓ.direction = 1)
    (hFG : ∀ ℓ ∈ L, ∀ x ∈ ℓ, MvPolynomial.eval x F = 0 ∧ MvPolynomial.eval x G = 0) :
    #L ≤ F.totalDegree * G.totalDegree := by
  classical
  -- Trivial cases when `F.totalDegree = 0` or `G.totalDegree = 0`
  rcases Nat.eq_zero_or_pos F.totalDegree with hFd0 | hFd_pos
  · have hL_empty : L = ∅ := by
      ext ℓ
      simp only [Finset.notMem_empty, iff_false]
      intro hℓ
      obtain ⟨x, hx⟩ := (hL ℓ hℓ).1
      have hFC : F = MvPolynomial.C (MvPolynomial.coeff 0 F) :=
        MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hFd0
      have hc0 : MvPolynomial.coeff 0 F = 0 := by
        have := (hFG ℓ hℓ x hx).1
        rwa [hFC, MvPolynomial.eval_C] at this
      rw [hc0, map_zero] at hFC
      exact hF hFC
    simp [hL_empty]
  rcases Nat.eq_zero_or_pos G.totalDegree with hGd0 | hGd_pos
  · have hL_empty : L = ∅ := by
      ext ℓ
      simp only [Finset.notMem_empty, iff_false]
      intro hℓ
      obtain ⟨x, hx⟩ := (hL ℓ hℓ).1
      have hGC : G = MvPolynomial.C (MvPolynomial.coeff 0 G) :=
        MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hGd0
      have hc0 : MvPolynomial.coeff 0 G = 0 := by
        have := (hFG ℓ hℓ x hx).2
        rwa [hGC, MvPolynomial.eval_C] at this
      rw [hc0, map_zero] at hGC
      exact hG hGC
    simp [hL_empty]
  -- Parameterize the `m = #L` affine lines as `p₀ i + t • v₀ i`
  set m := #L
  let eL : Fin m ≃ L := (Fintype.equivFinOfCardEq (Fintype.card_coe L)).symm
  have hex_param : ∀ i : Fin m, ∃ p₀ v₀ : Fin 3 → ℝ,
      p₀ ∈ (eL i).1 ∧ v₀ ≠ 0 ∧ v₀ ∈ (eL i).1.direction ∧
        ∀ x : Fin 3 → ℝ, x ∈ (eL i).1 ↔ ∃ t : ℝ, x = p₀ + t • v₀ :=
    fun i ↦ exists_line_param_of_finrank_eq_one (eL i).1 (hL (eL i).1 (eL i).2).2
  let p₀ : Fin m → (Fin 3 → ℝ) := fun i ↦ Classical.choose (hex_param i)
  let v₀ : Fin m → (Fin 3 → ℝ) := fun i ↦ Classical.choose (Classical.choose_spec (hex_param i))
  have hpv_spec : ∀ i : Fin m,
      p₀ i ∈ (eL i).1 ∧ v₀ i ≠ 0 ∧ v₀ i ∈ (eL i).1.direction ∧
        ∀ x : Fin 3 → ℝ, x ∈ (eL i).1 ↔ ∃ t : ℝ, x = p₀ i + t • v₀ i :=
    fun i ↦ Classical.choose_spec (Classical.choose_spec (hex_param i))
  -- Normal vector `nVec i j ≠ 0` preventing `![1, w 0, w 1]` from collapsing lines `i ≠ j`
  let nVec (i j : Fin m) : Fin 3 → ℝ :=
    if cross3 (v₀ i) (v₀ j) ≠ 0 then cross3 (v₀ i) (v₀ j) else cross3 (p₀ i - p₀ j) (v₀ j)
  have hnVec_ne : ∀ i j : Fin m, i ≠ j → nVec i j ≠ 0 := by
    intro i j hij
    dsimp only [nVec]
    split_ifs with hcross
    · exact hcross
    · push Not at hcross
      intro hcross2
      obtain ⟨c₁, hc₁⟩ := exists_smul_of_cross3_eq_zero (hpv_spec j).2.1 hcross
      obtain ⟨c₂, hc₂⟩ := exists_smul_of_cross3_eq_zero (hpv_spec j).2.1 hcross2
      have hc₁_ne : c₁ ≠ 0 := by
        intro hc0
        rw [hc0, zero_smul] at hc₁
        exact (hpv_spec i).2.1 hc₁
      -- Show `(eL i).1 = (eL j).1`, contradicting `i ≠ j`
      have hline_eq : (eL i).1 = (eL j).1 := by
        ext x
        rw [(hpv_spec i).2.2.2 x, (hpv_spec j).2.2.2 x]
        have hp_diff : p₀ i = p₀ j + c₂ • v₀ j := by
          ext k
          have := congrFun hc₂ k
          simp only [Pi.sub_apply, Pi.add_apply] at this ⊢
          linarith
        constructor
        · rintro ⟨t, rfl⟩
          exact ⟨c₂ + t * c₁, by ext k; simp [hp_diff, hc₁]; ring⟩
        · rintro ⟨s, rfl⟩
          refine ⟨(s - c₂) / c₁, ?_⟩
          ext k
          simp only [hp_diff, hc₁, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          have hdiv : (s - c₂) / c₁ * c₁ = s - c₂ := div_mul_cancel₀ _ hc₁_ne
          symm
          calc p₀ j k + c₂ * v₀ j k + (s - c₂) / c₁ * (c₁ * v₀ j k)
              = p₀ j k + (c₂ + (s - c₂) / c₁ * c₁) * v₀ j k := by ring
            _ = p₀ j k + s * v₀ j k := by rw [hdiv]; ring
      exact hij (eL.injective (Subtype.ext hline_eq))
  -- Choose `w : Fin 2 → ℝ` so `F_top(1, w) ≠ 0`, `G_top(1, w) ≠ 0`, and `dot3 (nVec i j) (1, w) ≠ 0`
  let HF : MvPolynomial (Fin 2) ℝ :=
    MvPolynomial.aeval (Fin.cons (1 : MvPolynomial (Fin 2) ℝ) MvPolynomial.X)
      (MvPolynomial.homogeneousComponent F.totalDegree F)
  let HG : MvPolynomial (Fin 2) ℝ :=
    MvPolynomial.aeval (Fin.cons (1 : MvPolynomial (Fin 2) ℝ) MvPolynomial.X)
      (MvPolynomial.homogeneousComponent G.totalDegree G)
  have hHF_ne : HF ≠ 0 := aeval_cons_one_ne_zero_of_isHomogeneous
    (MvPolynomial.homogeneousComponent_isHomogeneous _ F)
    (homogeneousComponent_totalDegree_ne_zero hF)
  have hHG_ne : HG ≠ 0 := aeval_cons_one_ne_zero_of_isHomogeneous
    (MvPolynomial.homogeneousComponent_isHomogeneous _ G)
    (homogeneousComponent_totalDegree_ne_zero hG)
  let ijPairs : Finset (Fin m × Fin m) :=
    (Finset.univ ×ˢ Finset.univ).filter fun ij ↦ ij.1 ≠ ij.2
  let nPoly (ij : Fin m × Fin m) : MvPolynomial (Fin 2) ℝ :=
    MvPolynomial.C (nVec ij.1 ij.2 0) + MvPolynomial.C (nVec ij.1 ij.2 1) * MvPolynomial.X 0 +
      MvPolynomial.C (nVec ij.1 ij.2 2) * MvPolynomial.X 1
  have hnPoly_ne : ∀ ij ∈ ijPairs, nPoly ij ≠ 0 := by
    intro ij hij h0
    have hne : nVec ij.1 ij.2 ≠ 0 := hnVec_ne ij.1 ij.2 (Finset.mem_filter.mp hij).2
    have he00 : MvPolynomial.eval ![0, 0] (nPoly ij) = 0 := by simp [h0]
    have he10 : MvPolynomial.eval ![1, 0] (nPoly ij) = 0 := by simp [h0]
    have he01 : MvPolynomial.eval ![0, 1] (nPoly ij) = 0 := by simp [h0]
    dsimp only [nPoly] at he00 he10 he01
    simp only [map_add, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one] at he00 he10 he01
    exact hne (fin3_ext (by simp; linarith) (by simp; linarith) (by simp; linarith))
  obtain ⟨w, hw⟩ := exists_eval_ne_zero
    (mul_ne_zero (mul_ne_zero hHF_ne hHG_ne) (Finset.prod_ne_zero_iff.mpr hnPoly_ne))
  rw [map_mul, map_mul, map_prod] at hw
  have hw_HF : MvPolynomial.eval (Fin.cons 1 w)
      (MvPolynomial.homogeneousComponent F.totalDegree F) ≠ 0 := by
    rw [← eval_aeval_cons_one]
    exact left_ne_zero_of_mul (left_ne_zero_of_mul hw)
  have hw_HG : MvPolynomial.eval (Fin.cons 1 w)
      (MvPolynomial.homogeneousComponent G.totalDegree G) ≠ 0 := by
    rw [← eval_aeval_cons_one]
    exact right_ne_zero_of_mul (left_ne_zero_of_mul hw)
  have hw_dot : ∀ i j : Fin m, i ≠ j → dot3 (nVec i j) ![1, w 0, w 1] ≠ 0 := by
    intro i j hij
    have hmem : (i, j) ∈ ijPairs :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hij⟩
    have hval := Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hw) (i, j) hmem
    intro hdot0
    apply hval
    dsimp only [nPoly]
    simp only [map_add, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
    simp [dot3] at hdot0
    linarith
  -- Form Sylvester resultant `R : MvPolynomial (Fin 2) ℝ` of sheared `F'` and `G'`
  obtain ⟨F', hF'_eq⟩ : ∃ F', F' = shearAlgEquiv w F := ⟨_, rfl⟩
  obtain ⟨G', hG'_eq⟩ : ∃ G', G' = shearAlgEquiv w G := ⟨_, rfl⟩
  have hF'_deg : F'.totalDegree = F.totalDegree := by rw [hF'_eq, totalDegree_shearAlgEquiv]
  have hG'_deg : G'.totalDegree = G.totalDegree := by rw [hG'_eq, totalDegree_shearAlgEquiv]
  obtain ⟨f, hf_eq⟩ : ∃ f, f = MvPolynomial.finSuccEquiv ℝ 2 F' := ⟨_, rfl⟩
  obtain ⟨g, hg_eq⟩ : ∃ g, g = MvPolynomial.finSuccEquiv ℝ 2 G' := ⟨_, rfl⟩
  have hf_deg : f.natDegree = F'.totalDegree := by
    rw [hf_eq, hF'_eq]
    exact natDegree_finSuccEquiv_shearAlgEquiv w F hw_HF
  have hg_deg : g.natDegree = G'.totalDegree := by
    rw [hg_eq, hG'_eq]
    exact natDegree_finSuccEquiv_shearAlgEquiv w G hw_HG
  have hf_ne : f ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero, hF'_deg] at hf_deg
    omega
  have hg_ne : g ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero, hG'_deg] at hg_deg
    omega
  have hrel_fg : IsRelPrime f g := by
    rw [hf_eq, hg_eq, hF'_eq, hG'_eq]
    exact isRelPrime_algEquiv (MvPolynomial.finSuccEquiv ℝ 2)
      (isRelPrime_algEquiv (shearAlgEquiv w) hrel)
  obtain ⟨R, hR_eq⟩ : ∃ R : MvPolynomial (Fin 2) ℝ, R = f.resultant g := ⟨_, rfl⟩
  have hR_ne : R ≠ 0 := by
    rw [hR_eq]
    exact resultant_ne_zero_of_isRelPrime hf_ne hg_ne hrel_fg
  have hR_deg : R.totalDegree ≤ F.totalDegree * G.totalDegree := by
    rw [hR_eq, hf_eq, hg_eq, ← hF'_deg, ← hG'_deg]
    exact totalDegree_resultant_finSuccEquiv_le F' G'
      (hf_eq ▸ hf_deg) (hg_eq ▸ hg_deg)
  -- Project the `m` lines along `![1, w 0, w 1]` via `π x = Fin.tail (unShearPt w x)`
  let π : (Fin 3 → ℝ) → (Fin 2 → ℝ) := fun x j ↦ x j.succ - w j * x 0
  have hπ_lin : ∀ (x y : Fin 3 → ℝ) (t : ℝ), π (x + t • y) = π x + t • π y := by
    intro x y t
    ext j
    simp [π]
    ring
  have hπ_ker : ∀ z : Fin 3 → ℝ, π z = 0 → z = z 0 • ![1, w 0, w 1] := by
    intro z hz
    have hz0 : z 1 - w 0 * z 0 = 0 := congrFun hz 0
    have hz1 : z 2 - w 1 * z 0 = 0 := congrFun hz 1
    exact fin3_ext (by simp) (by simp; linarith) (by simp; linarith)
  let q₂ : Fin m → (Fin 2 → ℝ) := fun i ↦ π (p₀ i)
  let v₂ : Fin m → (Fin 2 → ℝ) := fun i ↦ π (v₀ i)
  -- Claim 1: `v₂ i ≠ 0` because `F_top(1, w) ≠ 0` while `p₀ i + t • v₀ i ⊆ Z(F)`
  have hv₂_ne : ∀ i : Fin m, v₂ i ≠ 0 := by
    intro i hv0
    have hv_eq : v₀ i = v₀ i 0 • ![1, w 0, w 1] := hπ_ker (v₀ i) hv0
    have hv00_ne : v₀ i 0 ≠ 0 := by
      intro h0
      rw [h0, zero_smul] at hv_eq
      exact (hpv_spec i).2.1 hv_eq
    -- Then `p₀ i + t • ![1, w 0, w 1] ∈ (eL i).1 ⊆ Z(F)` for all `t : ℝ`
    have hall_t : ∀ t : ℝ, MvPolynomial.eval (p₀ i + t • ![1, w 0, w 1]) F = 0 := by
      intro t
      have hmem : p₀ i + t • ![1, w 0, w 1] ∈ (eL i).1 := by
        rw [(hpv_spec i).2.2.2]
        refine ⟨t / v₀ i 0, ?_⟩
        calc p₀ i + t • ![1, w 0, w 1]
            = p₀ i + (t / v₀ i 0 * v₀ i 0) • ![1, w 0, w 1] := by
              rw [div_mul_cancel₀ _ hv00_ne]
          _ = p₀ i + (t / v₀ i 0) • (v₀ i 0 • ![1, w 0, w 1]) := by rw [smul_smul]
          _ = p₀ i + (t / v₀ i 0) • v₀ i := by rw [← hv_eq]
      exact (hFG (eL i).1 (eL i).2 _ hmem).1
    let f_eval : Polynomial ℝ := Polynomial.map (MvPolynomial.eval (q₂ i)) f
    have hf_eval0 : f_eval = 0 := by
      apply Polynomial.funext
      intro s
      dsimp only [f_eval]
      rw [Polynomial.eval_zero, hf_eq, ← MvPolynomial.eval_eq_eval_mv_eval' (q₂ i) s F']
      have hpt : Fin.cons s (q₂ i) =
          unShearPt w (p₀ i + (s - p₀ i 0) • ![1, w 0, w 1]) := by
        ext k
        refine Fin.cases ?_ (fun j ↦ ?_) k
        · simp [unShearPt]
        · simp only [unShearPt, Fin.cons_succ, q₂, π, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          fin_cases j <;> simp <;> ring
      rw [hpt, hF'_eq, eval_unShearPt_shearAlgEquiv]
      exact hall_t (s - p₀ i 0)
    have hlead_ne : f.coeff F.totalDegree ≠ 0 := by
      rw [← hF'_deg, ← hf_deg]
      exact Polynomial.leadingCoeff_ne_zero.mpr hf_ne
    have hlead_deg0 : (f.coeff F.totalDegree).totalDegree = 0 := by
      have hlead_ne' : (MvPolynomial.finSuccEquiv ℝ 2 F').coeff F.totalDegree ≠ 0 :=
        hf_eq ▸ hlead_ne
      have h := MvPolynomial.totalDegree_coeff_finSuccEquiv_add_le F' F.totalDegree hlead_ne'
      rw [← hf_eq] at h
      omega
    have hlead_C : f.coeff F.totalDegree =
        MvPolynomial.C (MvPolynomial.coeff 0 (f.coeff F.totalDegree)) :=
      MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hlead_deg0
    have ha0_ne : MvPolynomial.coeff 0 (f.coeff F.totalDegree) ≠ 0 := by
      intro ha0
      rw [ha0, map_zero] at hlead_C
      exact hlead_ne hlead_C
    have hcoeff0 : f_eval.coeff F.totalDegree = 0 := by simp [hf_eval0]
    dsimp only [f_eval] at hcoeff0
    rw [Polynomial.coeff_map, hlead_C, MvPolynomial.eval_C] at hcoeff0
    exact ha0_ne hcoeff0
  -- Claim 2: Projected lines in `ℝ²` are pairwise distinct
  have hdistinct₂ : ∀ i j : Fin m, i ≠ j →
      {x : Fin 2 → ℝ | ∃ t : ℝ, x = q₂ i + t • v₂ i} ≠
        {x : Fin 2 → ℝ | ∃ t : ℝ, x = q₂ j + t • v₂ j} := by
    intro i j hij hset_eq
    have hmem0 : q₂ i ∈ {x : Fin 2 → ℝ | ∃ t : ℝ, x = q₂ j + t • v₂ j} := by
      rw [← hset_eq]
      exact ⟨0, by simp⟩
    have hmem1 : q₂ i + (1 : ℝ) • v₂ i ∈ {x : Fin 2 → ℝ | ∃ t : ℝ, x = q₂ j + t • v₂ j} := by
      rw [← hset_eq]
      exact ⟨1, rfl⟩
    obtain ⟨s₀, hs₀⟩ := hmem0
    obtain ⟨s₁, hs₁⟩ := hmem1
    let z₀ : Fin 3 → ℝ := p₀ i - p₀ j - s₀ • v₀ j
    let z₁ : Fin 3 → ℝ := v₀ i - (s₁ - s₀) • v₀ j
    have hz₀_ker : π z₀ = 0 := by
      ext k
      have hk := congrFun hs₀ k
      dsimp only [z₀, π, q₂, v₂] at hk ⊢
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hk ⊢
      linear_combination hk
    have hz₁_ker : π z₁ = 0 := by
      ext k
      have hk0 := congrFun hs₀ k
      have hk1 := congrFun hs₁ k
      dsimp only [z₁, π, q₂, v₂] at hk0 hk1 ⊢
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_mul,
        Pi.zero_apply] at hk0 hk1 ⊢
      linear_combination hk1 - hk0
    have hz₀_eq : z₀ = z₀ 0 • ![1, w 0, w 1] := hπ_ker z₀ hz₀_ker
    have hz₁_eq : z₁ = z₁ 0 • ![1, w 0, w 1] := hπ_ker z₁ hz₁_ker
    have hdot_ne := hw_dot i j hij
    dsimp only [nVec] at hdot_ne
    split_ifs at hdot_ne with hcross
    · have hz₁0_ne : z₁ 0 ≠ 0 := by
        intro h0
        have hz1_zero : z₁ = 0 := by rw [hz₁_eq, h0, zero_smul]
        have hv_dep : v₀ i = (s₁ - s₀) • v₀ j := sub_eq_zero.mp hz1_zero
        apply hcross
        refine fin3_ext ?_ ?_ ?_ <;> (rw [hv_dep]; simp [cross3]; ring)
      have hdot_z₁ : dot3 (cross3 (v₀ i) (v₀ j)) z₁ = 0 := by
        calc dot3 (cross3 (v₀ i) (v₀ j)) z₁
            = dot3 (cross3 (v₀ i) (v₀ j)) (v₀ i) -
                (s₁ - s₀) * dot3 (cross3 (v₀ i) (v₀ j)) (v₀ j) := by
              dsimp only [dot3, z₁]
              simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
              ring
          _ = 0 := by rw [dot3_cross3_left, dot3_cross3_right]; ring
      have hdot_rhs : dot3 (cross3 (v₀ i) (v₀ j)) z₁ =
          z₁ 0 * dot3 (cross3 (v₀ i) (v₀ j)) ![1, w 0, w 1] := by
        conv_lhs => rw [hz₁_eq]
        dsimp only [dot3]
        simp
        ring
      rw [hdot_z₁] at hdot_rhs
      exact hdot_ne ((mul_eq_zero.mp hdot_rhs.symm).resolve_left hz₁0_ne)
    · push Not at hcross
      have hz₀0_ne : z₀ 0 ≠ 0 := by
        intro h0
        have hz0_zero : z₀ = 0 := by rw [hz₀_eq, h0, zero_smul]
        have hp_dep : p₀ i - p₀ j = s₀ • v₀ j := sub_eq_zero.mp hz0_zero
        have hcross2 : cross3 (p₀ i - p₀ j) (v₀ j) = 0 := by
          refine fin3_ext ?_ ?_ ?_ <;> (rw [hp_dep]; simp [cross3]; ring)
        have hne_n := hnVec_ne i j hij
        dsimp only [nVec] at hne_n
        rw [if_neg (not_not.mpr hcross)] at hne_n
        exact hne_n hcross2
      have hdot_z₀ : dot3 (cross3 (p₀ i - p₀ j) (v₀ j)) z₀ = 0 := by
        calc dot3 (cross3 (p₀ i - p₀ j) (v₀ j)) z₀
            = dot3 (cross3 (p₀ i - p₀ j) (v₀ j)) (p₀ i - p₀ j) -
                s₀ * dot3 (cross3 (p₀ i - p₀ j) (v₀ j)) (v₀ j) := by
              dsimp only [dot3, z₀]
              simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
              ring
          _ = 0 := by rw [dot3_cross3_left, dot3_cross3_right]; ring
      have hdot_rhs : dot3 (cross3 (p₀ i - p₀ j) (v₀ j)) z₀ =
          z₀ 0 * dot3 (cross3 (p₀ i - p₀ j) (v₀ j)) ![1, w 0, w 1] := by
        conv_lhs => rw [hz₀_eq]
        dsimp only [dot3]
        simp
        ring
      rw [hdot_z₀] at hdot_rhs
      exact hdot_ne ((mul_eq_zero.mp hdot_rhs.symm).resolve_left hz₀0_ne)
  -- Claim 3: Every projected line lies in `Z(R)`
  have hzero₂ : ∀ i : Fin m, ∀ t : ℝ, MvPolynomial.eval (q₂ i + t • v₂ i) R = 0 := by
    intro i t
    let x := p₀ i + t • v₀ i
    have hx_mem : x ∈ (eL i).1 := (hpv_spec i).2.2.2 x |>.mpr ⟨t, rfl⟩
    have hxF : MvPolynomial.eval (unShearPt w x) F' = 0 := by
      rw [hF'_eq, eval_unShearPt_shearAlgEquiv, (hFG (eL i).1 (eL i).2 x hx_mem).1]
    have hxG : MvPolynomial.eval (unShearPt w x) G' = 0 := by
      rw [hG'_eq, eval_unShearPt_shearAlgEquiv, (hFG (eL i).1 (eL i).2 x hx_mem).2]
    have htail : Fin.tail (unShearPt w x) = q₂ i + t • v₂ i := by
      rw [← hπ_lin]
      rfl
    rw [← htail, hR_eq, hf_eq, hg_eq]
    exact eval_resultant_finSuccEquiv_eq_zero F' G'
      (by rw [← hf_eq, hf_deg, hF'_deg]; omega) (unShearPt w x) hxF hxG
  exact (card_lines_in_zeroLocus_fin_two_le hR_ne q₂ v₂ hv₂_ne hdistinct₂ hzero₂).trans hR_deg

/-- Convenience variant of `card_common_lines_le_mul_totalDegree` requiring only
`Module.finrank ℝ ℓ.direction = 1` (since `finrank = 1` automatically implies nonemptiness). -/
theorem card_common_lines_le_mul_totalDegree' {F G : MvPolynomial (Fin 3) ℝ}
    (hF : F ≠ 0) (hG : G ≠ 0) (hrel : IsRelPrime F G)
    (L : Finset (AffineSubspace ℝ (Fin 3 → ℝ)))
    (hL : ∀ ℓ ∈ L, Module.finrank ℝ ℓ.direction = 1)
    (hFG : ∀ ℓ ∈ L, ∀ x ∈ ℓ, MvPolynomial.eval x F = 0 ∧ MvPolynomial.eval x G = 0) :
    #L ≤ F.totalDegree * G.totalDegree := by
  refine card_common_lines_le_mul_totalDegree hF hG hrel L (fun ℓ hℓ ↦ ⟨?_, hL ℓ hℓ⟩) hFG
  obtain ⟨x₀, _, hx₀, _, _, _⟩ := exists_line_param_of_finrank_eq_one ℓ (hL ℓ hℓ)
  exact ⟨x₀, hx₀⟩

end Bezout


/-
## Part 4: Cone-Vertex Lemma for Irreducible Surfaces
-/

section ConeVertex

private noncomputable def shiftMap {n : ℕ} (x₀ : Fin n → ℝ) :
    Fin n → MvPolynomial (Fin n) ℝ :=
  fun i ↦ MvPolynomial.X i + MvPolynomial.C (x₀ i)

/-- Invertible translation equivalence `P(X) ↦ P(X + x₀)`. -/
private noncomputable def shiftAlgEquiv {n : ℕ} (x₀ : Fin n → ℝ) :
    MvPolynomial (Fin n) ℝ ≃ₐ[ℝ] MvPolynomial (Fin n) ℝ :=
  AlgEquiv.ofAlgHom
    (MvPolynomial.aeval (shiftMap x₀))
    (MvPolynomial.aeval (shiftMap (-x₀)))
    (by
      apply MvPolynomial.algHom_ext
      intro i
      simp [shiftMap])
    (by
      apply MvPolynomial.algHom_ext
      intro i
      simp [shiftMap])

private lemma eval_shiftAlgEquiv {n : ℕ} (x₀ v : Fin n → ℝ)
    (P : MvPolynomial (Fin n) ℝ) :
    MvPolynomial.eval v (shiftAlgEquiv x₀ P) = MvPolynomial.eval (x₀ + v) P := by
  have hcomp : (MvPolynomial.aeval v).comp (MvPolynomial.aeval (shiftMap x₀)) =
      MvPolynomial.aeval (x₀ + v) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [shiftMap, add_comm]
  exact DFunLike.congr_fun hcomp P

private lemma shiftAlgEquiv_comp {n : ℕ} (u x₀ : Fin n → ℝ)
    (P : MvPolynomial (Fin n) ℝ) :
    shiftAlgEquiv u (shiftAlgEquiv x₀ P) = shiftAlgEquiv (x₀ + u) P := by
  have hcomp : (MvPolynomial.aeval (shiftMap u)).comp (MvPolynomial.aeval (shiftMap x₀)) =
      MvPolynomial.aeval (shiftMap (x₀ + u)) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [shiftMap, add_comm, add_left_comm]
  exact DFunLike.congr_fun hcomp P

private lemma totalDegree_shiftAlgEquiv {n : ℕ} (x₀ : Fin n → ℝ)
    (P : MvPolynomial (Fin n) ℝ) :
    (shiftAlgEquiv x₀ P).totalDegree = P.totalDegree := by
  have hle1 : ∀ u : Fin n → ℝ, ∀ i : Fin n, (shiftMap u i).totalDegree ≤ 1 := by
    intro u i
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
    · simp [MvPolynomial.totalDegree_X]
    · simp [MvPolynomial.totalDegree_C]
  have h1 : (shiftAlgEquiv x₀ P).totalDegree ≤ P.totalDegree :=
    totalDegree_aeval_le_of_le_one _ (hle1 x₀) P
  have h2 : P.totalDegree ≤ (shiftAlgEquiv x₀ P).totalDegree := by
    conv_lhs => rw [← (shiftAlgEquiv x₀).symm_apply_apply P]
    exact totalDegree_aeval_le_of_le_one _ (hle1 (-x₀)) (shiftAlgEquiv x₀ P)
  exact le_antisymm h1 h2

private lemma irreducible_algEquiv {R A B : Type*} [CommSemiring R] [CommSemiring A]
    [CommSemiring B] [Algebra R A] [Algebra R B] (e : A ≃ₐ[R] B) {x : A}
    (hx : Irreducible x) : Irreducible (e x) := by
  refine ⟨fun hu ↦ hx.not_isUnit ?_, fun a b hab ↦ ?_⟩
  · have h := hu.map e.symm.toMonoidHom
    simpa using h
  · have hx_eq : x = e.symm a * e.symm b := by
      rw [← map_mul, ← hab, e.symm_apply_apply]
    rcases hx.isUnit_or_isUnit hx_eq with ha | hb
    · left
      simpa using ha.map e.toMonoidHom
    · right
      simpa using hb.map e.toMonoidHom

private lemma isRelPrime_of_irreducible_of_not_dvd {M : Type*} [CommMonoidWithZero M]
    {p q : M} (hp : Irreducible p) (hndvd : ¬ p ∣ q) : IsRelPrime p q := by
  intro d hdp hdq
  obtain ⟨c, rfl⟩ := hdp
  rcases hp.isUnit_or_isUnit rfl with hd | hc
  · exact hd
  · obtain ⟨u, rfl⟩ := hc
    refine (hndvd ?_).elim
    refine dvd_trans ⟨↑u⁻¹, ?_⟩ hdq
    rw [mul_assoc, Units.mul_inv, mul_one]

/-- If `F` vanishes identically along the radial ray `t ↦ t • v`, then every homogeneous component
of `F` vanishes at `v`. -/
private lemma eval_homogeneousComponent_eq_zero_of_radial {n : ℕ}
    {F : MvPolynomial (Fin n) ℝ} {v : Fin n → ℝ}
    (hrad : ∀ t : ℝ, MvPolynomial.eval (t • v) F = 0) (j : ℕ) :
    MvPolynomial.eval v (MvPolynomial.homogeneousComponent j F) = 0 := by
  by_cases hj : j ≤ F.totalDegree
  · let p : Polynomial ℝ :=
      ∑ k ∈ Finset.range (F.totalDegree + 1),
        Polynomial.C (MvPolynomial.eval v (MvPolynomial.homogeneousComponent k F)) *
          Polynomial.X ^ k
    have hp0 : p = 0 := by
      apply Polynomial.funext
      intro t
      rw [Polynomial.eval_zero]
      dsimp only [p]
      rw [Polynomial.eval_finsetSum]
      have hsum : ∑ k ∈ Finset.range (F.totalDegree + 1),
          (Polynomial.C (MvPolynomial.eval v (MvPolynomial.homogeneousComponent k F)) *
            Polynomial.X ^ k).eval t = MvPolynomial.eval (t • v) F := by
        conv_rhs => rw [← MvPolynomial.sum_homogeneousComponent F, map_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [eval_smul_of_isHomogeneous (MvPolynomial.homogeneousComponent_isHomogeneous k F),
          Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
        ring
      rw [hsum, hrad t]
    have hcoeff : p.coeff j =
        MvPolynomial.eval v (MvPolynomial.homogeneousComponent j F) := by
      dsimp only [p]
      rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single j]
      · simp
      · intro k _ hk_ne
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg hk_ne.symm, mul_zero]
      · intro hnot
        exact (hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))).elim
    rw [hp0, Polynomial.coeff_zero] at hcoeff
    exact hcoeff.symm
  · push Not at hj
    rw [MvPolynomial.homogeneousComponent_eq_zero j F hj, map_zero]

/-- If a finite product of polynomials vanishes at every point of an affine line `ℓ`, then at least
one factor vanishes at every point of `ℓ`. -/
private lemma exists_factor_zero_on_line {s : ℕ} (G : Fin s → MvPolynomial (Fin 3) ℝ)
    (ℓ : AffineSubspace ℝ (Fin 3 → ℝ)) (hℓ : Module.finrank ℝ ℓ.direction = 1)
    (hprod : ∀ x ∈ ℓ, MvPolynomial.eval x (∏ r : Fin s, G r) = 0) :
    ∃ r : Fin s, ∀ x ∈ ℓ, MvPolynomial.eval x (G r) = 0 := by
  obtain ⟨p₀, v₀, _, _, _, hparam⟩ := exists_line_param_of_finrank_eq_one ℓ hℓ
  let g : Fin s → Polynomial ℝ := fun r ↦ lineRestriction p₀ v₀ (G r)
  have hg_prod : ∏ r : Fin s, g r = 0 := by
    apply Polynomial.funext
    intro t
    rw [Polynomial.eval_zero, Polynomial.eval_prod]
    have hmem : p₀ + t • v₀ ∈ ℓ := (hparam _).mpr ⟨t, rfl⟩
    have hev := hprod (p₀ + t • v₀) hmem
    rw [map_prod] at hev
    simpa [g, eval_lineRestriction] using hev
  obtain ⟨r, _, hr0⟩ := Finset.prod_eq_zero_iff.mp hg_prod
  refine ⟨r, fun x hx ↦ ?_⟩
  obtain ⟨t, rfl⟩ := (hparam x).mp hx
  have h := congrArg (Polynomial.eval t) hr0
  simpa [g, eval_lineRestriction] using h

/-- **Key Step 1 of Cone-Vertex**: If an irreducible polynomial `Q` of total degree `D ≥ 2`
contains strictly more than `D * (D - 1)` affine lines through `x₀` in its zero locus, then
`shiftAlgEquiv x₀ Q` is homogeneous of degree `D` (so `Z(Q)` is a cone with vertex `x₀`). -/
private lemma isHomogeneous_shift_of_many_lines
    {Q : MvPolynomial (Fin 3) ℝ} (hQ_irred : Irreducible Q) (hQ_deg : 2 ≤ Q.totalDegree)
    {x₀ : Fin 3 → ℝ} (L₀ : Finset (AffineSubspace ℝ (Fin 3 → ℝ)))
    (hL₀_lines : ∀ ℓ ∈ L₀, (ℓ : Set (Fin 3 → ℝ)).Nonempty ∧ Module.finrank ℝ ℓ.direction = 1)
    (hL₀_zero : ∀ ℓ ∈ L₀, ∀ x ∈ ℓ, MvPolynomial.eval x Q = 0)
    (hx₀ : ∀ ℓ ∈ L₀, x₀ ∈ ℓ)
    (hcard₀ : Q.totalDegree * (Q.totalDegree - 1) < #L₀) :
    (shiftAlgEquiv x₀ Q).IsHomogeneous Q.totalDegree := by
  classical
  set D := Q.totalDegree
  obtain ⟨F, hF_eq⟩ : ∃ F, F = shiftAlgEquiv x₀ Q := ⟨_, rfl⟩
  rw [← hF_eq]
  have hF_irred : Irreducible F := by
    rw [hF_eq]
    exact irreducible_algEquiv (shiftAlgEquiv x₀) hQ_irred
  have hF_ne : F ≠ 0 := hF_irred.ne_zero
  have hF_deg : F.totalDegree = D := by rw [hF_eq, totalDegree_shiftAlgEquiv]
  -- Every line `ℓ ∈ L₀` passes through `x₀`, so every ray `x₀ + t • (x - x₀)` lies in `ℓ ⊆ Z(Q)`
  have hray_zero : ∀ ℓ ∈ L₀, ∀ x ∈ ℓ, ∀ j : ℕ,
      MvPolynomial.eval (x - x₀) (MvPolynomial.homogeneousComponent j F) = 0 := by
    intro ℓ hℓ x hx j
    refine eval_homogeneousComponent_eq_zero_of_radial (fun t ↦ ?_) j
    have hmem : x₀ + t • (x - x₀) ∈ ℓ := by
      have hdir : x -ᵥ x₀ ∈ ℓ.direction := AffineSubspace.vsub_mem_direction hx (hx₀ ℓ hℓ)
      have hsmul : t • (x -ᵥ x₀) ∈ ℓ.direction := Submodule.smul_mem _ t hdir
      simpa [vsub_eq_sub, vadd_eq_add, add_comm] using
        AffineSubspace.vadd_mem_of_mem_direction hsmul (hx₀ ℓ hℓ)
    rw [hF_eq, eval_shiftAlgEquiv]
    exact hL₀_zero ℓ hℓ _ hmem
  by_contra hnot_hom
  -- Factor `F_D := homogeneousComponent D F` into irreducible homogeneous polynomials
  let F_D : MvPolynomial (Fin 3) ℝ := MvPolynomial.homogeneousComponent D F
  have hFD_ne : F_D ≠ 0 := by
    dsimp only [F_D]
    rw [← hF_deg]
    exact homogeneousComponent_totalDegree_ne_zero hF_ne
  have hFD_hom : F_D.IsHomogeneous D := MvPolynomial.homogeneousComponent_isHomogeneous D F
  have hFD_not_unit : ¬ IsUnit F_D :=
    not_isUnit_of_isHomogeneous_pos hFD_hom (by omega)
  obtain ⟨mf, hmf_irred, hmf_prod, _⟩ :=
    (WfDvdMonoid.not_isUnit_iff_exists_factors_eq F_D hFD_ne).mp hFD_not_unit
  obtain ⟨lf, rfl⟩ := Quot.exists_rep mf
  let s := lf.length
  let P : Fin s → MvPolynomial (Fin 3) ℝ := lf.get
  have hP_prod : ∏ r : Fin s, P r = F_D := by
    have h1 : (List.ofFn P).prod = F_D := by
      simpa [P] using hmf_prod
    rwa [List.prod_ofFn] at h1
  have hP_irred : ∀ r : Fin s, Irreducible (P r) := fun r ↦
    hmf_irred (P r) (Multiset.mem_coe.mpr (List.get_mem lf r))
  have hP_ne : ∀ r : Fin s, P r ≠ 0 := fun r ↦ (hP_irred r).ne_zero
  have hP_dvd : ∀ r : Fin s, P r ∣ F_D := by
    intro r
    rw [← hP_prod]
    exact Finset.dvd_prod_of_mem P (Finset.mem_univ r)
  have hP_hom : ∀ r : Fin s, (P r).IsHomogeneous (P r).totalDegree :=
    fun r ↦ isHomogeneous_totalDegree_of_dvd hFD_hom hFD_ne (hP_dvd r)
  have hsum_deg : ∑ r : Fin s, (P r).totalDegree = D := by
    have hprod_hom : (∏ r : Fin s, P r).IsHomogeneous (∑ r : Fin s, (P r).totalDegree) :=
      MvPolynomial.IsHomogeneous.prod Finset.univ P (fun r ↦ (P r).totalDegree)
        (fun r _ ↦ hP_hom r)
    rw [hP_prod] at hprod_hom
    exact hprod_hom.inj_right hFD_hom hFD_ne
  -- No `P r` can divide every `homogeneousComponent j F` for `j < D`
  have hex_ndvd : ∀ r : Fin s, ∃ j ∈ Finset.range D,
      ¬ (P r ∣ MvPolynomial.homogeneousComponent j F) := by
    intro r
    by_contra hall_dvd
    push Not at hall_dvd
    have hdvd_F : P r ∣ F := by
      have hsum := (MvPolynomial.sum_homogeneousComponent F).symm
      rw [hF_deg, Finset.sum_range_succ] at hsum
      rw [hsum]
      exact dvd_add (Finset.dvd_sum hall_dvd) (hP_dvd r)
    obtain ⟨U, hFU⟩ := hdvd_F
    have hU_unit : IsUnit U :=
      (hF_irred.isUnit_or_isUnit hFU).resolve_left (hP_irred r).not_isUnit
    obtain ⟨c, _, rfl⟩ := eq_C_of_isUnit hU_unit
    have hF_hom' : F.IsHomogeneous (P r).totalDegree := by
      rw [hFU, mul_comm]
      exact (hP_hom r).C_mul c
    have hdeg_eq : (P r).totalDegree = D := by
      rw [← hF_deg, hF_hom'.totalDegree hF_ne]
    rw [hdeg_eq] at hF_hom'
    exact hnot_hom hF_hom'
  let jIdx : Fin s → ℕ := fun r ↦ Classical.choose (hex_ndvd r)
  have hjIdx_spec : ∀ r : Fin s, jIdx r ∈ Finset.range D ∧
      ¬ (P r ∣ MvPolynomial.homogeneousComponent (jIdx r) F) :=
    fun r ↦ Classical.choose_spec (hex_ndvd r)
  -- Shift `P r` and `homogeneousComponent (jIdx r) F` back by `-x₀`
  let P' : Fin s → MvPolynomial (Fin 3) ℝ := fun r ↦ shiftAlgEquiv (-x₀) (P r)
  let H' : Fin s → MvPolynomial (Fin 3) ℝ :=
    fun r ↦ shiftAlgEquiv (-x₀) (MvPolynomial.homogeneousComponent (jIdx r) F)
  let L_sub : Fin s → Finset (AffineSubspace ℝ (Fin 3 → ℝ)) :=
    fun r ↦ L₀.filter fun ℓ ↦ ∀ x ∈ ℓ, MvPolynomial.eval x (P' r) = 0
  have hcover : L₀ ⊆ Finset.univ.biUnion L_sub := by
    intro ℓ hℓ
    have hprod_zero : ∀ x ∈ ℓ, MvPolynomial.eval x (∏ r : Fin s, P' r) = 0 := by
      intro x hx
      have hmap : ∏ r : Fin s, P' r = shiftAlgEquiv (-x₀) F_D := by
        rw [← hP_prod, map_prod]
      rw [hmap, eval_shiftAlgEquiv]
      have hsub : -x₀ + x = x - x₀ := by abel
      rw [hsub]
      exact hray_zero ℓ hℓ x hx D
    obtain ⟨r, hr_zero⟩ :=
      exists_factor_zero_on_line P' ℓ (hL₀_lines ℓ hℓ).2 hprod_zero
    exact Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r, Finset.mem_filter.mpr ⟨hℓ, hr_zero⟩⟩
  have hbound_r : ∀ r : Fin s, #(L_sub r) ≤ (P r).totalDegree * (D - 1) := by
    intro r
    have hP'_ne : P' r ≠ 0 :=
      fun h0 ↦ hP_ne r ((shiftAlgEquiv (-x₀)).injective (by simpa [P'] using h0))
    have hHr_ne : MvPolynomial.homogeneousComponent (jIdx r) F ≠ 0 := by
      intro h0
      exact (hjIdx_spec r).2 (by simp [h0])
    have hH'_ne : H' r ≠ 0 :=
      fun h0 ↦ hHr_ne ((shiftAlgEquiv (-x₀)).injective (by simpa [H'] using h0))
    have hrel' : IsRelPrime (P' r) (H' r) :=
      isRelPrime_algEquiv (shiftAlgEquiv (-x₀))
        (isRelPrime_of_irreducible_of_not_dvd (hP_irred r) (hjIdx_spec r).2)
    have hlines_r : ∀ ℓ ∈ L_sub r,
        (ℓ : Set (Fin 3 → ℝ)).Nonempty ∧ Module.finrank ℝ ℓ.direction = 1 :=
      fun ℓ hℓ ↦ hL₀_lines ℓ (Finset.mem_filter.mp hℓ).1
    have hFG_r : ∀ ℓ ∈ L_sub r, ∀ x ∈ ℓ,
        MvPolynomial.eval x (P' r) = 0 ∧ MvPolynomial.eval x (H' r) = 0 := by
      intro ℓ hℓ x hx
      obtain ⟨hℓ_mem, hP_zero⟩ := Finset.mem_filter.mp hℓ
      refine ⟨hP_zero x hx, ?_⟩
      dsimp only [H']
      rw [eval_shiftAlgEquiv]
      have hsub : -x₀ + x = x - x₀ := by abel
      rw [hsub]
      exact hray_zero ℓ hℓ_mem x hx (jIdx r)
    have hbez := card_common_lines_le_mul_totalDegree hP'_ne hH'_ne hrel' (L_sub r) hlines_r hFG_r
    have hP'_deg : (P' r).totalDegree = (P r).totalDegree :=
      totalDegree_shiftAlgEquiv (-x₀) (P r)
    have hH'_deg : (H' r).totalDegree ≤ D - 1 := by
      rw [totalDegree_shiftAlgEquiv]
      have hhom_j := MvPolynomial.homogeneousComponent_isHomogeneous (jIdx r) F
      rw [hhom_j.totalDegree hHr_ne]
      have hj_lt : jIdx r < D := Finset.mem_range.mp (hjIdx_spec r).1
      omega
    exact hbez.trans (by rw [hP'_deg]; exact Nat.mul_le_mul_left _ hH'_deg)
  have htot : #L₀ ≤ D * (D - 1) := by
    calc #L₀ ≤ #(Finset.univ.biUnion L_sub) := Finset.card_le_card hcover
      _ ≤ ∑ r : Fin s, #(L_sub r) := Finset.card_biUnion_le
      _ ≤ ∑ r : Fin s, (P r).totalDegree * (D - 1) := Finset.sum_le_sum fun r _ ↦ hbound_r r
      _ = (∑ r : Fin s, (P r).totalDegree) * (D - 1) := (Finset.sum_mul _ _ _).symm
      _ = D * (D - 1) := by rw [hsum_deg]
  omega

/-- **Key Step 2 of Cone-Vertex**: If `F₀` and `shiftAlgEquiv u F₀` are both homogeneous of the
same degree `D`, then `F₀` is invariant under translation along `ℝ ∙ u`. -/
private lemma eval_add_smul_eq_of_double_homogeneous {n D : ℕ}
    {F₀ : MvPolynomial (Fin n) ℝ} {u : Fin n → ℝ}
    (h0 : F₀.IsHomogeneous D) (h1 : (shiftAlgEquiv u F₀).IsHomogeneous D)
    (v : Fin n → ℝ) (s : ℝ) :
    MvPolynomial.eval (v + s • u) F₀ = MvPolynomial.eval v F₀ := by
  -- First show `eval (v + r • u) F₀ = eval (u + v) F₀` for all `r ≠ 0`
  have hne_zero : ∀ r : ℝ, r ≠ 0 →
      MvPolynomial.eval (v + r • u) F₀ = MvPolynomial.eval (u + v) F₀ := by
    intro r hr
    have hvec : v + r • u = r • (u + r⁻¹ • v) := by
      ext i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      calc v i + r * u i = r * u i + r * (r⁻¹ * v i) := by
            rw [← mul_assoc, mul_inv_cancel₀ hr, one_mul]; ring
        _ = r * (u i + r⁻¹ * v i) := by ring
    rw [hvec, eval_smul_of_isHomogeneous h0, ← eval_shiftAlgEquiv u (r⁻¹ • v) F₀,
      eval_smul_of_isHomogeneous h1, eval_shiftAlgEquiv u v F₀, ← mul_assoc, ← mul_pow,
      mul_inv_cancel₀ hr, one_pow, one_mul]
  let p : Polynomial ℝ := lineRestriction v u F₀ - Polynomial.C (MvPolynomial.eval (u + v) F₀)
  have hp0 : p = 0 := by
    by_contra hp_ne
    have hinj : Function.Injective (fun k : ℕ ↦ (k : ℝ) + 1) := by
      intro k₁ k₂ heq
      have : (k₁ : ℝ) = (k₂ : ℝ) := by linarith
      exact Nat.cast_injective this
    let S_roots : Finset ℝ := (Finset.range (p.natDegree + 1)).image (fun k : ℕ ↦ (k : ℝ) + 1)
    have hsub : S_roots ⊆ p.roots.toFinset := by
      intro r hr
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hr
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hp_ne, Polynomial.IsRoot]
      dsimp only [p]
      rw [Polynomial.eval_sub, eval_lineRestriction, Polynomial.eval_C]
      have hpos : ((k : ℝ) + 1) ≠ 0 := by positivity
      rw [hne_zero ((k : ℝ) + 1) hpos, sub_self]
    have hcard1 : p.natDegree + 1 = #S_roots := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
    have hcard2 : #S_roots ≤ p.natDegree :=
      (Finset.card_le_card hsub).trans
        ((Multiset.toFinset_card_le p.roots).trans (Polynomial.card_roots' p))
    omega
  have hev_s : p.eval s = 0 := by simp [hp0]
  have hev_0 : p.eval 0 = 0 := by simp [hp0]
  dsimp only [p] at hev_s hev_0
  rw [Polynomial.eval_sub, eval_lineRestriction, Polynomial.eval_C] at hev_s hev_0
  simp only [zero_smul, add_zero] at hev_0
  linarith

/-- **Cone-Vertex Lemma (`card_lines_through_point_in_irreducible_surface`)**:
Let `Q : MvPolynomial (Fin 3) ℝ` be irreducible of total degree `D ≥ 2`. There cannot exist two
distinct points `x₀ ≠ x₁` in `ℝ³` each lying on strictly more than `D * (D - 1)` affine lines
contained in the zero locus `{x | MvPolynomial.eval x Q = 0}`. -/
theorem card_lines_through_point_in_irreducible_surface
    {Q : MvPolynomial (Fin 3) ℝ} (hQ_irred : Irreducible Q) (hQ_deg : 2 ≤ Q.totalDegree)
    {x₀ x₁ : Fin 3 → ℝ} (hne : x₀ ≠ x₁)
    (L₀ L₁ : Finset (AffineSubspace ℝ (Fin 3 → ℝ)))
    (hL₀_lines : ∀ ℓ ∈ L₀, (ℓ : Set (Fin 3 → ℝ)).Nonempty ∧ Module.finrank ℝ ℓ.direction = 1)
    (hL₁_lines : ∀ ℓ ∈ L₁, (ℓ : Set (Fin 3 → ℝ)).Nonempty ∧ Module.finrank ℝ ℓ.direction = 1)
    (hL₀_zero : ∀ ℓ ∈ L₀, ∀ x ∈ ℓ, MvPolynomial.eval x Q = 0)
    (hL₁_zero : ∀ ℓ ∈ L₁, ∀ x ∈ ℓ, MvPolynomial.eval x Q = 0)
    (hx₀ : ∀ ℓ ∈ L₀, x₀ ∈ ℓ) (hx₁ : ∀ ℓ ∈ L₁, x₁ ∈ ℓ)
    (hcard₀ : Q.totalDegree * (Q.totalDegree - 1) < #L₀)
    (hcard₁ : Q.totalDegree * (Q.totalDegree - 1) < #L₁) : False := by
  classical
  set D := Q.totalDegree
  have hF₀_hom : (shiftAlgEquiv x₀ Q).IsHomogeneous D :=
    isHomogeneous_shift_of_many_lines hQ_irred hQ_deg L₀ hL₀_lines hL₀_zero hx₀ hcard₀
  have hF₁_hom : (shiftAlgEquiv x₁ Q).IsHomogeneous D :=
    isHomogeneous_shift_of_many_lines hQ_irred hQ_deg L₁ hL₁_lines hL₁_zero hx₁ hcard₁
  let u : Fin 3 → ℝ := x₁ - x₀
  have hu_ne : u ≠ 0 := sub_ne_zero.mpr hne.symm
  obtain ⟨F₀, hF₀_eq⟩ : ∃ F₀, F₀ = shiftAlgEquiv x₀ Q := ⟨_, rfl⟩
  rw [← hF₀_eq] at hF₀_hom
  have hshift_u : shiftAlgEquiv u F₀ = shiftAlgEquiv x₁ Q := by
    rw [hF₀_eq, shiftAlgEquiv_comp]
    have hadd : x₀ + u = x₁ := by dsimp only [u]; abel
    rw [hadd]
  have hFu_hom : (shiftAlgEquiv u F₀).IsHomogeneous D := by rwa [hshift_u]
  have hinv_u : ∀ (v : Fin 3 → ℝ) (s : ℝ),
      MvPolynomial.eval (v + s • u) F₀ = MvPolynomial.eval v F₀ :=
    eval_add_smul_eq_of_double_homogeneous hF₀_hom hFu_hom
  -- Pick coordinate `k : Fin 3` with `u k ≠ 0`, swap `0` and `k`, and shear `![1, w 0, w 1]` to `u'`
  have hex_k : ∃ k : Fin 3, u k ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hu_ne (funext hall)
  obtain ⟨k, huk⟩ := hex_k
  let σ : Fin 3 ≃ Fin 3 := Equiv.swap 0 k
  let u' : Fin 3 → ℝ := u ∘ σ
  have hu'0 : u' 0 ≠ 0 := by simpa [u', σ] using huk
  let w : Fin 2 → ℝ := fun j ↦ u' j.succ / u' 0
  obtain ⟨F_sw, hFsw_eq⟩ : ∃ F_sw, F_sw = MvPolynomial.renameEquiv ℝ σ F₀ := ⟨_, rfl⟩
  obtain ⟨G, hG_eq⟩ : ∃ G, G = shearAlgEquiv w F_sw := ⟨_, rfl⟩
  have hF₀_irred : Irreducible F₀ := by
    rw [hF₀_eq]
    exact irreducible_algEquiv (shiftAlgEquiv x₀) hQ_irred
  have hG_irred : Irreducible G := by
    rw [hG_eq, hFsw_eq]
    exact irreducible_algEquiv (shearAlgEquiv w)
      (irreducible_algEquiv (MvPolynomial.renameEquiv ℝ σ) hF₀_irred)
  have hFsw_hom : F_sw.IsHomogeneous D := by
    rw [hFsw_eq]
    exact hF₀_hom.rename_isHomogeneous
  have hG_hom : G.IsHomogeneous D := by
    rw [hG_eq, shearAlgEquiv_apply]
    have hsh1 : ∀ i : Fin 3, (shearMap w i).IsHomogeneous 1 := by
      intro i
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · exact MvPolynomial.isHomogeneous_X ℝ 0
      · exact (MvPolynomial.isHomogeneous_X ℝ j.succ).add
          (MvPolynomial.isHomogeneous_C_mul_X (w j) 0)
    simpa using hFsw_hom.aeval (shearMap w) hsh1
  -- Show `G` is independent of `X 0`: `eval (Fin.cons s y) G = eval (Fin.cons 0 y) G`
  have hG_indep : ∀ (s : ℝ) (y : Fin 2 → ℝ),
      MvPolynomial.eval (Fin.cons s y) G = MvPolynomial.eval (Fin.cons 0 y) G := by
    intro s y
    have hpt1 : Fin.cons s y = unShearPt w (Fin.cons 0 y + s • Fin.cons 1 w) := by
      ext i
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · simp [unShearPt]
      · simp [unShearPt]; ring
    have hpt0 : Fin.cons (0 : ℝ) y = unShearPt w (Fin.cons 0 y) := by
      ext i
      refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp [unShearPt]
    have hcons_w : Fin.cons (1 : ℝ) w = (u' 0)⁻¹ • u' := by
      ext i
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · simp [inv_mul_cancel₀ hu'0]
      · simp [w, div_eq_inv_mul]
    have h_eval_sw : ∀ z : Fin 3 → ℝ, MvPolynomial.eval z F_sw = MvPolynomial.eval (z ∘ σ) F₀ := by
      intro z
      rw [hFsw_eq]
      change MvPolynomial.eval z (MvPolynomial.rename σ F₀) = MvPolynomial.eval (z ∘ σ) F₀
      exact MvPolynomial.eval_rename σ z F₀
    conv_lhs => rw [hpt1, hG_eq, eval_unShearPt_shearAlgEquiv, h_eval_sw]
    conv_rhs => rw [hpt0, hG_eq, eval_unShearPt_shearAlgEquiv, h_eval_sw]
    have hcomp_eq : (Fin.cons 0 y + s • Fin.cons 1 w) ∘ σ =
        (Fin.cons 0 y ∘ σ) + (s * (u' 0)⁻¹) • u := by
      rw [hcons_w, smul_smul]
      ext i
      simp only [Function.comp_apply, Pi.add_apply, Pi.smul_apply, u']
      have hσ : σ (σ i) = i := Equiv.swap_apply_self 0 k i
      rw [hσ]
    rw [hcomp_eq, hinv_u]
  -- Project `G` to `G₀ : MvPolynomial (Fin 2) ℝ` with `G = MvPolynomial.rename Fin.succ G₀`
  let zeroConsX : Fin 3 → MvPolynomial (Fin 2) ℝ :=
    Fin.cons (0 : MvPolynomial (Fin 2) ℝ) MvPolynomial.X
  obtain ⟨G₀, hG₀_eq⟩ : ∃ G₀ : MvPolynomial (Fin 2) ℝ,
      G₀ = MvPolynomial.aeval zeroConsX G :=
    ⟨_, rfl⟩
  have hG₀_eval : ∀ y : Fin 2 → ℝ,
      MvPolynomial.eval y G₀ = MvPolynomial.eval (Fin.cons 0 y) G := by
    intro y
    rw [hG₀_eq]
    have hcomp : (MvPolynomial.aeval y).comp
        (MvPolynomial.aeval zeroConsX) =
        MvPolynomial.aeval (Fin.cons (0 : ℝ) y) := by
      apply MvPolynomial.algHom_ext
      intro i
      refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp [zeroConsX]
    exact DFunLike.congr_fun hcomp G
  have hG_rename : G = MvPolynomial.rename Fin.succ G₀ := by
    apply MvPolynomial.funext
    intro z
    rw [MvPolynomial.eval_rename]
    have htail : z ∘ Fin.succ = Fin.tail z := rfl
    rw [htail, hG₀_eval, ← hG_indep (z 0) (Fin.tail z), Fin.cons_self_tail]
  have hG₀_hom : G₀.IsHomogeneous D := by
    rw [hG₀_eq]
    have hcons1 : ∀ i : Fin 3, (zeroConsX i).IsHomogeneous 1 := by
      intro i
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · exact MvPolynomial.isHomogeneous_zero (Fin 2) ℝ 1
      · exact MvPolynomial.isHomogeneous_X ℝ j
    simpa using hG_hom.aeval zeroConsX hcons1
  have hG₀_ne : G₀ ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hG_rename
    exact hG_irred.ne_zero hG_rename
  have hG₀_not_unit : ¬ IsUnit G₀ :=
    not_isUnit_of_isHomogeneous_pos hG₀_hom (by omega)
  have hret : ∀ P : MvPolynomial (Fin 2) ℝ,
      MvPolynomial.aeval zeroConsX (MvPolynomial.rename Fin.succ P) = P := by
    intro P
    have hcomp : (MvPolynomial.aeval zeroConsX).comp
        (MvPolynomial.rename Fin.succ) = AlgHom.id ℝ (MvPolynomial (Fin 2) ℝ) := by
      apply MvPolynomial.algHom_ext
      intro j
      simp [zeroConsX]
    exact DFunLike.congr_fun hcomp P
  have hG₀_irred : Irreducible G₀ := by
    refine ⟨hG₀_not_unit, fun A B hAB ↦ ?_⟩
    have hG_prod : G = MvPolynomial.rename Fin.succ A * MvPolynomial.rename Fin.succ B := by
      rw [hG_rename, hAB, map_mul]
    rcases hG_irred.isUnit_or_isUnit hG_prod with hA | hB
    · obtain ⟨c, hc, hc_eq⟩ := eq_C_of_isUnit hA
      left
      have hA_eq : A = MvPolynomial.C c := by
        rw [← hret A, hc_eq]
        simp
      rw [hA_eq]
      exact (Ne.isUnit hc).map MvPolynomial.C
    · obtain ⟨c, hc, hc_eq⟩ := eq_C_of_isUnit hB
      right
      have hB_eq : B = MvPolynomial.C c := by
        rw [← hret B, hc_eq]
        simp
      rw [hB_eq]
      exact (Ne.isUnit hc).map MvPolynomial.C
  -- By `eval_ne_zero_of_isHomogeneous_irreducible`, `Z(G₀) = {0}`, so `Z(Q) = {x₀ + t • u}`
  have hZQ_line : ∀ x : Fin 3 → ℝ,
      MvPolynomial.eval x Q = 0 → ∃ t : ℝ, x = x₀ + t • u := by
    intro x hx0_eval
    let z : Fin 3 → ℝ := (x - x₀) ∘ σ
    have hz_eval : MvPolynomial.eval (unShearPt w z) G = 0 := by
      rw [hG_eq, eval_unShearPt_shearAlgEquiv, hFsw_eq]
      change MvPolynomial.eval z (MvPolynomial.rename σ F₀) = 0
      rw [MvPolynomial.eval_rename]
      have hσ_inv : z ∘ σ = x - x₀ := by
        ext i
        dsimp only [z, σ]
        simp only [Function.comp_apply, Equiv.swap_apply_self]
      rw [hσ_inv, hF₀_eq, eval_shiftAlgEquiv]
      have hadd : x₀ + (x - x₀) = x := by abel
      rwa [hadd]
    rw [hG_rename, MvPolynomial.eval_rename] at hz_eval
    have htail_zero : unShearPt w z ∘ Fin.succ = 0 := by
      by_contra hne_y
      exact eval_ne_zero_of_isHomogeneous_irreducible hG₀_hom hQ_deg hG₀_irred _ hne_y hz_eval
    have hz_prop : ∀ j : Fin 2, z j.succ = w j * z 0 := by
      intro j
      have hj := congrFun htail_zero j
      simp only [Function.comp_apply, unShearPt, Fin.cons_succ, Pi.zero_apply] at hj
      linarith
    have hz_smul : z = (z 0 / u' 0) • u' := by
      ext i
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · simp [div_mul_cancel₀ _ hu'0]
      · simp only [Pi.smul_apply, smul_eq_mul, hz_prop j, w]
        ring
    refine ⟨z 0 / u' 0, ?_⟩
    ext i
    have hi := congrFun hz_smul (σ i)
    dsimp only [z, u', σ] at hi ⊢
    simp only [Function.comp_apply, Equiv.swap_apply_self, Pi.sub_apply,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
    linarith
  -- Every affine line `ℓ ∈ L₀` is contained in `{x₀ + t • u | t : ℝ}`, hence equals it!
  have hL₀_subsingleton : #L₀ ≤ 1 := by
    refine Finset.card_le_one.mpr fun ℓ₁ hℓ₁ ℓ₂ hℓ₂ ↦ ?_
    have hℓ_eq : ∀ ℓ ∈ L₀, (ℓ : Set (Fin 3 → ℝ)) = {x | ∃ t : ℝ, x = x₀ + t • u} := by
      intro ℓ hℓ
      obtain ⟨p, v, _, hv_ne, _, hparam⟩ :=
        exists_line_param_of_finrank_eq_one ℓ (hL₀_lines ℓ hℓ).2
      obtain ⟨t₀, ht₀⟩ := hZQ_line p (hL₀_zero ℓ hℓ p ((hparam p).mpr ⟨0, by simp⟩))
      obtain ⟨t₁, ht₁⟩ := hZQ_line (p + (1 : ℝ) • v)
        (hL₀_zero ℓ hℓ _ ((hparam _).mpr ⟨1, rfl⟩))
      have hv_eq : v = (t₁ - t₀) • u := by
        ext i
        have h0 := congrFun ht₀ i
        have h1 := congrFun ht₁ i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_mul] at h0 h1 ⊢
        linarith
      have hdt_ne : t₁ - t₀ ≠ 0 := by
        intro h0
        rw [h0, zero_smul] at hv_eq
        exact hv_ne hv_eq
      ext x
      rw [SetLike.mem_coe, hparam x]
      constructor
      · rintro ⟨s, rfl⟩
        exact ⟨t₀ + s * (t₁ - t₀), by ext i; simp [ht₀, hv_eq]; ring⟩
      · rintro ⟨t, rfl⟩
        refine ⟨(t - t₀) / (t₁ - t₀), ?_⟩
        ext i
        simp only [ht₀, hv_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        have hdiv : (t - t₀) / (t₁ - t₀) * (t₁ - t₀) = t - t₀ := div_mul_cancel₀ _ hdt_ne
        calc x₀ i + t * u i = x₀ i + (t₀ + (t - t₀)) * u i := by ring
          _ = x₀ i + (t₀ + (t - t₀) / (t₁ - t₀) * (t₁ - t₀)) * u i := by rw [hdiv]
          _ = x₀ i + t₀ * u i + (t - t₀) / (t₁ - t₀) * ((t₁ - t₀) * u i) := by ring
    exact SetLike.ext' (by rw [hℓ_eq ℓ₁ hℓ₁, hℓ_eq ℓ₂ hℓ₂])
  have hD_prod : 2 ≤ D * (D - 1) := by
    have h1 : 1 ≤ D - 1 := by omega
    exact le_trans (by omega : 2 ≤ 2 * 1) (Nat.mul_le_mul hQ_deg h1)
  omega

/-- **Cubic Cone-Vertex Corollary (7 lines)**:
If `Q : MvPolynomial (Fin 3) ℝ` is irreducible with `2 ≤ Q.totalDegree ≤ 3`, then at most one
point in `ℝ³` lies on `7` or more distinct affine lines contained in `{x | MvPolynomial.eval x Q = 0}`. -/
theorem cone_vertex_cubic_seven_lines
    {Q : MvPolynomial (Fin 3) ℝ} (hQ_irred : Irreducible Q)
    (hQ_deg_lo : 2 ≤ Q.totalDegree) (hQ_deg_hi : Q.totalDegree ≤ 3)
    {x₀ x₁ : Fin 3 → ℝ}
    (L₀ L₁ : Finset (AffineSubspace ℝ (Fin 3 → ℝ)))
    (hL₀_lines : ∀ ℓ ∈ L₀, (ℓ : Set (Fin 3 → ℝ)).Nonempty ∧ Module.finrank ℝ ℓ.direction = 1)
    (hL₁_lines : ∀ ℓ ∈ L₁, (ℓ : Set (Fin 3 → ℝ)).Nonempty ∧ Module.finrank ℝ ℓ.direction = 1)
    (hL₀_zero : ∀ ℓ ∈ L₀, ∀ x ∈ ℓ, MvPolynomial.eval x Q = 0)
    (hL₁_zero : ∀ ℓ ∈ L₁, ∀ x ∈ ℓ, MvPolynomial.eval x Q = 0)
    (hx₀ : ∀ ℓ ∈ L₀, x₀ ∈ ℓ) (hx₁ : ∀ ℓ ∈ L₁, x₁ ∈ ℓ)
    (hcard₀ : 7 ≤ #L₀) (hcard₁ : 7 ≤ #L₁) :
    x₀ = x₁ := by
  by_contra hne
  have hprod_le : Q.totalDegree * (Q.totalDegree - 1) ≤ 6 := by
    have h1 : Q.totalDegree - 1 ≤ 2 := by omega
    exact le_trans (Nat.mul_le_mul hQ_deg_hi h1) (by decide)
  exact card_lines_through_point_in_irreducible_surface hQ_irred hQ_deg_lo hne L₀ L₁
    hL₀_lines hL₁_lines hL₀_zero hL₁_zero hx₀ hx₁ (by omega) (by omega)

/-- **Cubic Cone-Vertex Corollary (10 lines, `cone_vertex_cubic_ten_lines`)**:
If `Q : MvPolynomial (Fin 3) ℝ` is irreducible with `2 ≤ Q.totalDegree ≤ 3`, then at most one
point in `ℝ³` lies on `10` or more (indeed `7` or more) distinct affine lines contained in
`{x | MvPolynomial.eval x Q = 0}`. -/
theorem cone_vertex_cubic_ten_lines
    {Q : MvPolynomial (Fin 3) ℝ} (hQ_irred : Irreducible Q)
    (hQ_deg_lo : 2 ≤ Q.totalDegree) (hQ_deg_hi : Q.totalDegree ≤ 3)
    {x₀ x₁ : Fin 3 → ℝ}
    (L₀ L₁ : Finset (AffineSubspace ℝ (Fin 3 → ℝ)))
    (hL₀_lines : ∀ ℓ ∈ L₀, (ℓ : Set (Fin 3 → ℝ)).Nonempty ∧ Module.finrank ℝ ℓ.direction = 1)
    (hL₁_lines : ∀ ℓ ∈ L₁, (ℓ : Set (Fin 3 → ℝ)).Nonempty ∧ Module.finrank ℝ ℓ.direction = 1)
    (hL₀_zero : ∀ ℓ ∈ L₀, ∀ x ∈ ℓ, MvPolynomial.eval x Q = 0)
    (hL₁_zero : ∀ ℓ ∈ L₁, ∀ x ∈ ℓ, MvPolynomial.eval x Q = 0)
    (hx₀ : ∀ ℓ ∈ L₀, x₀ ∈ ℓ) (hx₁ : ∀ ℓ ∈ L₁, x₁ ∈ ℓ)
    (hcard₀ : 10 ≤ #L₀) (hcard₁ : 10 ≤ #L₁) :
    x₀ = x₁ :=
  cone_vertex_cubic_seven_lines hQ_irred hQ_deg_lo hQ_deg_hi L₀ L₁
    hL₀_lines hL₁_lines hL₀_zero hL₁_zero hx₀ hx₁ (by omega) (by omega)

end ConeVertex


/-
## Part 5: Univariate Vector-Field Line Containment Lemma
-/

section VectorFieldLine

/-- Polynomial chain rule along an affine line `t ↦ x₀ + t • v₀`. -/
lemma derivative_lineRestriction {d : ℕ} (x₀ v₀ : Fin d → ℝ)
    (P : MvPolynomial (Fin d) ℝ) :
    (lineRestriction x₀ v₀ P).derivative =
      ∑ i : Fin d, Polynomial.C (v₀ i) * lineRestriction x₀ v₀ (MvPolynomial.pderiv i P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp [lineRestriction]
  | add P R ihP ihR =>
    simp only [map_add, ihP, ihR, mul_add, Finset.sum_add_distrib]
  | mul_X P j ihP =>
    have hX : lineRestriction x₀ v₀ (MvPolynomial.X j) =
        Polynomial.C (x₀ j) + Polynomial.C (v₀ j) * Polynomial.X := by
      simp [lineRestriction]
    have hdX : (Polynomial.C (x₀ j) + Polynomial.C (v₀ j) * Polynomial.X).derivative =
        Polynomial.C (v₀ j) := by
      simp
    rw [map_mul, hX, Polynomial.derivative_mul, hdX, ihP, Finset.sum_mul]
    have hrhs : ∑ i : Fin d,
        Polynomial.C (v₀ i) * lineRestriction x₀ v₀ (MvPolynomial.pderiv i (P * MvPolynomial.X j)) =
        (∑ i : Fin d, Polynomial.C (v₀ i) * lineRestriction x₀ v₀ (MvPolynomial.pderiv i P) *
          (Polynomial.C (x₀ j) + Polynomial.C (v₀ j) * Polynomial.X)) +
        lineRestriction x₀ v₀ P * Polynomial.C (v₀ j) := by
      have hterm : ∀ i : Fin d,
          Polynomial.C (v₀ i) *
            lineRestriction x₀ v₀ (MvPolynomial.pderiv i (P * MvPolynomial.X j)) =
          Polynomial.C (v₀ i) * lineRestriction x₀ v₀ (MvPolynomial.pderiv i P) *
            (Polynomial.C (x₀ j) + Polynomial.C (v₀ j) * Polynomial.X) +
          (if j = i then lineRestriction x₀ v₀ P * Polynomial.C (v₀ i) else 0) := by
        intro i
        rw [MvPolynomial.pderiv_mul, map_add, map_mul, map_mul, hX]
        by_cases hji : j = i
        · subst hji
          rw [if_pos rfl, MvPolynomial.pderiv_X_self, map_one]
          ring
        · rw [if_neg hji, MvPolynomial.pderiv_X_of_ne hji, map_zero]
          ring
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq]
      simp
    rw [hrhs]

/-- **Univariate Vector-Field Line Containment Lemma
(`line_subset_zeroLocus_of_dvd_directional_deriv`)**:
Suppose the polynomial directional derivative `∑ i, V_poly i * pderiv i Q` is divisible by `Q`
(`= H * Q`), `s_poly(x₀) ≠ 0`, and along the ray `t ↦ x₀ + t • V(x₀)` the vector field `V`
stays parallel to `V(x₀)` via `s_poly(x₀ + t • V(x₀)) • V(x₀) = s_poly(x₀) • V(x₀ + t • V(x₀))`.
If `Q(x₀) = 0`, then `Q(x₀ + t • V(x₀)) = 0` for all `t : ℝ`. -/
theorem line_subset_zeroLocus_of_dvd_directional_deriv {d : ℕ}
    {Q H s_poly : MvPolynomial (Fin d) ℝ}
    {V_poly : Fin d → MvPolynomial (Fin d) ℝ}
    {x₀ : Fin d → ℝ}
    (hderiv : ∑ i : Fin d, V_poly i * MvPolynomial.pderiv i Q = H * Q)
    (hs₀ : MvPolynomial.eval x₀ s_poly ≠ 0)
    (hcol : let V (x : Fin d → ℝ) : Fin d → ℝ := fun i ↦ MvPolynomial.eval x (V_poly i)
      ∀ t : ℝ, MvPolynomial.eval (x₀ + t • V x₀) s_poly • V x₀ =
        MvPolynomial.eval x₀ s_poly • V (x₀ + t • V x₀))
    (hQ₀ : MvPolynomial.eval x₀ Q = 0) :
    let V (x : Fin d → ℝ) : Fin d → ℝ := fun i ↦ MvPolynomial.eval x (V_poly i)
    ∀ t : ℝ, MvPolynomial.eval (x₀ + t • V x₀) Q = 0 := by
  intro V t
  let v₀ : Fin d → ℝ := V x₀
  obtain ⟨q, hq_eq⟩ : ∃ q : Polynomial ℝ, q = lineRestriction x₀ v₀ Q := ⟨_, rfl⟩
  obtain ⟨s₁, hs₁_eq⟩ : ∃ s₁ : Polynomial ℝ, s₁ = lineRestriction x₀ v₀ s_poly := ⟨_, rfl⟩
  obtain ⟨h₁, hh₁_eq⟩ : ∃ h₁ : Polynomial ℝ, h₁ = lineRestriction x₀ v₀ H := ⟨_, rfl⟩
  -- Establish the univariate polynomial ODE `s₁ * q.derivative = C (eval x₀ s_poly) * h₁ * q`
  have hode : s₁ * q.derivative = Polynomial.C (MvPolynomial.eval x₀ s_poly) * h₁ * q := by
    apply Polynomial.funext
    intro u
    rw [Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C,
      hs₁_eq, hh₁_eq, hq_eq, derivative_lineRestriction, eval_lineRestriction,
      eval_lineRestriction, eval_lineRestriction, Polynomial.eval_finsetSum, Finset.mul_sum]
    have hsum_eq :
        ∑ i : Fin d, MvPolynomial.eval (x₀ + u • v₀) s_poly *
          (Polynomial.C (v₀ i) * lineRestriction x₀ v₀ (MvPolynomial.pderiv i Q)).eval u =
        MvPolynomial.eval x₀ s_poly *
          ∑ i : Fin d, MvPolynomial.eval (x₀ + u • v₀) (V_poly i) *
            MvPolynomial.eval (x₀ + u • v₀) (MvPolynomial.pderiv i Q) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Polynomial.eval_mul, Polynomial.eval_C, eval_lineRestriction]
      have hcol_i := congrFun (hcol u) i
      dsimp only [V, v₀] at hcol_i ⊢
      simp only [Pi.smul_apply, smul_eq_mul] at hcol_i
      calc MvPolynomial.eval (x₀ + u • V x₀) s_poly *
            (V x₀ i * MvPolynomial.eval (x₀ + u • V x₀) (MvPolynomial.pderiv i Q))
          = (MvPolynomial.eval (x₀ + u • V x₀) s_poly * V x₀ i) *
              MvPolynomial.eval (x₀ + u • V x₀) (MvPolynomial.pderiv i Q) := by ring
        _ = (MvPolynomial.eval x₀ s_poly * MvPolynomial.eval (x₀ + u • V x₀) (V_poly i)) *
              MvPolynomial.eval (x₀ + u • V x₀) (MvPolynomial.pderiv i Q) := by rw [hcol_i]
        _ = MvPolynomial.eval x₀ s_poly *
              (MvPolynomial.eval (x₀ + u • V x₀) (V_poly i) *
                MvPolynomial.eval (x₀ + u • V x₀) (MvPolynomial.pderiv i Q)) := by ring
    rw [hsum_eq]
    have hderiv_eval := congrArg (MvPolynomial.eval (x₀ + u • v₀)) hderiv
    simp only [map_sum, map_mul] at hderiv_eval
    rw [hderiv_eval]
    ring
  -- Deduce `q = 0` by comparing root multiplicities at `0`
  have hq0 : q = 0 := by
    by_contra hq_ne
    have hq_root0 : q.IsRoot 0 := by
      rw [Polynomial.IsRoot, hq_eq, eval_lineRestriction]
      simpa using hQ₀
    obtain ⟨m, hm_def⟩ : ∃ m : ℕ, m = q.rootMultiplicity 0 := ⟨_, rfl⟩
    have hm_pos : 0 < m := by
      rw [hm_def]
      exact (Polynomial.rootMultiplicity_pos hq_ne).mpr hq_root0
    obtain ⟨r, hq_fac, hndvd⟩ := q.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hq_ne 0
    rw [← hm_def, Polynomial.C_0, sub_zero] at hq_fac
    rw [Polynomial.C_0, sub_zero] at hndvd
    have hr0 : r.eval 0 ≠ 0 := by
      intro hr_zero
      have hdvd_r : (Polynomial.X - Polynomial.C 0) ∣ r :=
        Polynomial.dvd_iff_isRoot.mpr hr_zero
      rw [Polynomial.C_0, sub_zero] at hdvd_r
      exact hndvd hdvd_r
    have hm_eq : m - 1 + 1 = m := Nat.sub_add_cancel hm_pos
    have hX_pow : (Polynomial.X : Polynomial ℝ) ^ m =
        Polynomial.X ^ (m - 1) * Polynomial.X := by
      rw [← pow_succ, hm_eq]
    have hq_deriv : q.derivative =
        Polynomial.X ^ (m - 1) * (Polynomial.C (m : ℝ) * r + Polynomial.X * r.derivative) := by
      rw [hq_fac, Polynomial.derivative_mul, Polynomial.derivative_X_pow, hX_pow]
      ring
    have hode' : Polynomial.X ^ (m - 1) *
        (s₁ * (Polynomial.C (m : ℝ) * r + Polynomial.X * r.derivative)) =
        Polynomial.X ^ (m - 1) *
          (Polynomial.C (MvPolynomial.eval x₀ s_poly) * h₁ * Polynomial.X * r) := by
      calc Polynomial.X ^ (m - 1) *
            (s₁ * (Polynomial.C (m : ℝ) * r + Polynomial.X * r.derivative))
          = s₁ * (Polynomial.X ^ (m - 1) *
              (Polynomial.C (m : ℝ) * r + Polynomial.X * r.derivative)) := by ring
        _ = s₁ * q.derivative := by rw [← hq_deriv]
        _ = Polynomial.C (MvPolynomial.eval x₀ s_poly) * h₁ * q := hode
        _ = Polynomial.C (MvPolynomial.eval x₀ s_poly) * h₁ *
              ((Polynomial.X ^ (m - 1) * Polynomial.X) * r) := by rw [hq_fac, hX_pow]
        _ = Polynomial.X ^ (m - 1) *
              (Polynomial.C (MvPolynomial.eval x₀ s_poly) * h₁ * Polynomial.X * r) := by ring
    have hX_ne : (Polynomial.X : Polynomial ℝ) ^ (m - 1) ≠ 0 :=
      pow_ne_zero (m - 1) Polynomial.X_ne_zero
    have hcancel := mul_left_cancel₀ hX_ne hode'
    have hev0 := congrArg (Polynomial.eval 0) hcancel
    simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C,
      Polynomial.eval_X, zero_mul, mul_zero, add_zero] at hev0
    have hs₁0 : s₁.eval 0 = MvPolynomial.eval x₀ s_poly := by
      rw [hs₁_eq, eval_lineRestriction]
      simp
    rw [hs₁0] at hev0
    have hm_cast_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
    exact mul_ne_zero hs₀ (mul_ne_zero hm_cast_ne hr0) hev0
  have hev : q.eval t = 0 := by simp [hq0]
  rwa [hq_eq, eval_lineRestriction] at hev

end VectorFieldLine


end Erdos1083
