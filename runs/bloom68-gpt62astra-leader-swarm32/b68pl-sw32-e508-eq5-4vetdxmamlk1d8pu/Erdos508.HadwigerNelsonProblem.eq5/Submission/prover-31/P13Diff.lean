import Submission.P13Grid

/-! Polynomial degree reduction and a finite-shift van der Corput argument. -/
noncomputable section
open Filter Finset Polynomial
open scoped BigOperators Topology Polynomial RealInnerProductSpace
namespace HN.Grid
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma norm_av_sq_le {m : ℕ} (hm : m ≠ 0) (f : ℕ → E) :
    ‖av m f‖^2 ≤ av m (fun i ↦ ‖f i‖^2) := by
  have hm' : 0 < (m : ℝ) := by positivity
  have hcs := sum_mul_sq_le_sq_mul_sq (range m) (fun _ ↦ (1:ℝ)) (fun i ↦ ‖f i‖)
  simp only [one_mul, one_pow, sum_const, card_range, nsmul_eq_mul, mul_one] at hcs
  have hb : ‖∑ i ∈ range m, f i‖ ^ 2 ≤ (∑ i ∈ range m, ‖f i‖)^2 := by
    gcongr; exact norm_sum_le _ _
  simp only [av, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hm'.le), smul_eq_mul, mul_pow]
  field_simp
  nlinarith

lemma norm_av_sq_eq (m : ℕ) (f : ℕ → E) :
    ‖av m f‖^2 = av m (fun i ↦ av m (fun j ↦ ⟪f i,f j⟫)) := by
  simp only [← real_inner_self_eq_norm_sq, av, real_inner_smul_left, real_inner_smul_right,
    sum_inner, inner_sum, smul_eq_mul, ← mul_sum]
  rw [sum_comm (f := fun i j : ℕ ↦ ⟪f j,f i⟫)]

lemma tendsto_av {m : ℕ} {f : ℕ → ℕ → E} {g : ℕ → E}
    (h : ∀ i < m, Tendsto (f i) atTop (𝓝 (g i))) :
    Tendsto (fun n ↦ av m (fun i ↦ f i n)) atTop (𝓝 (av m g)) := by
  apply Filter.Tendsto.const_smul
  exact tendsto_finsetSum _ fun i hi ↦ h i (mem_range.mp hi)

lemma grid_av (n k : ℕ) (f : ℚ → ℕ → E) :
    grid n (fun t ↦ av k (f t)) = av k (fun j ↦ grid n (fun t ↦ f t j)) :=
  av_comm _ _ _

lemma grid_const (n : ℕ) (x : E) : grid n (fun _ ↦ x) = x := av_const _ (Nat.factorial_ne_zero _) x

lemma dist_zero_grid_step (f : ℚ → E) {C : ℝ} (hC : ∀ t, ‖f t‖ = C)
    (hcor : ∀ h k : ℚ, h ≠ k → Tendsto (fun n ↦ grid n (fun t ↦ ⟪f (t+h),f (t+k)⟫)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ grid n f) atTop (𝓝 0) := by
  have hC0 : 0 ≤ C := (hC 0) ▸ norm_nonneg _
  rw [Metric.tendsto_atTop]
  intro ε he
  obtain ⟨m, hm⟩ := exists_nat_gt ((C^2 / ((ε/2)^2)) + 1)
  have hε : 0 < (ε/2)^2 := by positivity
  have hm' : 0 < (m:ℝ) := by
    have : 0 ≤ C^2/((ε/2)^2) := by positivity
    linarith
  have hm0 : m ≠ 0 := by exact_mod_cast hm'.ne'
  have hmε : C^2/(m:ℝ) < (ε/2)^2 := by
    have h := (div_lt_iff₀ hε).mp (show C^2/(ε/2)^2 < (m:ℝ) by linarith)
    exact (div_lt_iff₀ hm').mpr (by linarith)
  obtain ⟨D,hD⟩ := exists_nat_gt ((2*(m:ℝ)*C)/(ε/2) + 1)
  have hD0 : 0 < (D:ℝ) := by
    have : 0 ≤ (2*(m:ℝ)*C)/(ε/2) := by positivity
    linarith
  have hDq : (D:ℚ) ≠ 0 := by exact_mod_cast hD0.ne'
  have hDε : 2*((m:ℝ)/D)*C ≤ ε/2 := by
    have h : 2*(m:ℝ)*C < (D:ℝ)*(ε/2) := (div_lt_iff₀ (by linarith)).mp (by linarith)
    rw [show 2*((m:ℝ)/D)*C = (2*(m:ℝ)*C)/D by ring]
    apply (div_le_iff₀ hD0).mpr; linarith
  let h (i : ℕ) : ℚ := (i:ℚ)/D
  let g (t : ℚ) : E := av m (fun j ↦ f (t+h j))
  have hb : ∀ᶠ n : ℕ in atTop, ‖grid n g - grid n f‖ ≤ ε/2 := by
    have hb' : ∀ᶠ n : ℕ in atTop, ∀ i ∈ range m, ‖grid n (fun t ↦ f (t+h i)) - grid n f‖ ≤ ε/2 := by
      apply (range m).eventually_all.mpr
      intro i hi
      filter_upwards [eventually_norm_grid_shift_le (h i) (by dsimp[h]; positivity) f C
        (fun t ↦ (hC t).le)] with n hn
      refine hn.trans (le_trans ?_ hDε)
      simp only [h, Rat.cast_div, Rat.cast_natCast]
      gcongr; exact_mod_cast (mem_range.mp hi).le
    filter_upwards [hb'] with n hn
    have hg : grid n g = av m (fun i ↦ grid n (fun t ↦ f (t+h i))) := grid_av n m _
    rw [hg, ← av_const m hm0 (grid n f), ← av_sub]
    exact norm_av_le hm0 fun i hi ↦ hn i (mem_range.mpr hi)
  have hc i j : Tendsto (fun n ↦ grid n (fun t ↦ ⟪f (t+h i),f (t+h j)⟫)) atTop
      (𝓝 (if i=j then C^2 else (0:ℝ))) := by
    by_cases hij : i = j
    · subst j; simp only [if_true,real_inner_self_eq_norm_sq,hC,grid_const]; exact tendsto_const_nhds
    · rw [if_neg hij]; apply hcor
      intro eq; apply hij; exact_mod_cast (div_left_inj' hDq).mp eq
  have hs := tendsto_av (m := m) fun i _ ↦ tendsto_av (m := m) fun j _ ↦ hc i j
  have hdiag : av m (fun i ↦ av m (fun j ↦ if i=j then C^2 else 0)) = C^2/(m:ℝ) := by
    have hd : ∀ i ∈ range m, av m (fun j ↦ if i=j then C^2 else 0) = (m:ℝ)⁻¹ * C^2 := by
      intro i hi; simp [av, sum_ite_eq, hi]
    calc
      _ = av m (fun _ ↦ (m:ℝ)⁻¹ * C^2) := av_congr fun i hi ↦ hd i (mem_range.mpr hi)
      _ = _ := by rw [av_const _ hm0]; ring
  rw [hdiag] at hs
  have hcmp (n : ℕ) : ‖grid n g‖^2 ≤ av m (fun i ↦ av m (fun j ↦ grid n (fun t ↦ ⟪f (t+h i),f (t+h j)⟫))) := by
    have hh := norm_av_sq_le (Nat.factorial_ne_zero n) (fun i : ℕ ↦ g ((i:ℚ)/n.factorial))
    change ‖grid n g‖^2 ≤ grid n (fun t ↦ ‖g t‖^2) at hh
    convert hh using 1
    simp only [g,norm_av_sq_eq,grid_av]
  apply eventually_atTop.mp
  filter_upwards [hb, hs.eventually_lt_const hmε] with n hbn hsn
  rw [dist_zero_right]
  have hn : ‖grid n g‖ < ε/2 := by nlinarith [hcmp n]
  calc
    _ ≤ ‖grid n f - grid n g‖ + ‖grid n g‖ := by simpa using norm_add_le (grid n f - grid n g) (grid n g)
    _ < _ := by rw [norm_sub_rev]; linarith

lemma taylor_sub_degree {P : ℚ[X]} {h k : ℚ} (hk : h ≠ k) (hP : 0 < P.natDegree) :
    (taylor h P - taylor k P).natDegree = P.natDegree-1 := by
  let d := P.natDegree - 1
  have hd : d+1=P.natDegree := by dsimp[d]; omega
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro n hn
    rcases (show n=P.natDegree ∨ P.natDegree<n by omega) with rfl | hlt
    · simp
    · simp [coeff_eq_zero_of_natDegree_lt ((natDegree_taylor _ _).trans_lt hlt)]
  · change (taylor h P - taylor k P).coeff d ≠ 0
    rw [coeff_sub, taylor_coeff, taylor_coeff]
    let Q := hasseDeriv d P
    have hQ : Q.natDegree = 1 := by simp only [Q, natDegree_hasseDeriv]; omega
    have hnz : Q.coeff 1 ≠ 0 := by rw [← hQ, coeff_natDegree, leadingCoeff_ne_zero]; intro hz; simp [hz] at hQ
    change Q.eval h - Q.eval k ≠ 0
    conv_lhs => rw [eq_X_add_C_of_natDegree_le_one hQ.le]; simp only [eval_add,eval_mul,eval_C,eval_X]
    exact sub_ne_zero.mpr (by intro he; apply hk; exact mul_left_cancel₀ hnz (add_right_cancel he))

/-- Any translation-invariant Hilbert coefficient with vanishing affine-grid averages
also has vanishing averages on all nonconstant polynomials. -/
theorem polynomial_of_affine (u : ℚ → E) (κ : ℚ → ℝ) (hu : ∀ i j, ⟪u i,u j⟫ = κ (j-i))
    (hlin : ∀ a c : ℚ, a ≠ 0 → Tendsto (fun n ↦ grid n (fun t ↦ κ (a*t+c))) atTop (𝓝 0))
    (P : ℚ[X]) (hp : P.natDegree ≠ 0) :
    Tendsto (fun n ↦ grid n (fun t ↦ κ (P.eval t))) atTop (𝓝 0) := by
  induction hd0 : P.natDegree using Nat.strong_induction_on generalizing P with
  | h d ih =>
    by_cases hd : d ≤ 1
    · have he : P.natDegree = 1 := by omega
      have ha : P.coeff 1 ≠ 0 := by rw [← he,coeff_natDegree,leadingCoeff_ne_zero]; intro h0; simp [h0] at he
      convert hlin (P.coeff 1) (P.coeff 0) ha using 3
      ext t
      conv_lhs => rw [eq_X_add_C_of_natDegree_le_one he.le]; simp
    · have hnorm t : ‖u (P.eval t)‖ = ‖u 0‖ := by
        have hh := hu (P.eval t) (P.eval t); have h0 := hu 0 0
        simp only [sub_self, real_inner_self_eq_norm_sq] at hh h0
        exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (hh.trans h0.symm)
      have hc := dist_zero_grid_step (fun t ↦ u (P.eval t)) hnorm (fun h k hne ↦ by
        let Q := taylor k P - taylor h P
        have hQ : Q.natDegree = d-1 := (taylor_sub_degree hne.symm (Nat.pos_of_ne_zero hp)).trans (by omega)
        have hl := ih Q.natDegree (by omega) Q (by omega) rfl
        simpa only [Q,hu,eval_sub,taylor_eval] using hl)
      have hi := (tendsto_const_nhds (x:=u 0)).inner hc (𝕜:=ℝ)
      simpa only [grid,av, real_inner_smul_right,inner_sum,hu,sub_zero,inner_zero_right,smul_eq_mul] using hi

end HN.Grid
