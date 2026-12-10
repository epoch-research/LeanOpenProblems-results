import Submission.Sel.PosBoundaryMarginal

/-! Certified unit edges of the saturated seven-site Moser spindle. -/
namespace HNSel.PosBoundary
open Set MeasureTheory

noncomputable def omega : ℂ := ⟨1/2, Real.sqrt 3/2⟩
noncomputable def zeta : ℂ := omega - 1
noncomputable def eta : ℂ := ⟨5/6, Real.sqrt 11/6⟩
noncomputable def site (i : Fin 7) : ℂ := match i.val with
  | 0 => 1 | 1 => zeta | 2 => omega | 3 => 0 | 4 => 1+eta*zeta | 5 => 1-eta | _ => 1+eta*(zeta-1)

def edgeList : List (Fin 7 × Fin 7) :=
  [(0,2),(0,3),(1,2),(1,3),(2,3),(0,4),(0,5),(4,6),(5,6),(4,5),(1,6)]

local macro "pbcoords" : tactic => `(tactic| norm_num [site, zeta, omega, eta, Complex.normSq_apply,
  Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
  Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.reduceFinMk])

local macro "pbrad" : tactic => `(tactic| (ring_nf; norm_num; try ring))

theorem unit_of_edge (i j : Fin 7) (h : (i,j) ∈ edgeList) : ‖site i - site j‖ = 1 := by
  suffices H : Complex.normSq (site i - site j) = 1 by
    have hk := Complex.sq_norm (site i - site j)
    nlinarith [norm_nonneg (site i - site j)]
  simp only [edgeList, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with h|h|h|h|h|h|h|h|h|h|h <;> rcases h with ⟨rfl,rfl⟩ <;> pbcoords <;> pbrad

private lemma forced_tip (a b u v : Fin 3) (hau : a ≠ u) (hav : a ≠ v) (hbu : b ≠ u)
    (hbv : b ≠ v) (huv : u ≠ v) : a = b := by omega

theorem no_three_site_image {U : Set ℂ} (F : ℂ → ℂ) (hF : Isometry F)
    (h : ∀ i, F (site i) ∈ U) (c : ℂ → Fin 3) : ¬ ProperThree U c := by
  intro hc
  let k (i : Fin 7) := c (F (site i))
  have ne (i j) (hij : (i,j) ∈ edgeList) : k i ≠ k j := hc (h _) (h _) (by
    simpa only [← dist_eq_norm, hF.dist_eq] using (show dist (site i) (site j) = 1 by
      rw [dist_eq_norm]; exact unit_of_edge i j hij))
  have h01 := forced_tip _ _ _ _ (ne 0 2 (by decide)) (ne 0 3 (by decide))
    (ne 1 2 (by decide)) (ne 1 3 (by decide)) (ne 2 3 (by decide))
  have h06 := forced_tip _ _ _ _ (ne 0 4 (by decide)) (ne 0 5 (by decide))
    (ne 4 6 (by decide)).symm (ne 5 6 (by decide)).symm (ne 4 5 (by decide))
  exact ne 1 6 (by decide) (h01.symm.trans h06)

/-- Index of the chosen hexagonal endpoint at each site. -/
def mark (i : Fin 7) : ℕ := match i.val with
  | 0 | 1 => 1 | 6 => 2 | _ => 0

lemma phase_zero : phase 0 = 1 := by simp [phase]
lemma phase_sixth : phase sixth = omega := by
  apply Complex.ext
  · exact Complex.exp_ofReal_mul_I_re sixth |>.trans Real.cos_pi_div_three
  · exact Complex.exp_ofReal_mul_I_im sixth |>.trans Real.sin_pi_div_three
lemma phase_two_sixth : phase (2*sixth) = zeta := by
  rw [two_mul,phase_add,phase_sixth]
  apply Complex.ext <;> norm_num [omega,zeta,Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.sub_im]
  all_goals ring_nf
  all_goals norm_num

local macro "pbmark" : tactic => `(tactic| (norm_num [mark,site,phase_zero,phase_sixth,phase_two_sixth]; try pbcoords))

lemma site_residual (i : Fin 7) : ‖site i - phase ((mark i : ℝ)*sixth)‖ = 1 := by
  suffices h : Complex.normSq (site i - phase ((mark i : ℝ)*sixth)) = 1 by
    have := Complex.sq_norm (site i - phase ((mark i : ℝ)*sixth)); nlinarith [norm_nonneg (site i - phase ((mark i : ℝ)*sixth))]
  fin_cases i <;> pbmark <;> pbrad

private lemma prod_bounds : (5 : ℝ) < Real.sqrt 3 * Real.sqrt 11 ∧ Real.sqrt 3 * Real.sqrt 11 < 6 := by
  have h : (Real.sqrt 3 * Real.sqrt 11)^2 = 33 := by rw [mul_pow]; norm_num
  constructor <;> nlinarith [Real.sqrt_nonneg 3, Real.sqrt_nonneg 11, mul_nonneg (Real.sqrt_nonneg 3) (Real.sqrt_nonneg 11)]

set_option maxHeartbeats 1000000 in
lemma site_inj : Function.Injective site := by
  intro i j hij
  have he := congrArg Complex.re hij
  obtain ⟨hl,hu⟩ := prod_bounds
  fin_cases i <;> fin_cases j <;> first | rfl | (
    norm_num [site,zeta,omega,eta,Complex.sub_re,Complex.add_re,Complex.mul_re] at he <;> linarith)

lemma site_zero_iff (i : Fin 7) : site i = 0 ↔ i = 3 :=
  ⟨fun h => site_inj (show site i = site 3 from h), fun h => h ▸ rfl⟩

lemma site_lt_two (i : Fin 7) : ‖site i‖ < 2 := by
  obtain ⟨hl,hu⟩ := prod_bounds
  suffices h : Complex.normSq (site i) < 4 by
    have := Complex.sq_norm (site i); nlinarith [norm_nonneg (site i)]
  fin_cases i <;> pbcoords <;> ring_nf <;> norm_num <;> linarith

end HNSel.PosBoundary
