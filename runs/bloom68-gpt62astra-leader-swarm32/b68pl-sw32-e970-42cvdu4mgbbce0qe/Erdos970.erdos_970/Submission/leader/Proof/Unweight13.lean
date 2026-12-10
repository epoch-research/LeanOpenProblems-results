import Submission.Proof.Dyad13

/-! # Remove a normalized logarithmic Dirichlet weight on a dyad

Its inverse is a product of one increasing and one decreasing positive weight.
Two elementary finite summations by parts suffice; no differentiability of an
inverse cutoff or a smoothed target on the real log interval is required.
-/

set_option autoImplicit true
set_option relaxedAutoImplicit true


namespace Fejer13
open Finset Real

lemma shift {M : Type*} [AddCommMonoid M] (f : ℕ → M) (u r : ℕ) :
    (∑ i ∈ Ioc u (u+r), f i) = ∑ i ∈ range r, f (u+1+i) := by
  rw [← Ico_add_one_add_one_eq_Ioc,sum_Ico_eq_sum_range,show u+r+1-(u+1)=r by omega]

theorem reweight (g : ℕ → ℝ) (a : ℕ → ℂ) (u v : ℕ) {G A : ℝ} (hG : 0≤G) (hA : 0≤A)
    (huv : u≤v) (ha : ∀ b, u ≤ b → b≤v → ‖∑ n ∈ Ioc u b, a n‖ ≤ A)
    (h0 : ∀ i, u < i → i≤v → 0 ≤ g i ∧ g i ≤ G)
    (hvar : (∀ i, u < i → i<v → g i ≤ g (i+1)) ∨ (∀ i, u < i → i<v → g (i+1) ≤ g i)) :
    ‖∑ n ∈ Ioc u v, g n • a n‖ ≤ 2*G*A := by
  obtain he|hne := Nat.eq_or_lt_of_le huv
  · subst v; simp only [Ioc_self,sum_empty,norm_zero]; positivity
  let m := v-u
  let f := fun j => g (u+1+j)
  let c := fun j => a (u+1+j)
  have he : v = u+m := by dsimp [m]; omega
  have hm : 0 < m := by dsimp [m]; omega
  have hs (j) (hj : j ≤ m) : ‖∑ i ∈ range j, c i‖ ≤ A := by
    simpa only [shift] using ha (u+j) (by omega) (by omega)
  have hb (j) (hj : j < m) : 0 ≤ f j ∧ f j ≤ G := h0 _ (by omega) (by omega)
  have hm' : m-1 < m := by omega
  have hdiff : (∑ j ∈ range (m-1), |f (j+1)-f j|) ≤ G := by
    rcases hvar with h|h
    · have hh (j) (hj : j ∈ range (m-1)) : |f (j+1)-f j| = f (j+1)-f j := by
        apply abs_of_nonneg; apply sub_nonneg.mpr
        simpa only [f,← Nat.add_assoc] using h (u+1+j) (by omega) (by have := mem_range.mp hj; omega)
      rw [sum_congr rfl hh,sum_range_sub]
      linarith [(hb 0 hm).1,(hb _ hm').2]
    · have hh (j) (hj : j ∈ range (m-1)) : |f (j+1)-f j| = f j-f (j+1) := by
        rw [abs_sub_comm]; apply abs_of_nonneg; apply sub_nonneg.mpr
        simpa only [f,← Nat.add_assoc] using h (u+1+j) (by omega) (by have := mem_range.mp hj; omega)
      rw [sum_congr rfl hh,sum_range_sub']
      linarith [(hb 0 hm).2,(hb _ hm').1]
  rw [he,shift]
  change ‖∑ j ∈ range m, f j • c j‖ ≤ _
  rw [sum_range_by_parts]
  apply (norm_sub_le ..).trans
  have hfirst : ‖f (m-1) • ∑ i ∈ range m, c i‖ ≤ G*A := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hb _ hm').1]
    exact mul_le_mul (hb _ hm').2 (hs _ le_rfl) (norm_nonneg _) hG
  have hlast : ‖∑ i ∈ range (m-1), (f (i+1)-f i) • ∑ j ∈ range (i+1), c j‖ ≤ G*A := by
    apply (norm_sum_le ..).trans
    apply le_trans _ (mul_le_mul_of_nonneg_right hdiff hA)
    rw [sum_mul]
    refine sum_le_sum fun i hi => ?_
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hs _ (by have := mem_range.mp hi; omega)) (abs_nonneg _)
  linarith

/-- Undo both positive logarithmic weights using control on all subintervals. -/
theorem unweight (f : ℕ → ℂ) (k : ℕ) {L E : ℝ} (hL : 1≤L) (hE : 0≤E)
    (u v : ℕ) (hu : 0<u) (huv : u≤v) (hlu : L≤log u) (hlv : log v≤L+1)
    (ha : ∀ t, u≤t → t≤v → ‖∑ n ∈ Ioc u t, wt k L n • f n‖ ≤ E) :
    ‖∑ n ∈ Ioc u v, f n‖ ≤ 4*exp 3*exp L*E := by
  have hp : 0<L := by linarith
  let Q (n : ℕ) : ℝ := (n:ℝ)^(1+1/L)
  let d (n : ℕ) : ℝ := ((log n/L)^k)⁻¹
  have hq (i j : ℕ) (h : i≤j) : Q i ≤ Q j := rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr h) (by positivity)
  have hv' : 0<(v:ℝ) := by exact_mod_cast hu.trans_le huv
  have hqmax : Q v ≤ exp 3*exp L := by
    dsimp only [Q]; rw [rpow_def_of_pos hv' _,← exp_add]
    apply exp_le_exp.mpr
    have hz := mul_le_mul_of_nonneg_right hlv (by positivity : 0 ≤ 1+1/L)
    have h1 : 1/L ≤ 1 := (div_le_one hp).mpr hL
    have hs : (L+1)*(1+1/L) = L+2+1/L := by field_simp; ring
    linarith
  have hlog (n : ℕ) (hn : u≤n) : 1 ≤ log n/L := (one_le_div hp).mpr
    (hlu.trans (log_le_log (by exact_mod_cast hu) (Nat.cast_le.mpr hn)))
  have hdp (n : ℕ) (hn : u≤n) : 1 ≤ (log n/L)^k := one_le_pow₀ (hlog _ hn)
  have hdmax (n : ℕ) (hn : u≤n) : 0 ≤ d n ∧ d n ≤ 1 :=
    ⟨inv_nonneg.mpr (zero_le_one.trans (hdp _ hn)),inv_le_one_of_one_le₀ (hdp _ hn)⟩
  have hdr (n : ℕ) (hn : u<n) : d (n+1) ≤ d n := by
    apply inv_anti₀ (lt_of_lt_of_le zero_lt_one (hdp _ hn.le))
    apply pow_le_pow_left₀ (zero_le_one.trans (hlog _ hn.le))
    apply div_le_div_of_nonneg_right _ hp.le
    exact log_le_log (by exact_mod_cast hu.trans hn) (by exact_mod_cast n.le_succ)
  have hqa (t : ℕ) (hut : u≤t) (htv : t≤v) :
      ‖∑ n ∈ Ioc u t, Q n • wt k L n • f n‖ ≤ 2*(exp 3*exp L)*E := by
    exact reweight Q (fun n => wt k L n • f n) u t (by positivity) hE hut
      (fun b hub hbt => ha b hub (hbt.trans htv))
      (fun i _ hi => ⟨rpow_nonneg (Nat.cast_nonneg _) _, (hq _ _ (hi.trans htv)).trans hqmax⟩)
      (.inl (fun i _ _ => hq i _ (Nat.le_succ _)))
  have hh := reweight d (fun n => Q n • wt k L n • f n) u v (G:=1) zero_le_one (by positivity : 0≤2*(exp 3*exp L)*E)
    huv hqa (fun i hi _ => hdmax _ hi.le) (.inr (fun i hi _ => hdr _ hi))
  have he (i) (hi : i ∈ Ioc u v) : d i • Q i • wt k L i • f i = f i := by
    have hp' : 0 < (i:ℝ) := by exact_mod_cast hu.trans (mem_Ioc.mp hi).1
    have nz := (lt_of_lt_of_le zero_lt_one (hdp _ (mem_Ioc.mp hi).1.le)).ne'
    have nq := (rpow_pos_of_pos hp' (1+1/L)).ne'
    dsimp only [d,Q,wt]
    rw [rpow_neg hp'.le,smul_smul,smul_smul]
    field_simp [nz,nq]; simp
  rw [sum_congr rfl he] at hh
  exact hh.trans_eq (by ring)

end Fejer13
