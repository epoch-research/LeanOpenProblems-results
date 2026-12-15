import Submission.VdcRow

/-! Row estimates in the form used for integration on the annulus. Rotation of
the row is allowed, and the partial summation argument is uniform in the residue
class. No splitting at zero is needed: the superlevels of the radial weight are
intervals. -/

noncomputable section
namespace E773.Vdc
open Finset Filter

/-- Partial summation by peeling off the least weight. -/
lemma sum_weight_bound {α : Type*} (s : Finset α) (f : α → ℂ) {w : α → ℝ} {W M : ℝ}
    (hW : 0 ≤ W) (hM : 0 ≤ M) (hw : ∀ a ∈ s, 0 ≤ w a ∧ w a ≤ W)
    (hf : ∀ u : ℝ, ‖∑ a ∈ s.filter (fun a => u < w a), f a‖ ≤ M) :
    ‖∑ a ∈ s, (w a : ℂ)*f a‖ ≤ W*M := by
  induction s using Finset.strongInductionOn generalizing w W with
  | _ s ih =>
    by_cases hn : s.Nonempty
    · obtain ⟨a, ha, hmin⟩ := s.exists_min_image w hn
      let t := s.filter fun x => w a < w x
      have ht : t ⊂ s := filter_ssubset.mpr ⟨a, ha, lt_irrefl _⟩
      have hsub : ‖∑ x ∈ t, ((w x - w a : ℝ) : ℂ)*f x‖ ≤ (W-w a)*M := by
        refine ih t ht (w := fun x => w x - w a) (sub_nonneg.mpr (hw a ha).2) ?_ ?_
        · intro x hx
          exact ⟨sub_nonneg.mpr (mem_filter.mp hx).2.le,
            sub_le_sub_right (hw x (mem_filter.mp hx).1).2 _⟩
        · intro u
          have he : t.filter (fun x => u < w x - w a) =
              s.filter (fun x => max (w a) (u + w a) < w x) := by
            ext x
            simp only [t, mem_filter, max_lt_iff, and_assoc, lt_sub_iff_add_lt]
          rw [he]
          exact hf _
      have hs : ‖∑ x ∈ s, f x‖ ≤ M := by
        have he : s.filter (fun x => (-1:ℝ) < w x) = s :=
          filter_true_of_mem fun x hx => lt_of_lt_of_le (by norm_num) (hw x hx).1
        simpa only [he] using hf (-1)
      have he : ∑ x ∈ s, (w x : ℂ)*f x =
          ∑ x ∈ t, ((w x - w a : ℝ) : ℂ)*f x + (w a:ℂ)*(∑ x ∈ s, f x) := by
        have he' : ∑ x ∈ t, ((w x - w a : ℝ) : ℂ)*f x =
            ∑ x ∈ s, ((w x - w a : ℝ) : ℂ)*f x := by
          apply sum_subset ht.1
          intro x hx hx'
          have he : w x = w a := (not_lt.mp (fun h => hx' (mem_filter.mpr ⟨hx, h⟩))).antisymm
            (hmin x hx)
          simp [he]
        rw [he', mul_sum, ← sum_add_distrib]
        exact sum_congr rfl fun x _ => by rw [Complex.ofReal_sub]; ring
      rw [he]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw a ha).1]
      refine (add_le_add hsub (mul_le_mul_of_nonneg_left hs (hw a ha).1)).trans ?_
      exact le_of_eq (by ring)
    · rw [not_nonempty_iff_eq_empty.mp hn, sum_empty, norm_zero]
      positivity

/-- The inverse-square weight on a row costs at most `1/c²` times the bound for
unweighted interval sums. -/
lemma radial_bound (s : Finset ℤ) (f : ℤ → ℂ) {c M : ℝ} (hc : 0 < c) (hM : 0 ≤ M)
    (hf : ∀ a b : ℤ, a ∈ s → b ∈ s →
      ‖∑ d ∈ s.filter (fun d => a ≤ d ∧ d ≤ b), f d‖ ≤ M) :
    ‖∑ d ∈ s, ((1/(c^2+(d:ℝ)^2) : ℝ) : ℂ)*f d‖ ≤ 1/c^2*M := by
  let w : ℤ → ℝ := fun d => 1/(c^2+(d:ℝ)^2)
  refine sum_weight_bound s f (w := w) (by positivity) hM ?_ ?_
  · intro a _
    exact ⟨by dsimp [w]; positivity,
      one_div_le_one_div_of_le (by positivity) (le_add_of_nonneg_right (sq_nonneg _))⟩
  intro u
  let t := s.filter fun d => u < w d
  by_cases ht : t.Nonempty
  · let a := t.min' ht
    let b := t.max' ht
    obtain ⟨ha, ha'⟩ := mem_filter.mp (show a ∈ t from t.min'_mem ht)
    obtain ⟨hb, hb'⟩ := mem_filter.mp (show b ∈ t from t.max'_mem ht)
    have he : t = s.filter (fun d => a ≤ d ∧ d ≤ b) := by
      ext d
      constructor
      · intro hd
        exact mem_filter.mpr ⟨(mem_filter.mp hd).1, t.min'_le _ hd, t.le_max' _ hd⟩
      intro hd
      obtain ⟨hs, ha₀, hb₀⟩ := mem_filter.mp hd
      refine mem_filter.mpr ⟨hs, ?_⟩
      rcases le_total (0:ℝ) (d:ℝ) with h|h
      · refine hb'.trans_le (one_div_le_one_div_of_le (by positivity) ?_)
        gcongr
      · refine ha'.trans_le (one_div_le_one_div_of_le (by positivity) ?_)
        have h' : (a:ℝ) ≤ d := by exact_mod_cast ha₀
        have he' := pow_le_pow_left₀ (neg_nonneg.mpr h) (neg_le_neg h') 2
        simpa using add_le_add_right he' (c^2)
    change ‖∑ d ∈ t, f d‖ ≤ M
    rw [he]
    exact hf a b ha hb
  · change ‖∑ d ∈ t, f d‖ ≤ M
    rw [not_nonempty_iff_eq_empty.mp ht, sum_empty, norm_zero]
    exact hM

/-- The angular character in radians. -/
def mode (j : ℤ) (z : ℂ) := Complex.exp (Complex.I * (j:ℂ) * (z.arg:ℂ))

lemma norm_mode (j : ℤ) (z : ℂ) : ‖mode j z‖ = 1 := by
  unfold mode
  rw [mul_assoc, ← Complex.ofReal_intCast, ← Complex.ofReal_mul]
  exact Complex.norm_exp_I_mul_ofReal _

lemma mode_mul (j : ℤ) {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) :
    mode j (z*w) = mode j z * mode j w := by
  have hp (u : ℂ) : mode j u = Complex.exp (u.arg * Complex.I)^j := by
    unfold mode
    rw [← Complex.exp_int_mul]
    congr 1
    ring
  have he : Complex.exp ((z*w).arg * Complex.I) =
      Complex.exp (z.arg * Complex.I) * Complex.exp (w.arg * Complex.I) := by
    have hn : (‖z*w‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr (mul_ne_zero hz hw)
    apply mul_left_cancel₀ hn
    rw [Complex.norm_mul_exp_arg_mul_I, norm_mul, Complex.ofReal_mul, mul_mul_mul_comm,
      Complex.norm_mul_exp_arg_mul_I, Complex.norm_mul_exp_arg_mul_I]
  rw [hp, hp, hp, he, mul_zpow]

lemma arg_eq {c : ℝ} (hc : 0 < c) (d : ℤ) :
    ((c:ℂ) + (d:ℂ)*Complex.I).arg = Real.arctan ((d:ℝ)/c) := by
  let z := (c:ℂ) + (d:ℂ)*Complex.I
  have hz : 0 < z.re := by simpa [z] using hc
  have ht := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz))
  exact (Real.arctan_eq_of_tan_eq (by simp [Complex.tan_arg, z]) ht).symm

/-- Signed angular mode on a rotated row. -/
theorem high_row_mode (A : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ R : ℕ in atTop,
      ∀ c : ℝ, (R:ℝ)/2 ≤ c → c ≤ 2*R →
      ∀ j : ℤ, (R:ℝ)^(1/4:ℝ) ≤ |(j:ℝ)| → |(j:ℝ)| ≤ (R:ℝ)^A →
      ∀ u : ℂ, u ≠ 0 → ∀ m : ℕ, 0 < m → ∀ r L H : ℤ,
        -2*(R:ℤ) ≤ L → H ≤ 2*(R:ℤ) →
        ‖∑ d ∈ (Icc L H).filter (fun d => (d-r) % (m:ℤ) = 0),
          mode j (u*((c:ℂ) + (d:ℂ)*Complex.I))‖ ≤ (R:ℝ)^(1-ε) := by
  obtain ⟨ε, he, ht⟩ := high_row_real A
  refine ⟨ε, he, ?_⟩
  filter_upwards [ht, eventually_ge_atTop (1:ℕ)] with R h hr
  intro c hc hc' j hj hJ u hu m hm r L H hl hh
  have hR : (1:ℝ) ≤ R := by exact_mod_cast hr
  have hc0 : 0 < c := by linarith
  have heq (d : ℤ) : mode j (u*((c:ℂ) + (d:ℂ)*Complex.I)) =
      mode j u * Complex.exp (Complex.I * (j:ℂ) * (Real.arctan ((d:ℝ)/c):ℂ)) := by
    have hz : (c:ℂ) + (d:ℂ)*Complex.I ≠ 0 := by
      intro h0
      exact hc0.ne' (by simpa using congrArg Complex.re h0)
    rw [mode_mul j hu hz]
    unfold mode
    rw [arg_eq hc0]
  simp_rw [heq, ← mul_sum, norm_mul, norm_mode, one_mul]
  simpa only [Complex.ofReal_intCast] using h c hc hc' j hj hJ m hm r L H hl hh

/-- The inverse-square-weighted estimate on a rotated row, ready for summation
across the annulus. The first coordinate may be as small as `R/2`. -/
theorem high_row_weighted (A : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ R : ℕ in atTop,
      ∀ c : ℝ, (R:ℝ)/2 ≤ c → c ≤ 2*R →
      ∀ j : ℤ, (R:ℝ)^(1/4:ℝ) ≤ |(j:ℝ)| → |(j:ℝ)| ≤ (R:ℝ)^A →
      ∀ u : ℂ, ‖u‖ = 1 → ∀ m : ℕ, 0 < m → ∀ r L H : ℤ,
        -2*(R:ℤ) ≤ L → H ≤ 2*(R:ℤ) →
        ‖∑ d ∈ (Icc L H).filter (fun d => (d-r) % (m:ℤ) = 0),
          let z := u*((c:ℂ) + (d:ℂ)*Complex.I)
          ((1/‖z‖^2:ℝ):ℂ) * mode j z‖ ≤ 4*(R:ℝ)^(-1-ε) := by
  obtain ⟨ε, he, ht⟩ := high_row_mode A
  refine ⟨ε, he, ?_⟩
  filter_upwards [ht, eventually_ge_atTop (1:ℕ)] with R h hr
  intro c hc hc' j hj hJ u hu m hm r L H hl hh
  have hr1 : (1:ℝ) ≤ R := by exact_mod_cast hr
  have hr0 : (0:ℝ) < R := by linarith
  have hc0 : 0 < c := by linarith
  have hu' : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; norm_num)
  have hnorm (d : ℤ) : ‖u*((c:ℂ) + (d:ℂ)*Complex.I)‖^2 = c^2+(d:ℝ)^2 := by
    rw [norm_mul, hu, one_mul, Complex.sq_norm]
    simp [Complex.normSq_apply, sq]
  have hs : 1/c^2*((R:ℝ)^(1-ε)) ≤ 4*(R:ℝ)^(-1-ε) := by
    calc
      _ ≤ 1/((R:ℝ)/2)^2*((R:ℝ)^(1-ε)) := by gcongr
      _ = _ := by
        rw [Real.rpow_sub hr0, Real.rpow_sub hr0, Real.rpow_one, Real.rpow_neg_one]
        field_simp
        norm_num
  dsimp only
  simp_rw [hnorm]
  refine le_trans (radial_bound _ _ hc0 (by positivity) ?_) hs
  intro a b ha hb
  have ha' := mem_Icc.mp (mem_filter.mp ha).1
  have hb' := mem_Icc.mp (mem_filter.mp hb).1
  let s := (Icc L H).filter fun d => (d-r) % (m:ℤ) = 0
  have heq : s.filter (fun d => a ≤ d ∧ d ≤ b) =
      (Icc a b).filter (fun d => (d-r) % (m:ℤ) = 0) := by
    ext d
    simp only [s, mem_filter, mem_Icc]
    omega
  rw [show ((Icc L H).filter (fun d => (d-r) % (m:ℤ) = 0)).filter
      (fun d => a ≤ d ∧ d ≤ b) = _ from heq]
  exact h c hc hc' j hj hJ u hu' m hm r a b (hl.trans ha'.1) (hb'.2.trans hh)

end E773.Vdc
