import Submission.Core
import Submission.Spread

/-! Weighted energy of the alternating residue walk from a vacuum. -/
noncomputable section
namespace E821.Band
open Finset
open scoped ComplexConjugate Classical
variable (b : Band) {ι : Type} [Fintype ι] [DecidableEq ι]

private lemma crtTest_forward (l m B h D : ℕ) (θ t : ℝ) (f g : b.Labels ι → b.Res → ℂ) :
    b.crtTest l m B h D θ t f g =
      ∑ s, b.q.dot (f s) (b.hop (b.arc l m B h t) D θ false g s) := by
  simp only [crtTest, Law.dot, hop, mul_sum, Law.c_sum]
  refine sum_congr rfl fun s _ => sum_congr rfl fun z _ => sum_congr rfl fun d _ => ?_
  rw [rawpair, ← Law.c_mul]
  congr 1; funext x
  simp [entry, face, jump]
  ring

private lemma crtTest_backward (l m B h D : ℕ) (θ t : ℝ) (f g : b.Labels ι → b.Res → ℂ) :
    conj (b.crtTest l m B h D θ t f g) =
      ∑ z, b.q.dot (g z) (b.hop (b.arc l m B h t) D θ true f z) := by
  simp only [crtTest, Law.dot, hop, mul_sum, Law.c_sum, map_sum]
  rw [sum_comm]
  refine sum_congr rfl fun z _ => sum_congr rfl fun s _ => sum_congr rfl fun d _ => ?_
  rw [rawpair, ← Law.c_mul, ← Law.c_conj]
  conv_rhs => rw [← Pins.c_shift b (d : b.Res)]
  congr 1; funext x
  simp [entry, face, jump]
  ring

/-- Test in the reciprocal weight by multiplying each component by its energy weight. -/
private def weighted (a u : ℝ) (f : b.Res → ℂ) : b.Res → ℂ :=
  ∑ E : Finset b.Pr, ((a * u^E.card : ℝ) : ℂ) • b.q.part E f

private lemma dot_weighted (a u : ℝ) (f : b.Res → ℂ) :
    b.q.dot (b.weighted a u f) f = ↑(a * b.levels u f) := by
  simp only [weighted, Law.dot_sum_left, levels, mul_sum, Complex.ofReal_sum]
  refine sum_congr rfl fun E _ => ?_
  have h : b.q.dot (b.q.part E f) f = ↑(b.q.ms (b.q.part E f)) := by
    conv_lhs => rhs; rw [b.q.eq_sum_part f]
    rw [Law.dot_sum_right, sum_eq_single_of_mem E (mem_univ E), Law.dot_self]
    exact fun F _ hne => Law.dot_part_part b.unif hne.symm f f
  simp only [Law.dot, Pi.smul_apply, smul_eq_mul, map_mul, Complex.conj_ofReal, mul_assoc,
    Law.c_mul]
  rw [← Law.dot, h, ← Complex.ofReal_mul, mul_assoc]

private lemma part_weighted (a u : ℝ) (f : b.Res → ℂ) (E : Finset b.Pr) :
    b.q.part E (b.weighted a u f) = ((a * u^E.card : ℝ) : ℂ) • b.q.part E f := by
  have sm (r : ℂ) (g : b.Res → ℂ) :
      b.q.altP E Eᶜ (r • g) = r • b.q.altP E Eᶜ g := by
    simp only [Law.altP, Law.P_smul, smul_sum]
    exact sum_congr rfl fun _ _ => smul_comm _ _ _
  rw [weighted, Law.part, Law.altP_sum, sum_eq_single_of_mem E (mem_univ E)]
  · rw [sm, Law.altP_part, if_pos ⟨disjoint_compl_right, Subset.rfl⟩]
  intro F _ hF
  rw [sm, Law.altP_part, if_neg _, smul_zero]
  rintro ⟨hd, hs⟩
  exact hF ((disjoint_compl_right_iff.mp hd).antisymm hs)

private lemma levels_weighted (a u : ℝ) (hu : 0 < u) (f : b.Res → ℂ) :
    b.levels u⁻¹ (b.weighted a u f) = a^2 * b.levels u f := by
  unfold levels
  rw [mul_sum]
  refine sum_congr rfl fun E _ => ?_
  rw [b.part_weighted]
  simp only [Law.ms, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Complex.norm_real,
    Real.norm_eq_abs, sq_abs, Law.r_mul, inv_pow]
  field_simp

private lemma energy_vac (u : ℝ) (z : b.Labels ι) : b.energy u (b.vac z) = 1 := by
  have h (r : ℂ) : b.levels u (fun _ => r) = ‖r‖^2 := by
    have h0 : b.q.part ∅ (fun _ => r) = fun _ => r := by
      funext x; simp [Law.part, Law.P]
    unfold levels
    rw [sum_eq_single_of_mem ∅ (mem_univ _)]
    · simp [h0, Law.ms]
    intro E _ hE
    have he : b.q.part E (fun _ => r) = 0 := by
      rw [← h0, Law.part, Law.altP_part]
      simp [hE]
    simp [he, Law.ms]
  unfold energy vac
  simp [h, apply_ite]

private lemma energy_nn {u : ℝ} (hu : 0 ≤ u) (f : b.Labels ι → b.Res → ℂ) :
    0 ≤ b.energy u f := sum_nonneg fun _ _ => b.levels_nn hu _

/-- The scale `(2*c)⁻¹` lets us absorb half of the tested energy. -/
private lemma energy_of_test {u c : ℝ} (hu : 0 < u) (hc : 0 < c)
    (f : b.Labels ι → b.Res → ℂ) (X : ℝ)
    (H : ∀ g : b.Labels ι → b.Res → ℂ,
      ‖∑ s, b.q.dot (g s) (f s)‖ ≤ c * (b.energy u⁻¹ g + X)) :
    b.energy u f ≤ (2*c)^2 * X := by
  let a := (2*c)⁻¹
  have ha : 0 < a := by unfold a; positivity
  have h := H (fun s => b.weighted a u (f s))
  simp only [b.dot_weighted, energy, b.levels_weighted a u hu, ← Complex.ofReal_sum,
    ← mul_sum, Complex.norm_real, Real.norm_eq_abs] at h
  change |a * b.energy u f| ≤ c * (a^2 * b.energy u f + X) at h
  rw [abs_of_nonneg (mul_nonneg ha.le (b.energy_nn hu.le f))] at h
  dsimp [a] at h
  field_simp at h
  linarith only [h]

/-- Reading the walk from the outside in, each hop increases the input weight by `a²`. -/
private lemma walk_energy (C : b.Coef ι) (D : ℕ) (θ a c : ℝ) (ha : 1 ≤ a)
    (step : ∀ u : ℝ, 1 ≤ u → (u*a^2)^(Fintype.card ι + 1) ≤ 2 →
      ∀ rev f, b.energy u (b.hop C D θ rev f) ≤ (2*c)^2 * b.energy (u*a^2) f)
    (z : b.Labels ι) (j : ℕ) (rev : Bool) (u : ℝ) (hu : 1 ≤ u)
    (h : (u*a^(2*j))^(Fintype.card ι + 1) ≤ 2) :
    b.energy u (b.walk C D θ j rev (b.vac z)) ≤ ((2*c)^j)^2 := by
  induction j generalizing rev u with
  | zero => simp [walk, energy_vac]
  | succ j ih =>
    rw [Nat.mul_succ, pow_add a, mul_comm _ (a^2), ← mul_assoc] at h
    have hv : 1 ≤ u*a^2 := one_le_mul_of_one_le_of_one_le hu (one_le_pow₀ ha)
    have hv0 := zero_le_one.trans hv
    have h₂ := (pow_le_pow_left₀ hv0
      (le_mul_of_one_le_right hv0 (one_le_pow₀ ha (n := 2*j))) _).trans h
    rw [walk, pow_succ' (2*c), mul_pow]
    exact (step u hu h₂ rev _).trans
      (mul_le_mul_of_nonneg_left (ih (!rev) _ hv h) (sq_nonneg _))

theorem vacuum_bound (l m B h n d D : ℕ) (θ t J K : ℝ)
    (hD : ∀ (s : b.Labels ι) (T I : Finset ι) (w : ℕ), w ∈ b.shifts B I s → b.move h T I s w < D)
    (hJ : 1 ≤ J) (hK : 1 ≤ K)
    (hl : 0 < l) (hm : 0 < m) (hc : l + m ≤ Fintype.card ι) (hd : l + m ≤ d) (hh : 0 < h)
    (hhB : h ≤ B) (hok : b.RangeOK B n d)
    (j : ℕ) (rev : Bool) (z : b.Labels ι) (c : ℝ) (hc0 : 0 < c)
    (hc1 : residueBound b.L J K l m B n d (Fintype.card ι) ≤ c)
    (hJj : (1+1/J)^(2*j*(Fintype.card ι + 1)) ≤ 2) :
    (∑ s, b.q.ms (b.walk (b.arc l m B h t) D θ j rev (b.vac z) s)) ≤ ((2*c)^j)^2 := by
  have ha : 1 ≤ 1+1/J := by simp [(zero_lt_one.trans_le hJ).le]
  have hone (f : b.Labels ι → b.Res → ℂ) : b.energy 1 f = ∑ s, b.q.ms (f s) := by
    unfold energy
    exact sum_congr rfl fun s _ => by simpa [levels] using Law.sum_ms_part b.unif (f s)
  rw [← hone]
  refine b.walk_energy _ D θ (1+1/J) c ha ?_ z j rev 1 le_rfl ?_
  · intro u hu hvN r f
    let v := u * (1+1/J)^2
    have hu0 := zero_lt_one.trans_le hu
    have hv : 1 ≤ v := one_le_mul_of_one_le_of_one_le hu (one_le_pow₀ ha)
    have hv' : v ≤ 2 := (le_self_pow₀ hv (Nat.succ_ne_zero _)).trans hvN
    have huv : u ≤ v := le_mul_of_one_le_right hu0.le (one_le_pow₀ ha)
    have hlo : 1/2 ≤ u⁻¹ := by rw [one_div]; exact inv_anti₀ hu0 (huv.trans hv')
    have hhi : u⁻¹ ≤ 2 := (inv_le_one_of_one_le₀ hu).trans (by norm_num)
    have hNu : 1 ≤ 2 * (u⁻¹)^Fintype.card ι := by
      rw [inv_pow, le_mul_inv_iff₀ (pow_pos hu0 _), one_mul]
      exact (pow_le_pow_left₀ hu0.le huv _).trans ((pow_le_pow_right₀ hv (Nat.le_succ _)).trans hvN)
    have hNv : 1 ≤ 2 * v^Fintype.card ι :=
      one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hv)
    have hp : (1+1/J)^2 ≤ u⁻¹ * v := (inv_mul_cancel_left₀ hu0.ne' _).symm.le
    have hvlo : 1/2 ≤ v := le_trans (by norm_num) hv
    apply b.energy_of_test hu0 hc0
    intro g
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hc1 (add_nonneg
      (b.energy_nn (inv_nonneg.mpr hu0.le) g) (b.energy_nn (zero_le_one.trans hv) f)))
    have H := b.crt_bound l m B h n d D θ t J K hD hJ hK hl hm hc hd hh hhB hok
    cases r
    · rw [← crtTest_forward]
      exact H g f hlo hhi hvlo hv' hNu hNv hp
    · rw [← crtTest_backward, Complex.norm_conj, add_comm]
      exact H f g hvlo hv' hlo hhi hNv hNu (by rwa [mul_comm v])
  · simpa only [one_mul, ← pow_mul] using hJj

end E821.Band
