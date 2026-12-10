import Submission.HNRadial.RadialLift
/-! Scalar passage from the polynomial cancellation identity to the finite Chebyshev test. -/
noncomputable section
open MeasureTheory Set Polynomial
open scoped InnerProductSpace BigOperators
namespace HN508Lift

lemma Good.weight {ψ g : ℝ → ℝ} (hψ : Good ψ) (B : ℝ) (hb : ∀ t, ‖g t‖ ≤ B) :
    Good (fun t => ψ t * g t) := by
  rcases hψ with ⟨⟨a,ha⟩,r,hr⟩
  refine ⟨⟨a*B,fun t => (norm_mul ..).trans_le (mul_le_mul (ha t) (hb t) (norm_nonneg _)
    ((norm_nonneg _).trans (ha t)))⟩,r,fun t h => by simp [hr t h]⟩
lemma LocInt.mono (L : LocInt) {f g : ℝ → ℝ} (hf : Good f) (hg : Good g) (hle : ∀ t, f t ≤ g t) :
    L.val f ≤ L.val g := by
  have hn : Good (fun t => (-1 : ℝ) * f t) := hf.smul (-1)
  have h := L.nonneg _ (hg.add hn) (fun t => by linarith [hle t])
  rw [L.add _ _ hg hn,L.mul (-1) _ hf] at h; linarith
lemma LocInt.zero (L : LocInt) : L.val (fun _ => 0) = 0 := by simpa using L.mul 0 _ (Good.zero (E := ℝ))
lemma LocInt.sum {ι : Type*} (L : LocInt) (S : Finset ι) (x : ι → ℝ → ℝ)
    (h : ∀ i ∈ S, Good (x i)) : Good (fun t => ∑ i ∈ S, x i t) ∧
    L.val (fun t => ∑ i ∈ S, x i t) = ∑ i ∈ S, L.val (x i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using And.intro (Good.zero (E := ℝ)) L.zero
  | insert i s hi ih =>
    rw [Finset.forall_mem_insert] at h
    obtain ⟨hg,hv⟩ := ih h.2
    simp only [Finset.sum_insert hi]
    exact ⟨h.1.add hg,(L.add _ _ h.1 hg).trans (by rw [hv])⟩

/-- Universal polynomial cancellation for this coefficient, with arbitrary continuous counterpart. -/
def HasContinuousPart (L : LocInt) (g : ℝ → ℝ) : Prop :=
  ∃ gc : ℝ → ℝ, Continuous gc ∧ ∀ (P : ℝ[X]), 0 < P.natDegree → ∀ ψ : ℝ → ℝ,
    Continuous ψ → HasCompactSupport ψ → L.val (fun t => ψ t * g (P.eval t)) = ∫ t, ψ t * gc (P.eval t)

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
variable (L : LocInt) (u : ℂ → E) (f : ℝ → ℝ) (hu : ∀ z w, ⟪u z,u w⟫_ℝ = f ‖z-w‖)
variable (hL : Agrees L)
variable (hc : ∀ A B : Space L E, HasContinuousPart L (fun t => ⟪action L E t A,B⟫_ℝ))
variable (hsing : ∀ ψ : ℝ → ℝ, Continuous ψ → HasCompactSupport ψ → L.val (fun t => ψ t * f |t|) = 0)
include hu hL hc hsing

private lemma cancel_pos (a b : ℝ) (ha : 0 < a) (hb : a ≤ b) (P : ℝ[X]) (hP : 0 < P.natDegree)
    (ψ : ℝ → ℝ) (hψ : Continuous ψ) (hK : HasCompactSupport ψ) (hψs : ∀ t ∈ Function.support ψ, P.eval t ∈ Icc a b) :
    L.val (fun t => ψ t * f (Real.sqrt (P.eval t))) = 0 := by
  obtain ⟨A,B,φ,hφ,hφ0,hφ1,hab⟩ := squared_radius_coeff L u f hu a b ha hb hL
  obtain ⟨gc,hgc,hall⟩ := hc A B
  have htst (w : ℝ → ℝ) (hw : Continuous w) (hkw : HasCompactSupport w) : (∫ t, w t * gc (t^2)) = 0 := by
    have hh := hall (X^2) (by simp) w hw hkw
    simp only [eval_pow,eval_X, hab,Real.sqrt_sq_eq_abs] at hh
    rw [← hh]; simp only [← mul_assoc]
    exact hsing (fun t => w t * φ (t^2)) (by fun_prop) hkw.mul_right
  have hcont : Continuous (fun t : ℝ => gc (t^2)) := by fun_prop
  have hzero : (fun t : ℝ => gc (t^2)) = (fun _ => 0) := by
    apply Measure.eq_of_ae_eq (μ := volume) _ hcont continuous_const
    apply ae_eq_zero_of_integral_contDiff_smul_eq_zero hcont.locallyIntegrable
    exact fun g hg hk => htst g hg.continuous hk
  have hgc0 (s : ℝ) (hs : 0 ≤ s) : gc s = 0 := by
    have := congrFun hzero (Real.sqrt s); simpa [Real.sq_sqrt hs] using this
  have he : (fun t => ψ t * f (Real.sqrt (P.eval t))) = fun t => ψ t * ⟪action L E (P.eval t) A,B⟫_ℝ := by
    funext t; rw [hab]; by_cases h : ψ t = 0
    · simp [h]
    · rw [hφ1 _ (hψs _ h),one_mul]
  rw [he,hall P hP ψ hψ hK]; apply integral_eq_zero_of_ae
  filter_upwards with t; by_cases h : ψ t = 0
  · simp [h]
  · simp [hgc0 _ (ha.le.trans (hψs _ h).1)]

/-- Conclusion instantiated at `ι = ℕ × ℕ` is literally `HN508Radial.HasChordCancel f`. -/
theorem finite_chord_test {ι : Type*} (S : Finset ι) (P : ι → ℝ[X]) (hD : ∀ i ∈ S, 0 < (P i).natDegree)
    (hN : ∀ i ∈ S, ∀ t ∈ Ioo (-1 : ℝ) 1, 0 ≤ (P i).eval t) (ε : ℝ) (hε : 0 < ε) :
    ∃ t ∈ Ioo (-1 : ℝ) 1, ∑ i ∈ S, f (Real.sqrt ((P i).eval t)) < ε := by
  classical
  let Z := ⋃ i ∈ S, {t : ℝ | (P i).IsRoot t}
  have hZ : Z.Finite := S.finite_toSet.biUnion fun i hi => finite_setOfPred_isRoot (ne_zero_of_natDegree_gt (hD _ hi))
  obtain ⟨t₀,ht₀,htg⟩ := (Ioo_infinite (by norm_num : (-1 : ℝ) < 1)).exists_notMem_finite hZ
  have hp (i) (hi : i ∈ S) : 0 < (P i).eval t₀ := by
    refine lt_of_le_of_ne (hN _ hi _ ht₀) (fun h => htg ?_)
    exact mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨hi,h.symm⟩⟩
  let V (i : ι) := (P i).eval ⁻¹' Ioo ((P i).eval t₀/2) ((P i).eval t₀+1)
  let U := Ioo (-1:ℝ) 1 ∩ ⋂ i ∈ S, V i
  have hU : IsOpen U := isOpen_Ioo.inter <| isOpen_biInter_finset (fun i _ => isOpen_Ioo.preimage (P i).continuous)
  have htU : t₀ ∈ U := ⟨ht₀,mem_iInter₂.mpr (fun i hi => ⟨by dsimp [V];linarith [hp i hi],by dsimp [V];linarith⟩)⟩
  obtain ⟨δ,hδ,hδU⟩ := Metric.isOpen_iff.mp hU t₀ htU
  let w : ContDiffBump t₀ := ⟨δ/2,δ,by linarith,by linarith⟩
  let ψ := w.normed volume
  have hψU : Function.support ψ ⊆ U := by rw [show Function.support ψ = Metric.ball t₀ δ from w.support_normed_eq]; exact hδU
  let v (i : ι) (t : ℝ) := ψ t * f (Real.sqrt ((P i).eval t))
  have hm (i) (hi : i ∈ S) : L.val (v i) = 0 := by
    apply cancel_pos L u f hu hL hc hsing ((P i).eval t₀/2) ((P i).eval t₀+1) (by linarith [hp i hi]) (by linarith [hp i hi]) _ (hD _ hi) _ w.continuous_normed w.hasCompactSupport_normed
    intro t ht; exact Ioo_subset_Icc_self (mem_iInter₂.mp (hψU ht).2 _ hi)
  have hfg (r : ℝ) (hr : 0 ≤ r) : ‖f r‖ ≤ ‖u 0‖^2 := by
    have hnorm (z : ℂ) : ‖u z‖ = ‖u 0‖ := by
      apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,hu,hu,sub_self,sub_self]
    have h := norm_inner_le_norm (𝕜 := ℝ) (u (r : ℂ)) (u 0)
    simpa [hu,hnorm (r:ℂ),Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr,pow_two] using h
  have hψg : Good ψ := Good.ofCompact w.continuous_normed w.hasCompactSupport_normed
  obtain ⟨hG,hval⟩ := L.sum S v (fun i _ => hψg.weight _ (fun t => hfg _ (Real.sqrt_nonneg _)))
  by_contra hn
  push_neg at hn
  have hh := L.mono (show Good (fun t => ε * ψ t) from hψg.smul ε) hG (fun t => by
    by_cases hh : ψ t = 0
    · simp [v, hh]
    · simp only [v,← Finset.mul_sum]; rw [mul_comm ε]
      exact mul_le_mul_of_nonneg_left (hn t (hψU hh).1) (w.nonneg_normed _))
  rw [hval,Finset.sum_eq_zero hm,L.mul ε _ hψg,hL _ w.continuous_normed w.hasCompactSupport_normed,w.integral_normed,mul_one] at hh
  exact hε.not_ge hh
end HN508Lift
#print axioms HN508Lift.finite_chord_test
