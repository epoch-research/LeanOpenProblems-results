import Submission.LiftBase773

/-!
# A negative eigenfunction for a normalized finite kernel

The normalized pairing `ip` differs from the Euclidean inner product by a factor
of `1 / Fintype.card ι`. This factor cancels in the Rayleigh quotient; an
`ip`-unit eigenfunction has Euclidean length `√(Fintype.card ι)`.
-/

namespace Erdos773.Native
noncomputable section
open Finset
set_option linter.unusedSectionVars false

variable {ι : Type*} [Fintype ι] [Nonempty ι]

lemma act_add (k : ι → ι → ℝ) (x y : ι → ℝ) : act k (x + y) = act k x + act k y := by
  funext i
  simp only [act, Pi.add_apply, mul_add, av_add]

lemma act_sub (k : ι → ι → ℝ) (x y : ι → ℝ) : act k (x - y) = act k x - act k y := by
  funext i
  simp only [act, Pi.sub_apply, mul_sub, av_sub]

lemma act_smul (k : ι → ι → ℝ) (t : ℝ) (x : ι → ℝ) : act k (t • x) = t • act k x := by
  funext i
  change av (fun j => k i j * (t * x j)) = t * av (fun j => k i j * x j)
  rw [← av_smul]
  exact av_congr (fun j => mul_left_comm _ _ _)

/-- The normalized kernel pairing as an iterated average. -/
lemma ip_act_eq_av_av (k : ι → ι → ℝ) (x y : ι → ℝ) :
    ip x (act k y) = av (fun i => av (fun j => x i * (k i j * y j))) :=
  av_congr (fun i => (av_smul (x i) (fun j => k i j * y j)).symm)

private lemma av_swap (F : ι → ι → ℝ) :
    av (fun i => av (fun j => F i j)) = av (fun j => av (fun i => F i j)) := by
  simp only [av, ← sum_div]
  rw [sum_comm]

lemma bil_comm {k : ι → ι → ℝ} (hsym : ∀ i j, k i j = k j i) (x y : ι → ℝ) :
    bil k x y = bil k y x := by
  simp only [bil, ip_act_eq_av_av]
  rw [av_swap]
  exact av_congr fun j => av_congr fun i => by rw [hsym i j]; ring

/-- A symmetric kernel is self-adjoint for the normalized pairing. -/
lemma ip_act_symm {k : ι → ι → ℝ} (hsym : ∀ i j, k i j = k j i) (x y : ι → ℝ) :
    ip x (act k y) = ip (act k x) y :=
  (bil_comm hsym x y).trans (ip_comm y (act k x))

/-- On a probability space the unit `ip` ball is in the unit `L1` ball. -/
lemma L1_le_one_of_ip_self_le_one {x : ι → ℝ} (hx : ip x x ≤ 1) : L1 x ≤ 1 := by
  have h : av (fun i => 2 * |x i|) ≤ av (fun i => x i * x i + 1) :=
    av_mono fun i => by nlinarith [sq_nonneg (|x i| - 1), sq_abs (x i)]
  rw [av_smul, av_add, av_const] at h
  change 2 * L1 x ≤ ip x x + 1 at h
  linarith

/-- Perturbing both inputs of the kernel form; this estimate does not require symmetry. -/
theorem abs_bil_sub_bil_le (k : ι → ι → ℝ) {K : ℝ} (hk : ∀ i j, |k i j| ≤ K)
    (p g : ι → ℝ) :
    |bil k p p - bil k g g| ≤ K * L1 (p - g) * (L1 p + L1 g) := by
  have split : bil k p p - bil k g g = bil k (p - g) p + bil k g (p - g) := by
    simp only [bil, ip_sub_left, act_sub, ip_sub_right]
    ring
  calc
    _ ≤ |bil k (p - g) p| + |bil k g (p - g)| := split ▸ abs_add_le _ _
    _ ≤ K * L1 (p - g) * L1 p + K * L1 g * L1 (p - g) :=
      add_le_add (abs_bil k hk _ _) (abs_bil k hk _ _)
    _ = _ := by ring

private def euclideanAct (k : ι → ι → ℝ) : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι where
  toFun v := WithLp.toLp 2 (act k v.ofLp)
  map_add' v w := congrArg (WithLp.toLp 2) (act_add k v.ofLp w.ofLp)
  map_smul' c v := congrArg (WithLp.toLp 2) (act_smul k c v.ofLp)

private lemma inner_eq_card_mul_ip (v w : EuclideanSpace ℝ ι) :
    inner ℝ v w = (Fintype.card ι : ℝ) * ip v.ofLp w.ofLp := by
  have hn : (Fintype.card ι : ℝ) ≠ 0 := by positivity
  simp only [PiLp.inner_apply, Real.inner_apply, ip, av, mul_div_cancel₀ _ hn]

private lemma norm_sq_eq_card_mul_ip (v : EuclideanSpace ℝ ι) :
    ‖v‖ ^ 2 = (Fintype.card ι : ℝ) * ip v.ofLp v.ofLp :=
  (real_inner_self_eq_norm_sq v).symm.trans (inner_eq_card_mul_ip v v)

private lemma euclideanAct_symmetric {k : ι → ι → ℝ} (hsym : ∀ i j, k i j = k j i) :
    (euclideanAct k).IsSymmetric := by
  intro v w
  rw [inner_eq_card_mul_ip, inner_eq_card_mul_ip]
  exact congrArg ((Fintype.card ι : ℝ) * ·) (ip_act_symm hsym v.ofLp w.ofLp).symm

/-- An eigenvector at the least Rayleigh quotient, scaled to a prescribed length. -/
private lemma eigen_le_rayleigh {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] (T : E →L[ℝ] E) (hs : (T : E →ₗ[ℝ] E).IsSymmetric)
    (u : E) (hu : u ≠ 0) (r : ℝ) (hr : 0 ≤ r) :
    ∃ (μ : ℝ) (w : E), μ ≤ T.rayleighQuotient u ∧ ‖w‖ = r ∧ T w = μ • w := by
  let Q (z : {z : E // z ≠ 0}) := T.rayleighQuotient z.val
  let μ := ⨅ z, Q z
  have hb : BddBelow (Set.range Q) := by
    refine ⟨-‖T‖, ?_⟩
    rintro _ ⟨z, rfl⟩
    exact (abs_le.mp (T.rayleighQuotient_le_norm z.val)).1
  have hev : Module.End.HasEigenvalue (T : E →ₗ[ℝ] E) μ :=
    hs.hasEigenvalue_iInf_of_finiteDimensional
  obtain ⟨w, hw⟩ := hev.exists_hasEigenvector
  let c := r * ‖w‖⁻¹
  refine ⟨μ, c • w, ciInf_le hb ⟨u, hu⟩, norm_smul_inv_norm' (𝕜 := ℝ) hr hw.2, ?_⟩
  rw [map_smul, show T w = μ • w from hw.apply_eq_smul, smul_comm c μ]

/-- A negative trial value on the normalized unit ball produces a normalized negative
kernel eigenfunction, with dimension-free `L1` and pointwise bounds. -/
theorem exists_neg_eigenfunction {k : ι → ι → ℝ} {K d : ℝ} {x : ι → ℝ}
    (hsym : ∀ i j, k i j = k j i) (hK : 1 ≤ K) (hk : ∀ i j, |k i j| ≤ K)
    (hd : 0 < d) (hxx : ip x x ≤ 1) (hxk : bil k x x ≤ -d) :
    ∃ (μ : ℝ) (g : ι → ℝ), μ ≤ -d ∧ ip g g = 1 ∧ L1 g ≤ 1 ∧ Box g (K / d) ∧
      act k g = μ • g := by
  let T : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
    LinearMap.toContinuousLinearMap (euclideanAct k)
  let u : EuclideanSpace ℝ ι := WithLp.toLp 2 x
  have hn : (0 : ℝ) < Fintype.card ι := by positivity
  have hu : u ≠ 0 := by
    intro h
    have hx0 : x = 0 := congrArg WithLp.ofLp h
    simp [hx0, bil, ip, av] at hxk
    linarith
  have hpos : 0 < ip x x :=
    (mul_pos_iff_of_pos_left hn).mp ((sq_pos_of_pos (norm_pos_iff.mpr hu)).trans_eq
      (norm_sq_eq_card_mul_ip u))
  have htrial : T.rayleighQuotient u ≤ -d := by
    change inner ℝ (euclideanAct k u) u / ‖u‖ ^ 2 ≤ -d
    rw [inner_eq_card_mul_ip, norm_sq_eq_card_mul_ip, mul_div_mul_left _ _ hn.ne']
    change ip (act k x) x / ip x x ≤ -d
    rw [ip_comm (act k x) x]
    apply (div_le_iff₀ hpos).2
    exact hxk.trans (by simpa only [mul_one] using mul_le_mul_of_nonpos_left hxx (neg_nonpos.mpr hd.le))
  obtain ⟨μ, v, hμ, hv, hTv⟩ := eigen_le_rayleigh T (euclideanAct_symmetric hsym) u hu
    (Real.sqrt (Fintype.card ι)) (Real.sqrt_nonneg _)
  let g := v.ofLp
  have hμd := hμ.trans htrial
  have hg : ip g g = 1 := by
    have hh := norm_sq_eq_card_mul_ip v
    rw [hv, Real.sq_sqrt hn.le] at hh
    exact mul_left_cancel₀ hn.ne' (hh.symm.trans (mul_one _).symm)
  have hL := L1_le_one_of_ip_self_le_one hg.le
  have heig : act k g = μ • g := congrArg WithLp.ofLp hTv
  refine ⟨μ, g, hμd, hg, hL, ?_, heig⟩
  intro i
  have hact := box_act hk g i
  rw [heig, Pi.smul_apply, smul_eq_mul, abs_mul] at hact
  have habs : d ≤ |μ| := (show d ≤ -μ by linarith).trans (neg_le_abs μ)
  apply (le_div_iff₀ hd).2
  calc
    |g i| * d ≤ |μ| * |g i| := by rw [mul_comm]; exact mul_le_mul_of_nonneg_right habs (abs_nonneg _)
    _ ≤ K * L1 g := hact
    _ ≤ K := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hL (zero_le_one.trans hK)

end
end Erdos773.Native

#print axioms Erdos773.Native.ip_act_symm
#print axioms Erdos773.Native.abs_bil_sub_bil_le
#print axioms Erdos773.Native.exists_neg_eigenfunction
