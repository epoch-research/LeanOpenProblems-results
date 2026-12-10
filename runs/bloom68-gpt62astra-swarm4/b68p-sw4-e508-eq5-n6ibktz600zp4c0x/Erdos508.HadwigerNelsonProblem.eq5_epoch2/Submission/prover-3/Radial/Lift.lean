import Submission.Radial.CirclePoly
import Submission.Radial.Means

/-! # Transfer of a real radial Gram kernel to the full hyperreal plane -/
noncomputable section
namespace Radial
open scoped InnerProductSpace Topology BigOperators
open Filter ArchimedeanClass CirclePoly

/-- PSD of the radial kernel tested only on finite arrays of ordinary plane points. -/
def RadialGram (p : ℝ → ℝ) : Prop := ∀ (m : ℕ) (x : Fin m → ℂ) (a : Fin m → ℝ),
  0 ≤ ∑ i, ∑ j, a i * a j * p (dist (x i) (x j))

/-- The transferred scalar kernel evaluated at a **squared** distance. -/
def lifted (p : ℝ → ℝ) (v : ℝ*) : ℝ := stdPart (Germ.map (fun x => p (Real.sqrt x)) v : ℝ*)

@[simp] theorem lifted_const (p : ℝ → ℝ) (x : ℝ) : lifted p (x : ℝ*) = p (Real.sqrt x) := by
  change stdPart ((p (Real.sqrt x) : ℝ) : ℝ*) = _
  exact Hyperreal.stdPart_coe _

private def representative (x : ℝ*) := (Hyperreal.ofSeq_surjective x).choose
private theorem representative_spec (x : ℝ*) : Hyperreal.ofSeq (representative x) = x :=
  (Hyperreal.ofSeq_surjective x).choose_spec

/-- Ordinary point sequences representing the hyperreal pair coordinates. -/
private def draw (z : Plane) (n : ℕ) : ℂ := ⟨representative z.re n, representative z.im n⟩

private theorem sqdist_draw (z w : Plane) : Hyperreal.ofSeq (fun n => dist (draw z n) (draw w n) ^ 2) =
    (z-w).norm := by
  simp only [norm_eq_squares, QuadraticAlgebra.re_sub, QuadraticAlgebra.im_sub]
  rw [← representative_spec z.re, ← representative_spec w.re, ← representative_spec z.im, ← representative_spec w.im]
  simp only [sq]
  change Hyperreal.ofSeq _ = Hyperreal.ofSeq (fun n => (representative z.re n - representative w.re n) *
    (representative z.re n - representative w.re n) + (representative z.im n - representative w.im n) * (representative z.im n - representative w.im n))
  congr 1; funext n
  rw [dist_eq_norm, ← sq, Complex.sq_norm, Complex.normSq_apply]; rfl

/-- Bounded real sequences converge along the chosen hyperfilter to their standard part. -/
private theorem tendsto_std {u : ℕ → ℝ} (hu : Bd u) :
    Tendsto u (hyperfilter ℕ : Filter ℕ) (𝓝 (stdPart (Hyperreal.ofSeq u))) := by
  obtain ⟨C, hC⟩ := hu
  have hmem : Set.Icc (-C) C ∈ (hyperfilter ℕ).map u := by
    change ∀ᶠ n : ℕ in (hyperfilter ℕ : Filter ℕ), u n ∈ Set.Icc (-C) C
    exact Filter.Eventually.of_forall fun n => abs_le.mp (hC n)
  obtain ⟨r, _, hr⟩ := isCompact_Icc.ultrafilter_le_nhds' _ hmem
  have htr : Tendsto u (hyperfilter ℕ : Filter ℕ) (𝓝 r) := hr
  rwa [Hyperreal.stdPart_of_tendsto (Hyperreal.tendsto_ofSeq.mpr htr)]

theorem lifted_sq_lim {p : ℝ → ℝ} (hp : ∃ C, ∀ x : ℝ, 0 ≤ x → |p x| ≤ C)
    (u : ℕ → ℝ) (hu : ∀ n, 0 ≤ u n) : Tendsto (fun n => p (u n)) (hyperfilter ℕ : Filter ℕ)
      (𝓝 (lifted p (Hyperreal.ofSeq (fun n => u n ^ 2)))) := by
  change Tendsto _ _ (𝓝 (stdPart (Hyperreal.ofSeq fun n => p (Real.sqrt (u n ^ 2)))))
  simp only [Real.sqrt_sq (hu _)]
  obtain ⟨C, hC⟩ := hp
  exact tendsto_std ⟨C, fun n => hC _ (hu n)⟩

/-- The diagonal bounds every Gram coefficient in absolute value, without measurability. -/
theorem gram_bound {p : ℝ → ℝ} (hp : RadialGram p) : ∃ C, ∀ x : ℝ, 0 ≤ x → |p x| ≤ C := by
  obtain ⟨H, _, _, _, v, hv⟩ := exists_gram_feature (fun x y : ℂ => p (dist x y))
    (fun x y => by rw [dist_comm]) hp
  have hn (z : ℂ) : ‖v z‖ = ‖v 0‖ := by
    have he := hv z z
    have he' := hv 0 0
    simp only [dist_self, real_inner_self_eq_norm_sq] at he he'
    nlinarith [norm_nonneg (v z), norm_nonneg (v 0), he.trans he'.symm]
  refine ⟨‖v 0‖ * ‖v 0‖, ?_⟩; intro r hr
  have he := abs_real_inner_le_norm (v (r : ℂ)) (v 0)
  rw [hv, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr, hn (r : ℂ)] at he
  exact he

/-- Every transferred radial PSD function has real Hilbert features on *all* hyperreal sites. -/
theorem lift_gram {p : ℝ → ℝ} (hp : RadialGram p) :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℝ E) (_ : CompleteSpace E)
      (F : Plane → E) (K : ℝ), (∀ z, ‖F z‖ ≤ K) ∧
      ∀ z w, ⟪F z, F w⟫_ℝ = lifted p (z-w).norm := by
  let K0 (x y : Plane) := lifted p (x-y).norm
  have hsym (x y : Plane) : K0 x y = K0 y x := by
    simp only [K0, norm_eq_squares, QuadraticAlgebra.re_sub, QuadraticAlgebra.im_sub]
    congr 1; ring
  have hlim (z w : Plane) : Tendsto (fun n => p (dist (draw z n) (draw w n))) (hyperfilter ℕ : Filter ℕ) (𝓝 (K0 z w)) := by
    simpa only [sqdist_draw, K0] using lifted_sq_lim (gram_bound hp) (fun n => dist (draw z n) (draw w n)) (fun _ => dist_nonneg)
  have hpos (m : ℕ) (x : Fin m → Plane) (a : Fin m → ℝ) :
      0 ≤ ∑ i, ∑ j, a i * a j * K0 (x i) (x j) := by
    apply ge_of_tendsto
      (b := (0:ℝ))
      (tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
        (hlim (x i) (x j)).const_mul (a i * a j))
    exact .of_forall fun n => hp m (fun i => draw (x i) n) a
  obtain ⟨E, _, _, _, F, hF⟩ := exists_gram_feature K0 hsym hpos
  refine ⟨E, inferInstance, inferInstance, inferInstance, F, ‖F 0‖, ?_, hF⟩
  intro z
  have hd := hF z z; have he := hF 0 0
  simp only [K0, sub_self, real_inner_self_eq_norm_sq] at hd he
  nlinarith [norm_nonneg (F 0), norm_nonneg (F z), hd.trans he.symm]

end Radial
