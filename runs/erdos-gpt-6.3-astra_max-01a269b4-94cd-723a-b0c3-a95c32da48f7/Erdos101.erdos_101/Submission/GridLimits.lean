import Submission.Dynamics

/-!
# Large-scale limits on the rank grid

The square averages will also be used with moving centers and with families of tests.
For a cocycle with bounded increments, the deviation from its mean linear map is
sublinear, uniformly over growing squares.
-/

/- Interfaces for the normalized rank fields. -/
namespace Four
noncomputable section
open Finset Filter Topology MeasureTheory

def up (z : Z) : P := (z.1, z.2)
@[simp] lemma up_norm (z : Z) : ‖up z‖ = ‖z‖ := by
  simp [up, Prod.norm_def, Int.norm_eq_abs]
@[simp] lemma up_add (z y : Z) : up (z+y) = up z + up y := by ext <;> simp [up]
@[simp] lemma up_sub (z y : Z) : up (z-y) = up z - up y := by ext <;> simp [up]
@[simp] lemma up_zero : up 0 = 0 := by simp [up]

lemma mem_sq {i : Z} {n : ℕ} : i ∈ sq n ↔ ‖i‖ ≤ (n:ℝ) := by
  simp only [sq, mem_Icc, Prod.le_def, Prod.norm_def, max_le_iff, Int.norm_eq_abs, abs_le]
  norm_cast
  tauto

def Huge (H : ℕ → Table → Prop) :=
  Antitone H ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ N : ℕ, ∃ n ≥ N, ∃ T : Table, H N T ∧ T.Big δ n

def Seed (B : ℝ) (T : Table) (S : Finset P) :=
  S ⊆ T.E ∧ ∀ p ∈ S, ∀ q ∈ S, ‖T.cd p - T.cd q‖ ≤ B * ‖T.ab p - T.ab q‖ ∧
    ‖T.ab p - T.ab q‖ ≤ B * ‖T.cd p - T.cd q‖

def SeedLemma := ∀ δ : ℝ, 0 < δ → ∃ B : ℝ, 1 ≤ B ∧ ∀ (n : ℕ) (T : Table),
  T.Big δ n → ∃ S, Seed B T S ∧ (δ/2) * (n:ℝ)^2 ≤ S.card

/-- A finite marked rank pattern with bounded extensions of the second pair of ranks. -/
def Shown (H : Table → Prop) (m : Z → Bool) (u : Z → P) (s : Finset Z) :=
  ∃ T, H T ∧ ∃ (a : Z) (c : P) (p : Z → P), ∀ i ∈ s, m i = true →
    p i ∈ T.E ∧ T.ab (p i) = i+a ∧ up (T.cd (p i)) = u i + c

/-- A marked integer grid, with a bounded displacement field. -/
abbrev Plot := Z → Bool × Z

def frame (B : ℝ) : Set Plot := {g |
  (g 0).2 = 0 ∧ ∀ i j, ‖(g i).2 - (g j).2‖ ≤ B * ‖i-j‖ ∧
    ((g i).1 = true → (g j).1 = true → ‖i-j‖ ≤ B * ‖(g i).2 - (g j).2‖)}

def PlantLemma := ∀ H, Huge H → ∃ B δ : ℝ, 1 ≤ B ∧ 0 < δ ∧ ∀ N : ℕ, ∃ n ≥ N,
    ∃ g ∈ frame B, (∀ s, Shown (H N) (fun i => (g i).1) (fun i => up (g i).2) s) ∧
    δ * ((sq n).card:ℝ) ≤ ((sq n).filter fun i => (g i).1 = true).card

def RLaw (H : ℕ → Table → Prop) :=
  ∃ (X : Type) (_ : TopologicalSpace X) (_ : MeasurableSpace X) (_ : BorelSpace X)
    (_ : CompactSpace X) (_ : T2Space X) (_ : SecondCountableTopology X)
    (A : Act X) (μ : ProbabilityMeasure X) (f : X → Bool) (u : X → Z → P) (B : ℝ),
    Extremal A.Inv μ ∧ Continuous f ∧ 0 < (μ : Measure X).real {x | f x = true} ∧
    (∀ i, Continuous (fun x => u x i)) ∧ (∀ x i j, u (A.shift i x) j = u x (j+i) - u x i) ∧
    1 ≤ B ∧ (∀ x i, ‖u x i‖ ≤ B * ‖i‖) ∧
    ∀ᵐ x ∂(μ : Measure X),
      (∀ i j, f (A.shift i x) = true → f (A.shift j x) = true →
        ‖i-j‖ ≤ B * ‖u x i - u x j‖) ∧
      ∀ (N : ℕ) (s : Finset Z), Shown (H N) (fun i => f (A.shift i x)) (u x) s

def LawLemma := ∀ H, Huge H → RLaw H

namespace Act
variable {X : Type*} [TopologicalSpace X]

/-- Ergodic averages at translates proportional to the scale. -/
def Macro (A : Act X) (f : X → ℝ) (v : ℝ) (x : X) : Prop :=
  ∀ (C : ℕ) (ε : ℝ), 0 < ε → ∀ᶠ n : ℕ in atTop,
    ∀ i ∈ sq (C*n), |A.avg n f (A.shift i x) - v| ≤ ε

end Act

def MacroLemma := ∀ {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] [T2Space X] [SecondCountableTopology X]
    (A : Act X) {μ : ProbabilityMeasure X}, Extremal A.Inv μ →
    ∀ {f : X → ℝ}, Integrable f (μ : Measure X) → Measurable f →
    ∀ᵐ x ∂(μ : Measure X), A.Macro f (∫ y, f y ∂(μ : Measure X)) x

def CocycleLemma := ∀ {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] [T2Space X] [SecondCountableTopology X]
    (A : Act X) {μ : ProbabilityMeasure X}, Extremal A.Inv μ →
    ∀ (u : X → Z → P) (B : ℝ),
    (∀ i, Continuous (fun x => u x i)) → (∀ x i j, u (A.shift i x) j = u x (j+i) - u x i) →
    1 ≤ B → (∀ x i, ‖u x i‖ ≤ B * ‖i‖) →
    ∃ L : P →L[ℝ] P, ∀ᵐ x ∂(μ : Measure X),
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ i ∈ sq n, ‖u x i - L (up i)‖ ≤ ε*n

end
end Four

/- Uniform ergodic averages for squares with centers up to a multiple of their radius. -/

namespace Four
noncomputable section
open MeasureTheory Filter Topology Finset

namespace Act
variable {X : Type*} [TopologicalSpace X] (A : Act X)

/-- Every allowed translate lies in one common square. Its relative volume therefore
controls the cost of estimating an error by the centered average of its absolute value. -/
private theorem avg_shift_error (C n : ℕ) {i : Z} (hi : i ∈ sq (C*n))
    (f g : X → ℝ) (x : X) :
    |A.avg n f (A.shift i x) - A.avg n g (A.shift i x)| ≤
      ((C : ℝ) + 1)^2 * A.avg ((C+1)*n) (fun y ↦ |f y - g y|) x := by
  have hsub : sqAt i n ⊆ sq ((C+1)*n) := by
    intro j hj
    rw [Nat.succ_mul]
    simp only [mem_sqAt, sq, mem_Icc, Prod.le_def, Prod.fst_sub, Prod.snd_sub] at hi hj ⊢
    omega
  have hc : (sq ((C+1)*n)).card ≤ (C+1)^2 * (sq n).card := by
    rw [sq_card, sq_card, ← mul_pow]
    gcongr
    nlinarith
  let e (j : Z) := |f (A.shift j x) - g (A.shift j x)|
  have hs : |∑ j ∈ sq n, (f (A.shift j (A.shift i x)) - g (A.shift j (A.shift i x)))| ≤
      ∑ j ∈ sq ((C+1)*n), e j := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have h := sum_le_sum_of_subset_of_nonneg (f := e) hsub (fun _ _ _ ↦ abs_nonneg _)
    rw [sqAt, sum_map] at h
    simp only [← A.add]
    exact h
  unfold avg
  rw [← sub_div, ← sum_sub_distrib, abs_div, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (sq n).card),
    ← mul_div_assoc, div_le_div_iff₀ (Nat.cast_pos.mpr (sq_card_pos n))
      (Nat.cast_pos.mpr (sq_card_pos ((C+1)*n)))]
  calc
    _ ≤ (∑ j ∈ sq ((C+1)*n), e j) * (((C : ℝ) + 1)^2 * (sq n).card) :=
      mul_le_mul hs (by exact_mod_cast hc) (Nat.cast_nonneg _)
        (sum_nonneg fun _ _ ↦ abs_nonneg _)
    _ = _ := by unfold e; ring

/-- The boundary estimate still applies if the input point varies with the radius. -/
private theorem avg_smooth_along (K : ℕ) {g : X → ℝ} {B : ℝ} (hg : ∀ y, |g y| ≤ B)
    (y : ℕ → X) :
    Tendsto (fun n ↦ A.avg n (A.avg K g) (y n) - A.avg n g (y n)) atTop (𝓝 0) := by
  have ht (j : Z) : Tendsto (fun n ↦ A.avg n (g ∘ A.shift j) (y n) - A.avg n g (y n))
      atTop (𝓝 0) := by
    simpa only [avg, Function.comp_apply, A.add] using
      sq_shift_tendsto j (g := fun n i ↦ g (A.shift i (y n))) (fun _ _ ↦ hg _)
  have hs := (tendsto_finsetSum (sq K) (a := fun _ ↦ (0 : ℝ))
    (f := fun j n ↦ A.avg n (g ∘ A.shift j) (y n) - A.avg n g (y n))
    (fun j _ ↦ ht j)).div_const ((sq K).card : ℝ)
  rw [sum_const_zero, zero_div] at hs
  refine hs.congr' (Eventually.of_forall fun n ↦ ?_)
  rw [sum_sub_distrib, sub_div, sum_const, nsmul_eq_mul,
    mul_div_cancel_left₀ _ (Nat.cast_pos.mpr (sq_card_pos K)).ne']
  simp only [avg, Function.comp_apply, ← sum_div]
  rw [sum_comm, div_right_comm]

/-- Apply smoothing along a sequence of shifts maximizing the discrepancy. -/
private theorem avg_smooth_uniform (C K : ℕ) {g : X → ℝ} {B : ℝ} (hg : ∀ y, |g y| ≤ B)
    (x : X) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ i ∈ sq (C*n),
      |A.avg n g (A.shift i x) - A.avg n (A.avg K g) (A.shift i x)| ≤ ε := by
  let D (n : ℕ) (i : Z) := |A.avg n g (A.shift i x) - A.avg n (A.avg K g) (A.shift i x)|
  choose a _ ha using fun n ↦ exists_max_image (sq (C*n)) (D n) (card_pos.mp (sq_card_pos _))
  have ht := A.avg_smooth_along K hg (fun n ↦ A.shift (a n) x)
  filter_upwards [Metric.tendsto_nhds.mp ht ε hε] with n hn i hi
  rw [Real.dist_eq, sub_zero, abs_sub_comm] at hn
  exact (ha n i hi).trans hn.le

variable [MeasurableSpace X] [BorelSpace X] [CompactSpace X] [T2Space X]
  [SecondCountableTopology X]

/-- A small `L¹` error gives small errors on all the shifted squares simultaneously. -/
private theorem ae_shift_close {μ : ProbabilityMeasure X} (he : Extremal A.Inv μ)
    {f g : X → ℝ} (hf : Integrable f (μ : Measure X)) (hmf : Measurable f)
    (hg : Integrable g (μ : Measure X)) (hmg : Measurable g) (C : ℕ) {ε : ℝ}
    (hε : (∫ y, |f y - g y| ∂(μ : Measure X)) < ε / ((C : ℝ) + 1)^2) :
    ∀ᵐ x ∂(μ : Measure X), ∀ᶠ n : ℕ in atTop, ∀ i ∈ sq (C*n),
      |A.avg n f (A.shift i x) - A.avg n g (A.shift i x)| ≤ ε := by
  have ht : Tendsto (fun n : ℕ ↦ (C+1)*n) atTop atTop :=
    tendsto_atTop_mono (f := fun n : ℕ ↦ n)
      (fun n ↦ Nat.le_mul_of_pos_left n (Nat.succ_pos C)) tendsto_id
  filter_upwards [A.avg_ae he (hf.sub hg).abs (hmf.sub hmg).abs] with x hx
  filter_upwards [(hx.comp ht).eventually_lt_const hε] with n hn i hi
  exact (A.avg_shift_error C n hi f g x).trans
    ((lt_div_iff₀' (show 0 < ((C : ℝ) + 1)^2 by positivity)).mp hn).le

/-- First approximate the test by a bounded one, then smooth the bounded test
at a fixed scale where its averages are already close in `L¹` to its mean. -/
private theorem ae_macro_eps {μ : ProbabilityMeasure X} (he : Extremal A.Inv μ)
    {f : X → ℝ} (hf : Integrable f (μ : Measure X)) (hmf : Measurable f)
    (C : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ x ∂(μ : Measure X), ∀ᶠ n : ℕ in atTop, ∀ i ∈ sq (C*n),
      |A.avg n f (A.shift i x) - ∫ y, f y ∂(μ : Measure X)| ≤ ε := by
  have hδ : 0 < ε / 4 / ((C : ℝ) + 1)^2 := by positivity
  obtain ⟨g, hfg, hg⟩ := hf.exists_boundedContinuous_integral_sub_le (half_pos hδ)
  simp only [Real.norm_eq_abs] at hfg
  have hfg' := hfg.trans_lt (half_lt_self hδ)
  have hmg : Measurable g := g.continuous.measurable
  have hB (y : X) : |g y| ≤ ‖g‖ := by
    simpa only [Real.norm_eq_abs] using g.norm_coe_le_norm y
  let d := ∫ y, g y ∂(μ : Measure X)
  have hd : |d - ∫ y, f y ∂(μ : Measure X)| ≤ ε / 4 := by
    unfold d
    rw [abs_sub_comm, ← integral_sub hf hg]
    refine abs_integral_le_integral_abs.trans (hfg'.le.trans (div_le_self (by positivity) ?_))
    exact one_le_pow₀ (le_add_of_nonneg_left (Nat.cast_nonneg _))
  obtain ⟨K, hK⟩ := ((A.avg_L1 he hg).eventually_lt_const hδ).exists
  have h₁ := A.ae_shift_close he hf hmf hg hmg C hfg'
  have h₂ := A.ae_shift_close he (A.integrable_avg K he.1 hg) (A.measurable_avg K hmg)
    (integrable_const d) measurable_const C hK
  filter_upwards [h₁, h₂] with x hx hy
  filter_upwards [hx, hy, A.avg_smooth_uniform C K hB x (show 0 < ε / 4 by positivity)]
    with n h₁' h₂' h₃ i hi
  have hconst : A.avg n (fun _ ↦ d) (A.shift i x) = d := by
    rw [avg, sum_const, nsmul_eq_mul]
    exact mul_div_cancel_left₀ _ (Nat.cast_pos.mpr (sq_card_pos n)).ne'
  have h₂'' := h₂' i hi
  rw [hconst] at h₂''
  calc
    _ ≤ ε / 4 + (ε / 4 + (ε / 4 + ε / 4)) := by
      refine (abs_sub_le _ (A.avg n g (A.shift i x)) _).trans (add_le_add (h₁' i hi) ?_)
      refine (abs_sub_le _ (A.avg n (A.avg K g) (A.shift i x)) _).trans
        (add_le_add (h₃ i hi) ?_)
      exact (abs_sub_le _ d _).trans (add_le_add h₂'' hd)
    _ = ε := by ring

end Act

/-- Almost surely the convergence is uniform over all centers at bounded relative distance. -/
theorem macroLemma : MacroLemma := by
  intro X _ _ _ _ _ _ A μ he f hf hm
  unfold Act.Macro
  refine ae_all_iff.mpr fun C ↦ ?_
  have h := ae_all_iff.mpr fun k : ℕ ↦
    A.ae_macro_eps he hf hm C (show 0 < (1 : ℝ) / (k + 1) by positivity)
  filter_upwards [h] with x hx ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  filter_upwards [hx k] with n hn i hi
  exact (hn i hi).trans hk.le

end
end Four

/- Simultaneous convergence of translated square averages for families of tests. -/

namespace Four.Act
noncomputable section
open MeasureTheory Filter Finset

variable {X : Type} [TopologicalSpace X]

private theorem avg_sub_le_of_bound (A : Act X) (n : ℕ) (x : X)
    {f h g : X → ℝ} {b : ℝ} (hb : ∀ y, |f y - h y| ≤ b * g y) :
    |A.avg n f x - A.avg n h x| ≤ b * A.avg n g x := by
  unfold avg
  rw [← sub_div, ← sum_sub_distrib, abs_div,
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (sq n).card), ← mul_div_assoc, mul_sum]
  exact div_le_div_of_nonneg_right
    ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun _ _ ↦ hb _)) (Nat.cast_nonneg _)

variable [MeasurableSpace X] [BorelSpace X] [CompactSpace X] [T2Space X]
  [SecondCountableTopology X]

/-- A single full-measure set works for every test in a family whose dependence
on the continuous parameter is Lipschitz with an integrable bound. -/
theorem macro_family (A : Act X) {μ : ProbabilityMeasure X} (he : Extremal A.Inv μ)
    {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [SecondCountableTopology Y]
    (F : C(Y, ℝ) → X → ℝ) (g : X → ℝ) (hg : Integrable g (μ : Measure X)) (hm : Measurable g)
    (hf : ∀ f, Integrable (F f) (μ : Measure X)) (hmf : ∀ f, Measurable (F f))
    (hl : ∀ f h x, |F f x - F h x| ≤ ‖f-h‖ * g x) :
    ∀ᵐ x ∂(μ : Measure X), ∀ f, A.Macro (F f) (∫ y, F f y ∂(μ : Measure X)) x := by
  obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq C(Y, ℝ)
  have hseq := ae_all_iff.mpr fun k : ℕ ↦ macroLemma A he (hf (u k)) (hmf (u k))
  filter_upwards [macroLemma A he hg hm, hseq] with x hx hxu f C ε hε
  -- The same bound controls the mean of g and eventually all its translated averages.
  let m := ∫ y, g y ∂(μ : Measure X)
  have hpos : 0 < |m| + 1 := by positivity
  have hthird : 0 < ε / 3 := by positivity
  obtain ⟨k, hk⟩ := hu.exists_dist_lt f (div_pos hthird hpos)
  rw [dist_eq_norm] at hk
  have hmul {b : ℝ} (hb : b ≤ |m| + 1) : ‖f - u k‖ * b ≤ ε / 3 :=
    (mul_le_mul_of_nonneg_left hb (norm_nonneg _)).trans ((lt_div_iff₀ hpos).mp hk).le
  have hmean : |(∫ y, F (u k) y ∂(μ : Measure X)) - ∫ y, F f y ∂(μ : Measure X)| ≤ ε / 3 := by
    rw [abs_sub_comm, ← integral_sub (hf f) (hf (u k))]
    refine abs_integral_le_integral_abs.trans ?_
    refine (integral_mono ((hf f).sub (hf (u k))).abs (hg.const_mul _) (hl f (u k))).trans ?_
    rw [integral_const_mul]
    exact hmul ((le_abs_self m).trans (le_add_of_nonneg_right zero_le_one))
  filter_upwards [hx C 1 zero_lt_one, hxu k C _ hthird] with n hn hnk i hi
  have havg : A.avg n g (A.shift i x) ≤ |m| + 1 :=
    (sub_le_iff_le_add'.mp (abs_sub_le_iff.mp (hn i hi)).1).trans
      (add_le_add_left (le_abs_self m) 1)
  calc
    _ ≤ ε / 3 + (ε / 3 + ε / 3) := by
      refine (abs_sub_le _ (A.avg n (F (u k)) (A.shift i x)) _).trans (add_le_add ?_ ?_)
      · exact (A.avg_sub_le_of_bound n _ (hl f (u k))).trans (hmul havg)
      · exact (abs_sub_le _ (∫ y, F (u k) y ∂(μ : Measure X)) _).trans
          (add_le_add (hnk i hi) hmean)
    _ = ε := by ring

/-- Almost every point is generic for all continuous real-valued tests at once. -/
theorem macro_continuous (A : Act X) {μ : ProbabilityMeasure X} (he : Extremal A.Inv μ) :
    ∀ᵐ x ∂(μ : Measure X), ∀ f : C(X, ℝ), A.Macro f (∫ y, f y ∂(μ : Measure X)) x := by
  refine A.macro_family (Y := X) he (fun f x ↦ f x) (fun _ ↦ 1) (integrable_const _)
    measurable_const (fun f ↦ ?_) (fun f ↦ f.continuous.measurable) (fun f h x ↦ ?_)
  · exact f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  · simpa only [ContinuousMap.sub_apply, Real.norm_eq_abs, mul_one] using
      (f - h).norm_coe_le_norm x

end
end Four.Act

/- # Sublinear deviation for lattice cocycles

Average the values of a cocycle over a small square around each site. The increments
of this smoothed field are averages of the original unit increments, so `MacroLemma`
controls them uniformly on a larger square. We work one output coordinate at a time.
-/

namespace Four
noncomputable section
open Finset Filter MeasureTheory

/-- Telescope unit steps on either side of the origin. -/
private lemma axis_bound {n : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) (w : ℤ → ℝ)
    (hw : ∀ k : ℤ, -(n : ℤ) ≤ k → k ≤ n → |w (k + 1) - w k| ≤ δ)
    (i : ℤ) (hl : -(n : ℤ) ≤ i) (hr : i ≤ n) : |w i - w 0| ≤ δ * n := by
  have bound (a b : ℤ) (ha : -(n : ℤ) ≤ a) (hb : b ≤ n) (hab : a ≤ b)
      (hd : b - a ≤ n) : |w b - w a| ≤ δ * n := by
    refine le_trans (b := δ * ((b - a : ℤ) : ℝ)) ?_
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hd) hδ)
    clear hd
    induction b, hab using Int.leInduction with
    | base => simp
    | succ k hk ih =>
      have hk' : k ≤ (n : ℤ) := by omega
      refine (abs_sub_le _ (w k) _).trans ((add_le_add (hw k (ha.trans hk) hk')
        (ih hk')).trans_eq ?_)
      push_cast
      ring
  rcases le_total 0 i with hi | hi
  · exact bound 0 i (by omega) hr hi (by omega)
  · rw [abs_sub_comm]
    exact bound i 0 hl (by omega) hi (by omega)

/-- Reach any site of a square by two axis segments staying in the square. -/
private lemma box_bound {n : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) (w : Z → ℝ)
    (h : ∀ i ∈ sq n, |w (i + (1, 0)) - w i| ≤ δ)
    (v : ∀ i ∈ sq n, |w (i + (0, 1)) - w i| ≤ δ)
    (i : Z) (hi : i ∈ sq n) : |w i - w 0| ≤ δ * n + δ * n := by
  rcases i with ⟨a, b⟩
  simp only [sq, mem_Icc, Prod.le_def] at hi
  refine (abs_sub_le _ (w (a, 0)) _).trans (add_le_add ?_ ?_)
  · refine axis_bound hδ (fun k => w (a, k)) ?_ b hi.1.2 hi.2.2
    intro k hl hr
    have hk : (a, k) ∈ sq n := by
      simp only [sq, mem_Icc, Prod.le_def]
      exact ⟨⟨hi.1.1, hl⟩, hi.2.1, hr⟩
    simpa only [Prod.mk_add_mk, add_zero] using v (a, k) hk
  · refine axis_bound hδ (fun k => w (k, 0)) ?_ a hi.1.1 hi.2.1
    intro k hl hr
    have hk : (k, (0 : ℤ)) ∈ sq n := by
      simp only [sq, mem_Icc, Prod.le_def]
      omega
    simpa only [Prod.mk_add_mk, add_zero] using h (k, 0) hk

section Smoothing
variable {X : Type} [TopologicalSpace X] {A : Act X} {v : X → Z → ℝ}

/-- Smoothing in the base point averages the translates of the field, each
recentered to be zero at the origin. Each of the two endpoints moves by at most `m`. -/
private lemma cocycle_avg_close
    (hc : ∀ x i j, v (A.shift i x) j = v x (j + i) - v x i)
    {B : ℝ} (hB : 0 ≤ B) (hv : ∀ x i, |v x i| ≤ B * ‖i‖) (x : X) (m : ℕ) (i : Z) :
    |A.avg m (fun y => v y i) x - v x i| ≤ B * m + B * m := by
  have hp : (0 : ℝ) < (sq m).card := by exact_mod_cast sq_card_pos m
  have he : A.avg m (fun y => v y i) x - v x i =
      (∑ k ∈ sq m, (v (A.shift k x) i - v x i)) / (sq m).card := by
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, sub_div, mul_div_cancel_left₀ _ hp.ne']
    rfl
  rw [he, abs_div, abs_of_pos hp, div_le_iff₀ hp, mul_comm (_ + _), ← nsmul_eq_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_card_nsmul _ _ _ ?_)
  intro k hk
  have e : v (A.shift k x) i - v x i = v (A.shift i x) k - v x k := by
    rw [hc, hc, add_comm i k]
    ring
  rw [e]
  have h (y : X) : |v y k| ≤ B * m :=
    (hv y k).trans (mul_le_mul_of_nonneg_left (mem_sq.mp hk) hB)
  exact (abs_sub _ _).trans (add_le_add (h _) (h _))

/-- The increment of the smoothed field is the shifted average of the increment. -/
private lemma cocycle_avg_sub
    (hc : ∀ x i j, v (A.shift i x) j = v x (j + i) - v x i)
    (x : X) (m : ℕ) (i j : Z) :
    A.avg m (fun y => v y (i + j)) x - A.avg m (fun y => v y i) x =
      A.avg m (fun y => v y j) (A.shift i x) := by
  unfold Act.avg
  rw [← sub_div, ← sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  rw [← A.add, add_comm k i, A.add, add_comm i j]
  exact (hc (A.shift k x) i j).symm

private lemma cocycle_box_estimate
    (hc : ∀ x i j, v (A.shift i x) j = v x (j + i) - v x i)
    {B : ℝ} (hB : 0 ≤ B) (hv : ∀ x i, |v x i| ≤ B * ‖i‖)
    (x : X) (L : P →L[ℝ] ℝ) {m n : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ i ∈ sq n, |A.avg m (fun y => v y (1, 0)) (A.shift i x) - L (up (1, 0))| ≤ δ)
    (d : ∀ i ∈ sq n, |A.avg m (fun y => v y (0, 1)) (A.shift i x) - L (up (0, 1))| ≤ δ)
    (i : Z) (hi : i ∈ sq n) :
    |v x i - L (up i)| ≤ (B * m + B * m) + (δ * n + δ * n) := by
  let w (k : Z) := A.avg m (fun y => v y k) x - L (up k)
  have step (k j : Z) : w (k + j) - w k =
      A.avg m (fun y => v y j) (A.shift k x) - L (up j) := by
    dsimp only [w]
    rw [up_add, map_add, ← cocycle_avg_sub hc]
    ring
  have hw := box_bound hδ w (fun k hk => by rw [step]; exact h k hk)
    (fun k hk => by rw [step]; exact d k hk) i hi
  have hzero (y : X) : v y 0 = 0 := by simpa using hv y 0
  have hw0 : w 0 = 0 := by simp [w, Act.avg, hzero]
  rw [hw0, sub_zero] at hw
  refine (abs_sub_le _ (A.avg m (fun y => v y i) x) _).trans (add_le_add ?_ hw)
  rw [abs_sub_comm]
  exact cocycle_avg_close hc hB hv x m i

end Smoothing

/-- At radius `n`, use smoothing radius `n / C`. Eventually the larger box for
`Macro` covers the whole target square, and the smoothing error is small. -/
private lemma smoothing_scale {B δ : ℝ} (hB : 0 ≤ B) (hδ : 0 < δ) :
    ∃ C : ℕ, Tendsto (fun n : ℕ => n / C) atTop atTop ∧
      ∀ᶠ n : ℕ in atTop, n ≤ (C + 1) * (n / C) ∧ B * ↑(n / C) ≤ δ * n := by
  obtain ⟨C, hC⟩ := exists_nat_gt (B / δ)
  have hCpos : 0 < C := by exact_mod_cast (div_nonneg hB hδ.le).trans_lt hC
  have ht : Tendsto (fun n : ℕ => n / C) atTop atTop := le_of_eq (map_div_atTop_eq_nat C hCpos)
  refine ⟨C, ht, ?_⟩
  filter_upwards [ht.eventually (eventually_ge_atTop C)] with n hn
  constructor
  · have h := Nat.lt_mul_div_succ n hCpos
    rw [Nat.mul_add, Nat.mul_one] at h
    rw [Nat.add_mul, Nat.one_mul]
    exact h.le.trans (add_le_add le_rfl hn)
  · have h := (div_lt_iff₀ hδ).mp hC
    rw [mul_comm] at h
    have hmn : (C : ℝ) * ↑(n / C) ≤ n := by
      rw [mul_comm]
      exact_mod_cast Nat.div_mul_le_self n C
    refine (mul_le_mul_of_nonneg_right h.le (Nat.cast_nonneg _)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hmn hδ.le

private lemma scalar_cocycle (hm : MacroLemma)
    {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] [T2Space X] [SecondCountableTopology X]
    (A : Act X) {μ : ProbabilityMeasure X} (he : Extremal A.Inv μ)
    (v : X → Z → ℝ) (hcont : ∀ i, Continuous (fun x => v x i))
    (hc : ∀ x i j, v (A.shift i x) j = v x (j + i) - v x i)
    {B : ℝ} (hB : 0 ≤ B) (hv : ∀ x i, |v x i| ≤ B * ‖i‖) :
    ∃ L : P →L[ℝ] ℝ, ∀ᵐ x ∂(μ : Measure X),
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ i ∈ sq n, |v x i - L (up i)| ≤ ε * n := by
  let b (j : Z) := ∫ y, v y j ∂(μ : Measure X)
  let L : P →L[ℝ] ℝ := b (1, 0) • ContinuousLinearMap.fst ℝ ℝ ℝ +
    b (0, 1) • ContinuousLinearMap.snd ℝ ℝ ℝ
  have hav (j : Z) : ∀ᵐ x ∂(μ : Measure X), A.Macro (fun y => v y j) (b j) x :=
    hm A he ((hcont j).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (hcont j).measurable
  refine ⟨L, ?_⟩
  filter_upwards [hav (1, 0), hav (0, 1)] with x hx hy ε hε
  have h₁ : L (up (1, 0)) = b (1, 0) := by simp [L, up]
  have h₂ : L (up (0, 1)) = b (0, 1) := by simp [L, up]
  rw [← h₁] at hx
  rw [← h₂] at hy
  have hδ : 0 < ε / 4 := by positivity
  obtain ⟨C, ht, hs⟩ := smoothing_scale hB hδ
  filter_upwards [hs, ht.eventually (hx (C + 1) _ hδ), ht.eventually (hy (C + 1) _ hδ)] with
    n hn hx' hy' i hi
  have hsub : sq n ⊆ sq ((C + 1) * (n / C)) := fun k hk =>
    mem_sq.mpr ((mem_sq.mp hk).trans (by exact_mod_cast hn.1))
  refine (cocycle_box_estimate hc hB hv x L (m := n / C) hδ.le
    (fun k hk => hx' k (hsub hk)) (fun k hk => hy' k (hsub hk)) i hi).trans ?_
  linarith only [hn.2]

/-- A continuous lattice cocycle of uniformly linear growth is almost surely
sublinear on squares after subtracting the linear map of its mean unit increments. -/
theorem cocycleLemma (hm : MacroLemma) : CocycleLemma := by
  intro X _ _ _ _ _ _ A μ he u B hu hc hB hv
  have hB' : 0 ≤ B := zero_le_one.trans hB
  simp only [Prod.norm_def, Real.norm_eq_abs, max_le_iff] at hv
  obtain ⟨L₁, h₁⟩ := scalar_cocycle hm A he (fun x i => (u x i).1)
    (fun i => (hu i).fst) (fun x i j => congrArg Prod.fst (hc x i j)) hB' (fun x i => (hv x i).1)
  obtain ⟨L₂, h₂⟩ := scalar_cocycle hm A he (fun x i => (u x i).2)
    (fun i => (hu i).snd) (fun x i j => congrArg Prod.snd (hc x i j)) hB' (fun x i => (hv x i).2)
  refine ⟨L₁.prod L₂, ?_⟩
  filter_upwards [h₁, h₂] with x hx hy ε hε
  filter_upwards [hx ε hε, hy ε hε] with n hn hn' i hi
  simp only [Prod.norm_def, Real.norm_eq_abs, max_le_iff]
  exact ⟨hn i hi, hn' i hi⟩

end
end Four
