import Submission.Sampling
import Submission.Optimizer

/-!
# The intensity of lines

The palette is the finite measure on hues (slot, velocity, labels) defined by the
expected tent reading. In a typical scene, scaling the intercept by `1/n` and giving
each wire mass `1/n` produces the product of the palette and Lebesgue measure in the
limit. The proof averages local readings along the wires.
-/

/- Large scale line statistics. -/
namespace Four
noncomputable section
open Filter Topology MeasureTheory Finset

namespace Scene
variable {g : ℝ}

/-- Characterization of the finite measure of directions with stationary labels. -/
def Colors (μ : Law g) (ν : Measure Hue) :=
  ∀ f : Hue → ℝ, Continuous f →
    (∫ s, f s ∂ν) = ∫ x, read f x ∂(μ : Measure (Scene g))

/-- The actual cost, not just a truncation. -/
def fee : Scene g → ℝ := read (fun _ => 1)

def Typical (μ : Law g) (x : Scene g) := x.Fine ∧
  (∀ f : C(Scene g, ℝ), (act g).Macro f (∫ y, f y ∂(μ : Measure (Scene g))) x) ∧
  (∀ f : Hue → ℝ, Continuous f →
    (act g).Macro (read f) (∫ y, read f y ∂(μ : Measure (Scene g))) x)

def Slow (x : Scene g) := ∀ A : ℕ, ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ n : ℕ in atTop,
  ((x.win (A*(n:ℝ))).card : ℝ) ≤ C*n

def dataAt (n : ℕ) (l : Wire) : Hue × ℝ := (l.hue, l.b/n)

def LawOfLines (ν : Measure Hue) (x : Scene g) :=
  ∀ (A : ℕ) (f : Hue × ℝ → ℝ), Continuous f → (∀ s b, (A:ℝ) ≤ |b| → f (s,b) = 0) →
  Tendsto (fun n : ℕ => (∑ l ∈ x.win (A*(n:ℝ)), f (dataAt n l)) / (n:ℝ)) atTop
    (𝓝 (∫ s, ∫ b, f (s,b) ∂volume ∂ν))
end Scene

/-- Evaluation of a test on one line. -/
def transit (F : P → C(Hue, ℝ)) (s : Hue) (b : ℝ) :=
  ∫ t : ℝ, F (t, b + t*s.v) s

def TransitLemma := ∀ (F : P → C(Hue, ℝ)), Continuous F → ∀ A : ℕ,
  (∀ y, (A:ℝ) ≤ ‖y‖ → F y = 0) → ∀ B : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
  ∀ l : Wire, |l.b| ≤ B*(n:ℝ) →
  |(∑ i ∈ sq (A*n), tent (l.off (up i)) * F (atScale n i) l.hue) / (n:ℝ) -
    transit F l.hue (l.b/n)| ≤ ε

/-- Comparison before passing to any limit of line labels. -/
def RideLemma := ∀ {g : ℝ} (x : ℕ → Scene g), (∀ n, (x n).Fine) →
  ∀ (F : P → C(Hue, ℝ)), Continuous F → ∀ A : ℕ,
  (∀ y, (A:ℝ) ≤ ‖y‖ → F y = 0) → ∀ B : ℕ, 2*A+1 ≤ B →
  (∃ C : ℝ, ∀ᶠ n : ℕ in atTop, (((x n).win (B*(n:ℝ))).card : ℝ) ≤ C*n) →
  Tendsto (fun n : ℕ =>
      (∑ i ∈ sq (A*n), Scene.read (F (atScale n i)) ((Scene.act g).shift i (x n))) / (n:ℝ)^2 -
      (∑ l ∈ (x n).win (B*(n:ℝ)), transit F l.hue (l.b/n)) / (n:ℝ)) atTop (𝓝 0)

end
end Four

/- Lattice sums of tent weights along a wire, with continuous tests. -/
namespace Four
noncomputable section
open Filter Topology MeasureTheory Finset

private def latticeAvg (A n : ℕ) (f : ℤ → ℝ) : ℝ :=
  (∑ i ∈ Icc (-((A*n : ℕ) : ℤ)) ((A*n : ℕ) : ℤ), f i) / (n : ℝ)

/-- Uniform per-column errors are summed over at most `(2*A+1)*n` columns. -/
private lemma latticeAvg_sub_le {A n : ℕ} (hn : 0 < n) {η : ℝ} (hη : 0 ≤ η)
    {f g : ℤ → ℝ} (h : ∀ i, |f i - g i| ≤ η) :
    |latticeAvg A n f - latticeAvg A n g| ≤ (2 * (A:ℝ) + 1) * η := by
  have hc : ((Icc (-((A*n : ℕ) : ℤ)) ((A*n : ℕ) : ℤ)).card : ℝ) ≤
      (2 * (A:ℝ) + 1) * n := by
    rw [Int.card_Icc]
    norm_cast
    rw [add_mul, one_mul, mul_assoc]
    omega
  unfold latticeAvg
  rw [← sub_div, abs_div, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n), div_le_iff₀ (by positivity),
    ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => h i).trans ?_)
  rw [sum_const, nsmul_eq_mul, mul_right_comm (2 * (A:ℝ) + 1)]
  exact mul_le_mul_of_nonneg_right hc hη

/-- The column weights have mass one when the line passes through the vertical
interval. Otherwise the test on the line vanishes, so missing mass is harmless. -/
private lemma tent_column {F : P → C(Hue, ℝ)} {A n : ℕ}
    (hs : ∀ y, (A:ℝ) ≤ ‖y‖ → F y = 0) (hn : 0 < n) {η : ℝ} (hη : 0 ≤ η)
    (hosc : ∀ p q, dist p q ≤ 1 / (n:ℝ) → ‖F p - F q‖ ≤ η)
    (s : Hue) (i : ℤ) (u : ℝ) :
    |(∑ j ∈ Icc (-((A*n : ℕ) : ℤ)) ((A*n : ℕ) : ℤ),
      tent (u - j) * F (i / (n:ℝ), j / (n:ℝ)) s) - F (i / (n:ℝ), u / n) s| ≤ η := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hmass : (∑ j ∈ Icc (-((A*n : ℕ) : ℤ)) ((A*n : ℕ) : ℤ), tent (u - j)) *
      F (i / (n:ℝ), u / n) s = F (i / (n:ℝ), u / n) s := by
    rcases le_total |u| ((A*n : ℕ) : ℝ) with hu | hu
    · rw [tent_sum_Icc hu, one_mul]
    have hy : (A:ℝ) ≤ ‖(i / (n:ℝ), u / n)‖ := by
      rw [Prod.norm_def]
      refine le_max_of_le_right ?_
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hn', le_div_iff₀ hn']
      rwa [Nat.cast_mul] at hu
    simp [hs _ hy]
  calc
    _ = |∑ j ∈ Icc (-((A*n : ℕ) : ℤ)) ((A*n : ℕ) : ℤ),
        tent (u - j) * (F (i / (n:ℝ), j / (n:ℝ)) s - F (i / (n:ℝ), u / n) s)| := by
      simp only [mul_sub, sum_sub_distrib, ← sum_mul, hmass]
    _ ≤ ∑ j ∈ Icc (-((A*n : ℕ) : ℤ)) ((A*n : ℕ) : ℤ), tent (u - j) * η := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
      by_cases hj : |u - j| < 1
      · rw [abs_mul, abs_of_nonneg (tent_nn _)]
        refine mul_le_mul_of_nonneg_left ?_ (tent_nn _)
        rw [← Real.norm_eq_abs, ← ContinuousMap.sub_apply]
        refine (ContinuousMap.norm_coe_le_norm _ s).trans (hosc _ _ ?_)
        rw [Prod.dist_eq, dist_self, Real.dist_eq, ← sub_div, abs_div, abs_of_pos hn',
          abs_sub_comm]
        exact max_le (by positivity) (div_le_div_of_nonneg_right hj.le hn'.le)
      · simp [tent_eq_zero (not_lt.mp hj)]
    _ ≤ η := by
      rw [← sum_mul]
      exact mul_le_of_le_one_left hη (tent_sum_le _ _)

/-- Replace each vertical sum by evaluation on the line. The oscillation bound
is in the continuous-map norm, so no choice of hue affects the threshold. -/
private lemma tent_lattice_error {F : P → C(Hue, ℝ)} (hF : Continuous F) {A : ℕ}
    (hs : ∀ y, (A:ℝ) ≤ ‖y‖ → F y = 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ l : Wire,
      |(∑ i ∈ sq (A*n), tent (l.off (up i)) * F (atScale n i) l.hue) / (n:ℝ) -
        latticeAvg A n (fun i => F (i / (n:ℝ), l.b/n + i / (n:ℝ) * l.v) l.hue)| ≤ ε := by
  have hcompact : HasCompactSupport F := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : P) A) ?_
    intro y hy
    exact mem_closedBall_zero_iff.mpr (le_of_not_ge fun h => hy (hs y h))
  let η := ε / (2 * (A:ℝ) + 1)
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨δ, hδ, hcont⟩ := Metric.uniformContinuous_iff.mp
    (hcompact.uniformContinuous_of_continuous hF) η hη
  filter_upwards [eventually_gt_atTop 0,
    tendsto_one_div_atTop_nhds_zero_nat.eventually (gt_mem_nhds hδ)] with n hn hsmall l
  have hosc : ∀ p q, dist p q ≤ 1 / (n:ℝ) → ‖F p - F q‖ ≤ η := by
    intro p q hpq
    rw [← dist_eq_norm]
    exact (hcont (hpq.trans_lt hsmall)).le
  have scaled (i j : ℤ) : atScale n (i,j) = (i / (n:ℝ), j / (n:ℝ)) := by
    ext <;> simp [atScale, up, div_eq_inv_mul]
  simp only [sq, Icc_prod_def, sum_product, Wire.off, up, scaled]
  refine (latticeAvg_sub_le (A := A) hn hη.le ?_).trans_eq (mul_div_cancel₀ _ (by positivity))
  intro i
  simpa only [add_div, div_mul_eq_mul_div] using
    tent_column hs hn hη.le hosc l.hue i (l.b + i * l.v)

/-- One-dimensional Riemann sums converge uniformly for a jointly continuous
family with compact parameter set and common bounded support. For parameters
near `p`, compare both the sums and their limits with those at `p`. -/
private lemma compact_riemann {K : Type} [TopologicalSpace K] {S : Set K}
    (hS : IsCompact S) (H : K → ℝ → ℝ) (hH : Continuous fun z : K × ℝ => H z.1 z.2)
    (A : ℕ) (hs : ∀ p t, (A:ℝ) ≤ |t| → H p t = 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ p ∈ S,
      |latticeAvg A n (fun i => H p (i / (n:ℝ))) - ∫ t, H p t| ≤ ε := by
  let R (n : ℕ) (p : K) := latticeAvg A n (fun i => H p (i / (n:ℝ)))
  have hc (p : K) : Continuous (H p) := hH.comp (continuous_const.prodMk continuous_id)
  have hR (p : K) : Tendsto (fun n => R n p) atTop (𝓝 (∫ t, H p t)) :=
    riemann1 (hc p) A (hs p)
  let η := (ε / 3) / (2 * (A:ℝ) + 1)
  have hη : 0 < η := by unfold η; positivity
  have hnear (p : K) : ∀ᶠ q in 𝓝 p, ∀ t, |H q t - H p t| ≤ η := by
    have hloc : ∀ᶠ q in 𝓝 p, ∀ t ∈ Set.Icc (-(A:ℝ)) A, |H q t - H p t| < η := by
      refine isCompact_Icc.eventually_forall_of_forall_eventually ?_
      intro t _
      have hdiff : Continuous fun z : K × ℝ => |H z.1 z.2 - H p z.2| :=
        (hH.sub ((hc p).comp continuous_snd)).abs
      exact (hdiff.tendsto (p,t)).eventually (gt_mem_nhds (by simpa using hη))
    filter_upwards [hloc] with q hq t
    rcases le_total |t| (A:ℝ) with ht | ht
    · exact (hq t (abs_le.mp ht)).le
    · simpa only [hs q t ht, hs p t ht, sub_self, abs_zero] using hη.le
  suffices h : ∀ᶠ z : ℕ × K in atTop ×ˢ 𝓝ˢ S, |R z.1 z.2 - ∫ t, H z.2 t| ≤ ε from
    h.curry.mono fun _ hn => hn.self_of_nhdsSet
  simp only [hS.prod_nhdsSet_eq_biSup, eventually_iSup]
  intro p _
  filter_upwards [(eventually_gt_atTop 0).prod_inl (𝓝 p),
    (Metric.tendsto_nhds.mp (hR p) (ε / 3) (by positivity)).prod_inl (𝓝 p),
    (hnear p).prod_inr (atTop : Filter ℕ)] with z hn hsmall hd
  rw [Real.dist_eq] at hsmall
  have hcmp (m : ℕ) (hm : 0 < m) : |R m z.2 - R m p| ≤ ε / 3 := by
    refine (latticeAvg_sub_le (A := A) hm hη.le ?_).trans_eq (mul_div_cancel₀ _ (by positivity))
    exact fun _ => hd _
  have hint : |(∫ t, H z.2 t) - ∫ t, H p t| ≤ ε / 3 :=
    le_of_tendsto (((hR z.2).sub (hR p)).abs) ((eventually_gt_atTop 0).mono hcmp)
  rw [abs_sub_comm] at hint
  refine (abs_sub_le _ (R z.1 p) _).trans ?_
  refine (add_le_add (hcmp z.1 hn) ((abs_sub_le _ (∫ t, H p t) _).trans
    (add_le_add hsmall.le hint))).trans_eq ?_
  ring

/-- Uniform approximation of the line integral for bounded rescaled intercepts. -/
theorem transitLemma : TransitLemma := by
  intro F hF A hs B ε hε
  let H (p : Hue × ℝ) (t : ℝ) := F (t, p.2 + t * p.1.v) p.1
  have hH : Continuous fun z : (Hue × ℝ) × ℝ => H z.1 z.2 := by
    unfold H Hue.v
    fun_prop
  have hcut (p : Hue × ℝ) (t : ℝ) (ht : (A:ℝ) ≤ |t|) : H p t = 0 := by
    have hy : (A:ℝ) ≤ ‖(t, p.2 + t * p.1.v)‖ := by
      rw [Prod.norm_def, Real.norm_eq_abs]
      exact le_max_of_le_left ht
    simp [H, hs _ hy]
  have hK : IsCompact ((Set.univ : Set Hue) ×ˢ Set.Icc (-(B:ℝ)) B) :=
    isCompact_univ.prod isCompact_Icc
  filter_upwards [tent_lattice_error hF hs (half_pos hε),
    compact_riemann hK H hH A hcut (half_pos hε), eventually_gt_atTop 0] with n h₁ h₂ hn l hl
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hb : |l.b / (n:ℝ)| ≤ B := by
    rwa [abs_div, abs_of_pos hn', div_le_iff₀ hn']
  have hline := h₂ (l.hue, l.b / (n:ℝ)) ⟨Set.mem_univ _, abs_le.mp hb⟩
  exact (abs_sub_le _ _ _).trans ((add_le_add (h₁ l) hline).trans_eq (add_halves ε))

end
end Four

/- Moving a local reading through a scene and summing the resulting tests by wire. -/
namespace Four
noncomputable section
open Filter Topology MeasureTheory Finset

namespace Scene
variable {g : ℝ} {x : Scene g}

/-- Read at a translated site using any window containing all contributing wires. -/
lemma Fine.read_shift (hx : x.Fine) (f : Hue → ℝ) (i : Z) (R : ℝ) (hr : 2*‖i‖+1 ≤ R) :
    read f ((act g).shift i x) = ∑ l ∈ x.win R, tent (l.off (up i)) * f l.hue := by
  classical
  have hs : ((act g).shift i x).win 1 ⊆ (x.win R).image (Wire.move i) := by
    intro l hl
    obtain ⟨hl', hb⟩ := (hx.shift i).mem.mp hl
    rw [lines_shift] at hl'
    obtain ⟨m, hm, rfl⟩ := hl'
    refine mem_image.mpr ⟨m, hx.mem.mpr ⟨hm, ?_⟩, rfl⟩
    change |m.b + (up i).1 * m.v - (up i).2| ≤ 1 at hb
    have hi := (up_norm i).le
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, max_le_iff] at hi
    have hv : |(up i).1 * m.v| ≤ ‖i‖ := by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) m.hue.bound).trans hi.1
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp hb, abs_le.mp hv, abs_le.mp hi.2, hr]
  rw [read, if_pos (hx.shift i)]
  calc
    _ = ∑ l ∈ (x.win R).image (Wire.move i), tent l.b * f l.hue := by
      refine sum_subset hs ?_
      intro l hl hn
      have hl' : l ∈ ((act g).shift i x).lines := by
        rw [lines_shift]
        obtain ⟨m, hm, rfl⟩ := mem_image.mp hl
        exact ⟨m, (hx.mem.mp hm).1, rfl⟩
      have hb : 1 ≤ |l.b| := le_of_not_ge fun h => hn ((hx.shift i).mem.mpr ⟨hl', h⟩)
      rw [tent_eq_zero hb, zero_mul]
    _ = _ := by
      rw [sum_image (Wire.move_inj i).injOn]
      rfl

/-- All sites in a square can use a common finite window. -/
private lemma Fine.sum_read (hx : x.Fine) (f : Z → Hue → ℝ) (M : ℕ) (R : ℝ)
    (hr : 2*(M:ℝ)+1 ≤ R) :
    ∑ i ∈ sq M, read (f i) ((act g).shift i x) =
      ∑ l ∈ x.win R, ∑ i ∈ sq M, tent (l.off (up i)) * f i l.hue := by
  rw [sum_comm (s := x.win R)]
  refine sum_congr rfl fun i hi => hx.read_shift (f i) i R ?_
  linarith only [mem_sq.mp hi, hr]

/-- A wire in the smaller window contributes at least `n` to the total fee. -/
private lemma Fine.win_cost (hx : x.Fine) (A n : ℕ) :
    ((x.win (A*(n:ℝ))).card : ℝ) * n ≤ ∑ i ∈ sq ((A+1)*n), fee ((act g).shift i x) := by
  let M := (A+1)*n
  let R := 2*(M:ℝ)+1
  have hn : n ≤ M := Nat.le_mul_of_pos_left n (Nat.succ_pos A)
  have hM : (M:ℝ) = (A:ℝ)*n+n := by simp [M, add_mul]
  have hb {l : Wire} (hl : l ∈ x.win (A*(n:ℝ))) : |l.b| + (n:ℝ) ≤ M := by
    rw [hM]
    exact add_le_add (hx.mem.mp hl).2 le_rfl
  have hs : x.win (A*(n:ℝ)) ⊆ x.win R := by
    intro l hl
    refine hx.mem.mpr ⟨(hx.mem.mp hl).1, ?_⟩
    unfold R
    linarith only [hb hl, Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) M]
  have hsum := hx.sum_read (fun _ _ => 1) M R le_rfl
  simp only [mul_one] at hsum
  refine le_trans ?_ hsum.ge
  calc
    _ = ∑ _l ∈ x.win (A*(n:ℝ)), (n:ℝ) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ l ∈ x.win (A*(n:ℝ)), ∑ i ∈ sq M, tent (l.off (up i)) := by
      refine sum_le_sum fun l hl => le_trans ?_ (l.tent_lower hn (hb hl))
      linarith only [Nat.cast_nonneg (α := ℝ) n]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => sum_nonneg fun _ _ => tent_nn _

/-- The centered average for the constant test controls the linear growth of windows. -/
theorem Typical.slow {g : ℝ} {μ : Law g} {x : Scene g} (h : Typical μ x) : Slow x := by
  intro A
  let v := ∫ y, fee y ∂(μ : Measure (Scene g))
  let D := 2*((A:ℝ)+1)+1
  let C := (|v| + 1) * D^2
  refine ⟨max 1 C, le_max_left .., ?_⟩
  have hm : (act g).Macro fee v x := h.2.2 (fun _ => 1) continuous_const
  have ht : Tendsto (fun n : ℕ => (A+1)*n) atTop atTop :=
    tendsto_atTop_mono (f := fun n : ℕ => n)
      (fun n => Nat.le_mul_of_pos_left n (Nat.succ_pos A)) tendsto_id
  filter_upwards [ht.eventually (hm 0 1 zero_lt_one), eventually_gt_atTop 0] with n havg hn
  have ha := havg 0 (by simp [mem_sq])
  rw [(act g).zero] at ha
  have hs : (∑ i ∈ sq ((A+1)*n), fee ((act g).shift i x)) ≤
      (|v| + 1) * ((sq ((A+1)*n)).card : ℝ) := by
    apply (div_le_iff₀ (Nat.cast_pos.mpr (sq_card_pos _))).mp
    change (act g).avg ((A+1)*n) fee x ≤ _
    linarith only [(abs_le.mp ha).2, le_abs_self v]
  have hc : ((sq ((A+1)*n)).card : ℝ) ≤ D^2 * (n:ℝ)^2 := by
    rw [sq_card, ← mul_pow]
    unfold D
    push_cast
    apply pow_le_pow_left₀ (by positivity)
    have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
    linarith only [hn']
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right 1 C) (Nat.cast_nonneg n))
  refine le_of_mul_le_mul_right ?_ (Nat.cast_pos.mpr hn : (0:ℝ) < n)
  calc
    _ ≤ _ := h.1.win_cost A n
    _ ≤ _ := hs
    _ ≤ (|v| + 1) * (D^2 * (n:ℝ)^2) := mul_le_mul_of_nonneg_left hc (by positivity)
    _ = C*n*n := by unfold C; ring

end Scene

/-- The uniform error per wire suffices because the window has only linear growth. -/
theorem rideLemma (ht : TransitLemma) : RideLemma := by
  intro g x hx F hF A hs B hB hslow
  obtain ⟨C, hC⟩ := hslow
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let δ := ε / (|C| + 1)
  have hδ : 0 < δ := by unfold δ; positivity
  have hCδ : C * δ < ε := calc
    _ < (|C| + 1) * δ := mul_lt_mul_of_pos_right ((le_abs_self C).trans_lt (lt_add_one _)) hδ
    _ = ε := mul_div_cancel₀ _ (by positivity)
  filter_upwards [ht F hF A hs B δ hδ, hC, eventually_gt_atTop 0] with n htrans hcard hn
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have hR : 2*((A*n : ℕ) : ℝ)+1 ≤ B*(n:ℝ) := by
    have h : 2*(A*n)+1 ≤ B*n := by
      refine le_trans ?_ (Nat.mul_le_mul_right n hB)
      rw [add_mul, one_mul, mul_assoc]
      omega
    exact_mod_cast h
  rw [Real.dist_eq, sub_zero, (hx n).sum_read (fun i => F (atScale n i)) (A*n) (B*(n:ℝ)) hR,
    pow_two, ← div_div, ← sub_div, Finset.sum_div, ← sum_sub_distrib, abs_div,
    abs_of_pos hn', div_lt_iff₀ hn']
  refine lt_of_le_of_lt (abs_sum_le_sum_abs _ _) ?_
  calc
    _ ≤ ∑ _l ∈ (x n).win (B*(n:ℝ)), δ :=
      sum_le_sum fun l hl => htrans l ((hx n).mem.mp hl).2
    _ = (((x n).win (B*(n:ℝ))).card : ℝ) * δ := by rw [sum_const, nsmul_eq_mul]
    _ ≤ C*n*δ := mul_le_mul_of_nonneg_right hcard hδ.le
    _ = C*δ*n := mul_right_comm ..
    _ < ε*n := mul_lt_mul_of_pos_right hCδ hn'

end
end Four

/- The stationary measure of line labels, and typical scenes for its tests. -/
namespace Four.Scene
noncomputable section
open MeasureTheory Filter Topology
open scoped CompactlySupported

variable {g a : ℝ} {μ : Law g}

/-- The expectations of the tent-weighted readings form a positive linear functional. -/
private def paletteFunctional (μ : Law g)
    (h : Integrable (fee (g := g)) (μ : Measure (Scene g))) : C_c(Hue, ℝ) →ₚ[ℝ] ℝ where
  toFun f := ∫ x, read f x ∂(μ : Measure (Scene g))
  map_add' f k := by
    have hadd (x : Scene g) : read (f + k) x = read f x + read k x := by
      unfold read
      split <;> simp [mul_add, Finset.sum_add_distrib]
    refine (integral_congr_ae (Eventually.of_forall hadd)).trans ?_
    exact integral_add (integrable_read h f.toContinuousMap) (integrable_read h k.toContinuousMap)
  map_smul' c f := by
    have hmul (x : Scene g) : read (c • f) x = c * read f x := by
      unfold read
      split
      · simp [Finset.mul_sum, mul_left_comm c]
      · rw [mul_zero]
    refine (integral_congr_ae (Eventually.of_forall hmul)).trans ?_
    exact integral_const_mul c (read f)
  monotone' f k hfk := by
    refine integral_mono (integrable_read h f.toContinuousMap)
      (integrable_read h k.toContinuousMap) ?_
    intro x
    unfold read
    split
    · exact Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (hfk l.hue) (tent_nn _)
    · exact le_rfl

open scoped Classical in
/-- Measure of directions with their stationary label data. -/
def palette (μ : Law g) : Measure Hue :=
  if h : Integrable (fee (g := g)) (μ : Measure (Scene g)) then
    RealRMK.rieszMeasure (paletteFunctional μ h)
  else 0

instance palette_finite (μ : Law g) : IsFiniteMeasure (palette μ) := by
  unfold palette
  split <;> infer_instance

theorem palette_colors (h : Integrable (fee (g := g)) (μ : Measure (Scene g))) :
    Colors μ (palette μ) := by
  intro f hf
  rw [palette, dif_pos h]
  let F : C_c(Hue, ℝ) := ⟨⟨f, hf⟩, HasCompactSupport.of_compactSpace _⟩
  exact RealRMK.integral_rieszMeasure (paletteFunctional μ h) F

theorem typical_ae (he : Extremal (Invar g) μ) (h : Spend μ a) :
    ∀ᵐ x ∂(μ : Measure (Scene g)), Typical μ x := by
  have hi := h.integrable he.1
  have hr := (act g).macro_family (Y := Hue) he (fun f => read f) fee hi
    (measurable_read continuous_const) (integrable_read hi)
    (fun f => measurable_read f.continuous) read_sub_le
  filter_upwards [h.fine he.1, (act g).macro_continuous he, hr] with x hx hc hrx
  exact ⟨hx, hc, fun f hf => hrx ⟨f, hf⟩⟩

theorem Price.fee_eq {r : ℝ} (hp : Price g r) (hm : Best μ r) :
    (∫ x, fee x ∂(μ : Measure (Scene g))) = density μ / r := by
  have hi := hm.ext.1
  have hs : Spend μ (∫ x, fee x ∂(μ : Measure (Scene g))) :=
    (charge_mono μ).ge_of_tendsto (hm.spend.charge_limit hi)
  exact le_antisymm (hm.spend.le hi) ((div_le_iff₀' hp.pos).mpr (hp.bound μ hi _ hs))

end
end Four.Scene

/- Passing from typical readings to the distribution of rescaled line data. -/
namespace Four
noncomputable section
open Filter Topology MeasureTheory Finset

namespace Scene
variable {g a : ℝ} {μ : Law g} {x : Scene g}

/-- A typical scene tests continuous spatially varying weights against its palette. -/
lemma Typical.weighted (h : Typical μ x) (hi : μ ∈ Invar g) (hc : Spend μ a)
    (F : P → C(Hue, ℝ)) (hF : Continuous F) (A : ℕ) (hs : ∀ y, (A:ℝ) ≤ ‖y‖ → F y = 0) :
    Tendsto (fun n : ℕ => (∑ i ∈ sq (A*n), read (F (atScale n i)) ((act g).shift i x)) / (n:ℝ)^2)
      atTop (𝓝 (∫ y, ∫ s, F y s ∂palette μ ∂volume)) := by
  have col := palette_colors (hc.integrable hi)
  refine weightedLemma (act g) x (fun f : C(Hue, ℝ) => read f) (fun f => ∫ s, f s ∂palette μ)
    fee ((palette μ).real Set.univ) ?_ ?_ read_nn read_sub_le ?_ ?_ ?_ F hF A hs
  · funext y; simp [read]
  · simp
  · intro f k
    have hint (u : C(Hue, ℝ)) : Integrable u (palette μ) :=
      u.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [← integral_sub (hint f) (hint k), ← Real.norm_eq_abs]
    exact norm_integral_le_of_norm_le_const (Eventually.of_forall fun s =>
      (f - k).norm_coe_le_norm s)
  · have he : (palette μ).real Set.univ = ∫ y, fee y ∂(μ : Measure (Scene g)) := by
      simpa [fee] using col (fun _ => 1) continuous_const
    rw [he]
    exact h.2.2 (fun _ => 1) continuous_const
  · intro f
    rw [col f f.continuous]
    exact h.2.2 f f.continuous

end Scene

/-- The two halves of the tent add up to one after translating the left half. -/
lemma integral_tent : (∫ t, tent t) = 1 := by
  have hs (t : ℝ) (ht : t ∉ Set.Ioc (-1:ℝ) 1) : tent t = 0 :=
    tent_eq_zero (le_of_not_gt fun h => ht ⟨(abs_lt.mp h).1, (abs_lt.mp h).2.le⟩)
  have hshift : (∫ t in (-1:ℝ)..0, tent t) = ∫ t in (0:ℝ)..1, tent (t-1) := by
    rw [intervalIntegral.integral_comp_sub_right, zero_sub, sub_self]
  have ht : Continuous (fun t : ℝ => tent (t-1)) := by fun_prop
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hs,
    ← intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1),
    ← intervalIntegral.integral_add_adjacent_intervals (cont_tent.intervalIntegrable _ 0)
      (cont_tent.intervalIntegrable _ _), hshift,
    ← intervalIntegral.integral_add (ht.intervalIntegrable _ _) (cont_tent.intervalIntegrable _ _)]
  calc
    _ = ∫ _t in (0:ℝ)..1, (1:ℝ) := by
      apply intervalIntegral.integral_congr
      intro t h
      rw [Set.uIcc_of_le zero_le_one] at h
      change tent (t-1) + tent t = 1
      rw [tent, tent, abs_of_nonpos (sub_nonpos.mpr h.2), abs_of_nonneg h.1,
        max_eq_right (show 0 ≤ 1 - -(t-1) by linarith [h.1]), max_eq_right (sub_nonneg.mpr h.2)]
      ring
    _ = 1 := by simp

/-- Spread a line test over the plane with horizontal weight `tent`. -/
private def lineTest (f : C(Hue × ℝ, ℝ)) : C(P, C(Hue, ℝ)) :=
  ContinuousMap.curry ⟨fun z : P × Hue => tent z.1.1 * f (z.2, z.1.2 - z.1.1 * z.2.v), by
    unfold Hue.v
    fun_prop⟩

private lemma lineTest_support {f : C(Hue × ℝ, ℝ)} {A : ℕ}
    (hs : ∀ s b, (A:ℝ) ≤ |b| → f (s,b) = 0) (y : P) (hy : ((A+2 : ℕ) : ℝ) ≤ ‖y‖) :
    lineTest f y = 0 := by
  ext s
  change tent y.1 * f (s, y.2 - y.1 * s.v) = 0
  by_cases ht : 1 ≤ |y.1|
  · rw [tent_eq_zero ht, zero_mul]
  rw [Nat.cast_add, Nat.cast_ofNat, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs,
    le_max_iff] at hy
  have hy₂ := hy.resolve_left (by linarith only [ht, Nat.cast_nonneg (α := ℝ) A])
  have hu : |y.1 * s.v| ≤ |y.1| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) s.bound
  have hb : |y.2| ≤ |y.2 - y.1 * s.v| + |y.1 * s.v| := by
    simpa only [sub_add_cancel] using abs_add_le (y.2 - y.1 * s.v) (y.1 * s.v)
  exact mul_eq_zero_of_right _ (hs _ _ (by linarith only [hy₂, hu, ht, hb]))

private lemma transit_lineTest (f : C(Hue × ℝ, ℝ)) (s : Hue) (b : ℝ) :
    transit (lineTest f) s b = f (s,b) := by
  change (∫ t, tent t * f (s, b + t*s.v - t*s.v)) = _
  simp only [add_sub_cancel_right, integral_mul_const, integral_tent, one_mul]

/-- Fubini and invariance of vertical Lebesgue measure under the shear by `t * s.v`. -/
private lemma integral_lineTest (ν : Measure Hue) [IsFiniteMeasure ν] {f : C(Hue × ℝ, ℝ)}
    {A : ℕ} (hs : ∀ s b, (A:ℝ) ≤ |b| → f (s,b) = 0) :
    (∫ y, ∫ s, lineTest f y s ∂ν ∂volume) = ∫ s, ∫ b, f (s,b) ∂volume ∂ν := by
  have hint : Integrable (Function.uncurry fun y s => lineTest f y s) (volume.prod ν) := by
    have hcont : Continuous (Function.uncurry fun y s => lineTest f y s) :=
      ((lineTest f).continuous.comp continuous_fst).eval continuous_snd
    refine hcont.integrable_of_hasCompactSupport ?_
    refine HasCompactSupport.of_support_subset_isCompact
      ((isCompact_closedBall (0 : P) (A+2 : ℕ)).prod (isCompact_univ (X := Hue))) ?_
    rintro ⟨y,s⟩ hy
    refine ⟨?_, Set.mem_univ _⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    refine le_of_not_ge fun h => hy ?_
    change lineTest f y s = 0
    rw [lineTest_support hs y h]
    rfl
  rw [integral_integral_swap hint]
  apply integral_congr_ae
  filter_upwards [hint.prod_left_ae] with s h
  refine (integral_prod (fun y => lineTest f y s) h).trans ?_
  change (∫ t : ℝ, ∫ u : ℝ, tent t * f (s, u - t*s.v)) = _
  have htr (t : ℝ) : (∫ u, f (s, u - t*s.v)) = ∫ b, f (s,b) :=
    integral_sub_right_eq_self (fun b => f (s,b)) (t*s.v)
  simp_rw [integral_const_mul, htr]
  rw [integral_mul_const, integral_tent, one_mul]

namespace Scene
variable {g a : ℝ} {μ : Law g} {x : Scene g}

/-- After rescaling, every extra wire in the larger window contributes zero. -/
private lemma Fine.sum_transit_lineTest (hx : x.Fine) {f : C(Hue × ℝ, ℝ)} {A B n : ℕ}
    (hs : ∀ s b, (A:ℝ) ≤ |b| → f (s,b) = 0) (hAB : A ≤ B) (hn : 0 < n) :
    (∑ l ∈ x.win (B*(n:ℝ)), transit (lineTest f) l.hue (l.b/n)) =
      ∑ l ∈ x.win (A*(n:ℝ)), f (dataAt n l) := by
  simp only [transit_lineTest, dataAt]
  symm
  refine sum_subset ?_ ?_
  · intro l hl
    obtain ⟨hl', hb⟩ := hx.mem.mp hl
    exact hx.mem.mpr ⟨hl', hb.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hAB)
      (Nat.cast_nonneg n))⟩
  · intro l hl hnot
    apply hs
    have hn' : (0:ℝ) < n := Nat.cast_pos.mpr hn
    rw [abs_div, abs_of_pos hn', le_div_iff₀ hn']
    exact le_of_not_ge fun h => hnot (hx.mem.mpr ⟨(hx.mem.mp hl).1, h⟩)

/-- The empirical distribution of scaled line intercepts and labels in a typical
scene converges to Lebesgue measure in the intercept and the palette in the label. -/
theorem Typical.law (h : Typical μ x) (hi : μ ∈ Invar g) (hc : Spend μ a) :
    LawOfLines (palette μ) x := by
  intro A f hf hs
  let u : C(Hue × ℝ, ℝ) := ⟨f, hf⟩
  have hs' : ∀ s b, (A:ℝ) ≤ |b| → u (s,b) = 0 := hs
  have hcut := lineTest_support hs'
  have hlim := h.weighted hi hc _ (lineTest u).continuous (A+2) hcut
  rw [integral_lineTest (palette μ) hs'] at hlim
  let B := 2*(A+2)+1
  obtain ⟨C, -, hC⟩ := h.slow B
  have hdiff := rideLemma transitLemma (fun _ => x) (fun _ => h.1) _ (lineTest u).continuous
    (A+2) hcut B le_rfl ⟨C, hC⟩
  have ht := hlim.sub hdiff
  simp only [sub_sub_cancel, sub_zero] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hAB : A ≤ B := by unfold B; omega
  exact congrArg (fun z : ℝ => z / (n:ℝ)) (h.1.sum_transit_lineTest hs' hAB hn)

end Scene

end
end Four
