import Submission.Sample21
import Submission.Bilateral15

/-! Forward and reverse signed pointer sums directly supply the common
measurable root probe, its invariant row data, and the exact bilaterally
sublinear error. This identifies the otherwise abstract `Probe.Approx` input. -/
namespace Erdos101.Seed.Ordinal
open Filter ClockChange MeasureTheory MeasurableSpace Function
open LeanPool.PointwiseBirkhoff
open scoped Classical ENNReal Topology
noncomputable section

/-- The negative side of the additive clock is the NEGATIVE sum over the
forward increments at times -1,...,-n (not the backward average rooted at 0). -/
def signed {Ω B : Type*} [AddCommGroup B] (T S : Ω → Ω) (f : Ω → B) : ℤ → Ω → B
  | .ofNat n => birkhoffSum T f n
  | .negSucc n => fun x => - birkhoffSum S f (n+1) (S x)

@[simp] lemma signed_nat {Ω B : Type*} [AddCommGroup B] (T S : Ω → Ω) (f : Ω → B) (n : ℕ) :
    signed T S f n = birkhoffSum T f n := rfl

lemma signed_neg {Ω B : Type*} [AddCommGroup B] (T S : Ω → Ω) (f : Ω → B) (n : ℕ) (x : Ω) :
    signed T S f (-(n:ℤ)) x = -birkhoffSum S f n (S x) := by cases n with
  | zero => simp [signed]
  | succ n => rfl

lemma signed_map {Ω B C : Type*} [AddCommGroup B] [AddCommGroup C] (T S : Ω → Ω) (f : Ω → B) (t : ℤ) (x : Ω)
    (φ : B →+ C) : φ (signed T S f t x) = signed T S (fun x => φ (f x)) t x := by
  cases t <;> simp [signed,birkhoffSum]

lemma signed_meas {Ω B : Type*} [MeasurableSpace Ω] [AddCommGroup B] [MeasurableSpace B]
    [MeasurableAdd₂ B] [MeasurableNeg B] {T S : Ω → Ω} (hT : Measurable T) (hS : Measurable S)
    {f : Ω → B} (hf : Measurable f) (t : ℤ) : Measurable (signed T S f t) := by
  cases t with
  | ofNat n => exact Finset.measurable_fun_sum (Finset.range n) (fun k _ => hf.comp (hT.iterate k))
  | negSucc n => exact (Finset.measurable_fun_sum (Finset.range (n+1)) (fun k _ => hf.comp ((hS.iterate k).comp hS))).neg

def bit {Ω : Type*} (K : Set Ω) (x : Ω) : ℝ := if x ∈ K then 1 else 0

lemma bit_int {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {K : Set Ω} (hK : MeasurableSet K) : Integrable (bit K) μ := by
  have hb : Measurable (bit K) := Measurable.ite hK measurable_const measurable_const
  apply (integrable_const (1:ℝ)).mono' hb.aestronglyMeasurable
  exact Eventually.of_forall (fun x => by unfold bit; split <;> simp)

lemma count_signed {Ω : Type*} (T S : Ω → Ω) (K : Set Ω) (t : ℤ) (x : Ω) :
    (count {t | iter T S t x ∈ K} t:ℝ) = signed T S (bit K) t x := by
  classical
  let H : Set ℤ := {t | iter T S t x ∈ K}
  change (count H t:ℝ) = _
  cases t with
  | ofNat n =>
    have hp : (Finset.Ico (0:ℤ) (n:ℤ)).filter (·∈H) = ((Finset.range n).filter (fun k => T^[k] x ∈ K)).image (fun n:ℕ => (n:ℤ)) := by
      ext a; constructor
      · intro h; obtain ⟨h,ha⟩ := Finset.mem_filter.mp h; obtain ⟨h0,h1⟩ := Finset.mem_Ico.mp h
        lift a to ℕ using h0; exact Finset.mem_image.mpr ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),ha⟩,rfl⟩
      · intro h; obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp h; obtain ⟨hm,hq⟩ := Finset.mem_filter.mp hk
        exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by positivity,by exact_mod_cast Finset.mem_range.mp hm⟩,hq⟩
    have hz : Finset.Ico (n:ℤ) (0:ℤ) = ∅ := Finset.Ico_eq_empty_of_le (by positivity)
    change (count H (n:ℤ):ℝ) = _; simp [count,signed,bit,birkhoffSum,hz,hp,Finset.card_image_of_injective _ Nat.cast_injective]
  | negSucc n =>
    have hp : (Finset.Ico (-((n+1:ℕ):ℤ)) 0).filter (·∈H) = ((Finset.range (n+1)).filter (fun k => S^[k] (S x) ∈ K)).image (fun n:ℕ => -((n+1:ℕ):ℤ)) := by
      ext a; constructor
      · intro h; obtain ⟨h,ha⟩ := Finset.mem_filter.mp h; obtain ⟨h0,h1⟩ := Finset.mem_Ico.mp h
        cases a with
        | ofNat k => change (k:ℤ) < 0 at h1; omega
        | negSucc k => exact Finset.mem_image.mpr ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),ha⟩,rfl⟩
      · intro h; obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp h; obtain ⟨hm,hq⟩ := Finset.mem_filter.mp hk
        exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by have := Finset.mem_range.mp hm; omega,by omega⟩,hq⟩
    have hz : Finset.Ico (0:ℤ) (-((n+1:ℕ):ℤ)) = ∅ := Finset.Ico_eq_empty_of_le (by omega)
    have inj : Function.Injective (fun n:ℕ => -((n+1:ℕ):ℤ)) := by intro a b h; dsimp only at h; omega
    change (count H (-((n+1:ℕ):ℤ)):ℝ) = _; rw [count,hz,hp,Finset.card_image_of_injective _ inj]; simp [signed,birkhoffSum,bit]

/-- The normalized signed error is small outside a finite left AND right
interval. -/
lemma sublinear_signed {Ω : Type*} {T S : Ω → Ω} {f : Ω → ℝ} {x : Ω} {v : ℝ}
    (hf : Tendsto (fun n => birkhoffAverage ℝ T f n x) atTop (𝓝 v))
    (hb : Tendsto (fun n => birkhoffAverage ℝ S f n (S x)) atTop (𝓝 v)) :
    Sublinear (fun t => |signed T S f t x - v*t|) := by
  apply sublinear_of_tail; intro δ hδ
  have bd {A : Ω → Ω} {y} (h : Tendsto (fun n => birkhoffAverage ℝ A f n y) atTop (𝓝 v)) :
      ∀ᶠ n : ℕ in atTop, |birkhoffSum A f n y - v*n| ≤ δ*n := by
    filter_upwards [(Metric.tendsto_nhds.mp h δ hδ),eventually_gt_atTop 0] with n hn hpos
    have hn' : (0:ℝ) < n := by exact_mod_cast hpos
    rw [Real.dist_eq,birkhoffAverage,smul_eq_mul,inv_mul_eq_div] at hn
    have he : birkhoffSum A f n y-v*n = (birkhoffSum A f n y/n-v)*(n:ℝ) := by field_simp
    rw [he,abs_mul,abs_of_pos hn']; exact mul_le_mul_of_nonneg_right hn.le hn'.le
  obtain ⟨N,hN⟩ := ((bd hf).and (bd hb)).exists_forall_of_atTop
  refine ⟨N,?_⟩; intro t ht
  cases t with
  | ofNat n =>
    change (N:ℝ) ≤ |((n:ℕ):ℝ)| at ht
    rw [abs_of_nonneg (Nat.cast_nonneg _)] at ht
    simpa only [Int.ofNat_eq_natCast,Int.cast_natCast,signed_nat,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) n)] using (hN n (by exact_mod_cast ht)).1
  | negSucc n =>
    simp only [Int.cast_negSucc,abs_neg,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) _)] at ht
    have hn := (hN (n+1) (by exact_mod_cast ht)).2
    simp only [signed,Int.cast_negSucc,mul_neg,neg_sub_neg,abs_neg,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) _)]
    simpa only [abs_sub_comm (v*_) _] using hn

/-- The exact measurable forward conditional expectation used by PalmCore11
and Bilateral15. -/
lemma means_meas {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (T : Ω → Ω) (f : Ω → ℝ) :
    Measurable (invCondexp μ T f) := stronglyMeasurable_condExp.measurable.le (invariants_le T)

lemma mean_invar {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (T : Ω → Ω) (f : Ω → ℝ) (x : Ω) :
    invCondexp μ T f (T x) = invCondexp μ T f x := congrFun (comp_eq_of_measurable_invariants stronglyMeasurable_condExp.measurable) x

/-- True one-step rank displacement as a pair of reals. -/
structure Chain (Ω I : Type*) [MeasurableSpace Ω] (μ : Measure Ω) where
  T : I → Ω → Ω
  S : I → Ω → Ω
  mp (i) : MeasurePreserving (T i) μ μ
  mp_neg (i) : MeasurePreserving (S i) μ μ
  inverse (i) : ∀ᵐ x ∂μ, T i (S i x) = x ∧ S i (T i x) = x
  delta : I → Ω → Rank
  measurable_delta (i) : Measurable (delta i)
  int_re (i) : Integrable (fun x => ((delta i x).1:ℝ)) μ
  int_im (i) : Integrable (fun x => ((delta i x).2:ℝ)) μ

namespace Chain
variable {Ω I : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (C : Chain Ω I μ)

def path (i : I) (t : ℤ) (x : Ω) : Rank := signed (C.T i) (C.S i) (C.delta i) t x

def velocity (i : I) (x : Ω) : ℂ := ⟨invCondexp μ (C.T i) (fun x => ((C.delta i x).1:ℝ)) x,
  invCondexp μ (C.T i) (fun x => ((C.delta i x).2:ℝ)) x⟩

def rate (K : Set Ω) (i : I) : Ω → ℝ := invCondexp μ (C.T i) (bit K)

def probe {K : Set Ω} (hK : MeasurableSet K) : Probe I Ω where
  T := C.T
  S := C.S
  keep := K
  T_meas i := (C.mp i).measurable
  S_meas i := (C.mp_neg i).measurable
  keep_meas := hK
  disp i t x := lattice (C.path i t x)
  disp_meas i t := (measurable_of_countable lattice).comp
    (signed_meas (C.mp i).measurable (C.mp_neg i).measurable (C.measurable_delta i) t)
  drift := C.velocity
  drift_meas i := Complex.measurableEquivRealProd.symm.measurable.comp ((means_meas ..).prodMk (means_meas ..))
  rate := C.rate K
  rate_meas i := means_meas ..

lemma velocity_shift (i : I) (x : Ω) : C.velocity i (C.T i x) = C.velocity i x := by
  apply Complex.ext <;> exact mean_invar ..

lemma rate_shift (K : Set Ω) (i : I) (x : Ω) : C.rate K i (C.T i x) = C.rate K i x := mean_invar ..

/-- Joint bilateral drift of true rank displacements. -/
theorem ae_disp [IsProbabilityMeasure μ] (i : I) :
    ∀ᵐ x ∂μ, Sublinear (fun t => ‖lattice (C.path i t x)-(t:ℂ)*C.velocity i x‖) := by
  let F := (Int.castAddHom ℝ).comp (AddMonoidHom.fst ℤ ℤ)
  let G := (Int.castAddHom ℝ).comp (AddMonoidHom.snd ℤ ℤ)
  have hf := Bilateral15.bilateral (C.mp i) (C.mp_neg i) (C.inverse i) (C.int_re i)
  have hg := Bilateral15.bilateral (C.mp i) (C.mp_neg i) (C.inverse i) (C.int_im i)
  filter_upwards [hf,hg] with x hx hy δ hd
  have ha := sublinear_signed hx.1 hx.2.2; have hb := sublinear_signed hy.1 hy.2.2
  obtain ⟨A,hA⟩ := ha (δ/2) (by positivity); obtain ⟨B,hB⟩ := hb (δ/2) (by positivity)
  refine ⟨A+B,fun t => ?_⟩
  have hu := Complex.norm_le_abs_re_add_abs_im (lattice (C.path i t x) - (t:ℂ)*C.velocity i x)
  have h1 := signed_map (C.T i) (C.S i) (C.delta i) t x F
  have h2 := signed_map (C.T i) (C.S i) (C.delta i) t x G
  change ((C.path i t x).1:ℝ) = signed _ _ (fun x => ((C.delta i x).1:ℝ)) t x at h1
  change ((C.path i t x).2:ℝ) = signed _ _ (fun x => ((C.delta i x).2:ℝ)) t x at h2
  simp only [Complex.sub_re,Complex.mul_re,Complex.intCast_re,Complex.intCast_im,zero_mul,sub_zero,
    Complex.sub_im,Complex.mul_im,add_zero,velocity,lattice,h1,h2] at hu
  simp only [velocity,lattice,h1,h2]
  have aa := hA t; have bb := hB t; dsimp only at aa bb; rw [mul_comm _ (t:ℝ)] at aa bb
  linarith only [hu,aa,bb]

theorem ae_count [IsProbabilityMeasure μ] {K : Set Ω} (hK : MeasurableSet K) (i : I) :
    ∀ᵐ x ∂μ, Sublinear (fun t => |(count {t | iter (C.T i) (C.S i) t x ∈ K} t:ℝ)-C.rate K i x*t|) := by
  have H := Bilateral15.bilateral (C.mp i) (C.mp_neg i) (C.inverse i) (bit_int hK)
  filter_upwards [H] with x hx
  simpa only [count_signed,rate] using sublinear_signed hx.1 hx.2.2

theorem ae_approx [Countable I] [IsProbabilityMeasure μ] {K : Set Ω} (hK : MeasurableSet K)
    (hpos : ∀ᵐ x ∂μ, x ∈ K → ∀ i, 0 < C.rate K i x) : ∀ᵐ x ∂μ, (C.probe hK).Approx x := by
  filter_upwards [ae_all_iff.mpr C.ae_disp, ae_all_iff.mpr (C.ae_count hK), hpos] with x hd hr hp hx i
  exact ⟨hp hx i,hr i,hd i⟩

end Chain
end
end Erdos101.Seed.Ordinal
