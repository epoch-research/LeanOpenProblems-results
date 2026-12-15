import Submission.Cores

/-!
# The space of affine labels

A label is affine on an event if its four values interpolate linearly in velocity.
Two cohorts on a core allow a pointwise estimate for affine-in-time variations in
terms of total energy. A finite-dimensional evaluation bound then limits the number
of independent labels. To transfer independence to the finite samples we establish
convergence with a sharp aperture cutoff.
-/

/- Families of bounded affine coordinates and the resulting lifts. -/
namespace Four
noncomputable section
open Filter Topology MeasureTheory Finset

/-- Scalar values interpolated linearly by velocities. -/
def Flat (v f : Slot → ℝ) := ∃ a b : ℝ, ∀ k, f k = a + v k * b

abbrev Axis (d : ℕ) := Option (Option (Fin d))
abbrev Ext (d : ℕ) := Option (Axis d)
abbrev Vec (ι : Type) := ι → ℝ

/-- 1, velocity and `d` extra bounded coordinates. -/
def zed (d : ℕ) (s : Hue) : Vec (Axis d)
  | none => 1
  | some none => s.v
  | some (some i) => s.tag i

/-- With the extra intercept coordinate (possibly rescaled). -/
def lift (d : ℕ) (s : Deck) : Vec (Ext d)
  | none => s.2
  | some i => zed d s.1 i

@[simp] lemma zed_one (d : ℕ) (s : Hue) : zed d s none = 1 := rfl
@[simp] lemma zed_v (d : ℕ) (s : Hue) : zed d s (some none) = s.v := rfl
@[simp] lemma zed_tag (d : ℕ) (s : Hue) (i : Fin d) : zed d s (some (some i)) = s.tag i := rfl
@[simp] lemma lift_off (d : ℕ) (s : Deck) : lift d s none = s.2 := rfl
@[simp] lemma lift_some (d : ℕ) (s : Deck) (i) : lift d s (some i) = zed d s.1 i := rfl
@[fun_prop] lemma cont_vel : Continuous Hue.v := continuous_subtype_val.comp continuous_snd.fst
@[fun_prop] lemma cont_tag (i : ℕ) : Continuous (fun s : Hue => (s.tag i:ℝ)) :=
  continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd.snd)
@[fun_prop] lemma cont_zed (d : ℕ) : Continuous (zed d) := by
  refine continuous_pi fun i => ?_
  rcases i with _|(_|i)
  · exact continuous_const
  · exact cont_vel
  · exact cont_tag _
@[fun_prop] lemma cont_lift (d : ℕ) : Continuous (lift d) := by
  refine continuous_pi fun i => ?_
  rcases i with _|i
  · exact continuous_snd
  · exact (continuous_apply i).comp ((cont_zed d).comp continuous_fst)

/-- Normalized tent aperture for the core. -/
def hull (s : Hue) := width s.v
@[fun_prop] lemma cont_hull : Continuous hull := by unfold hull width; fun_prop

def chamber (ν : Measure Hue) (q : Hue → ℝ) : Measure Deck :=
  (ν.prod volume).restrict {p | |p.2| ≤ q p.1}

def Sampled (η : Measure Deck) (L : ℕ → Finset Wire) : Prop :=
  ∀ f : Deck → ℝ, Continuous f →
    Tendsto (fun n : ℕ => (∑ l ∈ L n, f (Scene.dataAt n l)) / (n:ℝ)) atTop (𝓝 (∫ p, f p ∂η))

def FrameOn {ι : Type} [Fintype ι] (L : Finset Wire) (z : Wire → Vec ι) :=
  ∀ a : Vec ι, (∀ l ∈ L, a ⬝ᵥ z l = 0) → a = 0

def Full {ι : Type} [Fintype ι] (ν : Measure Hue) (z : Hue → Vec ι) :=
  ∀ a : Vec ι, (∀ᵐ s ∂ν, a ⬝ᵥ z s = 0) → a = 0

namespace Scene
variable {g : ℝ}

theorem cores : CoreLemma := coreLemma (thinLemma (deleteLemma localLemma))

def vel (x : Scene g) (i : Z) : Slot → ℝ := fun k => (x.line i k).v

def Pencil (f : Hue → ℝ) (x : Scene g) := ∀ i, x.live i →
  Flat (x.vel i) (fun k => f (x.line i k).hue)

def Fits (d : ℕ) (x : Scene g) := ∀ j : Axis d, Pencil (fun s => zed d s j) x

structure BasisLaw (μ : Law g) (d : ℕ) : Prop where
  fits : ∀ᵐ x ∂(μ : Measure (Scene g)), Fits d x
  full : Full (palette μ) (zed d)

structure Maximal (μ : Law g) (r : ℝ) (d : ℕ) : Prop extends Chosen μ r, BasisLaw μ d where
  cap : ∀ (ν : Law g) (d' : ℕ), Chosen ν r → BasisLaw ν d' → d' ≤ d

def Motion (x : Scene g) (n : ℕ) (L : Finset Wire) (U : Wire → P) :=
  ∀ i ∈ x.edges n L,
    Flat (x.vel i) (fun k => (U (x.line i k)).2 + ((x.pos i).1 / n) * (U (x.line i k)).1)

def InterpLemma := ∀ g c : ℝ, 0 < g → 0 < c → ∃ K : ℝ, 1 ≤ K ∧
  ∀ x : Scene g, ∀ (n : ℕ), 0 < n → ∀ L, x.Crowded n c L →
    ∀ U : Wire → P, x.Motion n L U → ∀ l ∈ L,
      (n:ℝ)*‖U l‖^2 ≤ K * ∑ m ∈ L, ‖U m‖^2

def MaxLemma := DenseSpaced → ∃ (g r : ℝ) (d : ℕ) (μ : Law g), 0 < g ∧ Price g r ∧ Maximal μ r d
end Scene

def Aperture (q : Hue → ℝ) := Continuous q ∧ ∀ s, 1 ≤ q s ∧ q s ≤ 3
lemma aperture_hull : Aperture hull :=
  ⟨cont_hull,fun s => ⟨le_trans (by norm_num) (width_lo s.v),width_hi s⟩⟩

def ApertureLemma := ∀ {g : ℝ} {x : Scene g} {ν : Measure Hue} [IsFiniteMeasure ν],
  x.Fine → x.LawOfLines ν → ∀ q : Hue → ℝ, Aperture q →
    Sampled (chamber ν q) (fun n => (x.win (3*n)).filter fun l => |l.b| ≤ (n:ℝ)*q l.hue)

def CoreSampleLemma := ∀ {g c : ℝ} {x : Scene g} {ν : Measure Hue} [IsFiniteMeasure ν]
    {L : ℕ → Finset Wire}, x.Fine → x.LawOfLines ν → x.Core c L →
    Sampled (chamber ν hull) L

def SampleRankLemma := ∀ {ι : Type} [Fintype ι] {ν : Measure Hue} [IsFiniteMeasure ν]
    {L : ℕ → Finset Wire} {q : Hue → ℝ}, Aperture q → Sampled (chamber ν q) L →
    ∀ z : Deck → Vec ι, Continuous z →
    (∀ a : Vec ι, (∀ᵐ s ∂ν, ∀ b : ℝ, |b| < 1 → a ⬝ᵥ z (s,b) = 0) → a = 0) →
    ∀ᶠ n : ℕ in atTop, FrameOn (L n) (fun l => z (Scene.dataAt n l))

def LeverageLemma := ∀ {ι : Type} [Fintype ι] {L : Finset Wire} {z : Wire → Vec ι}
    {n K : ℝ}, 0 < n → 1 ≤ K → FrameOn L z →
    (∀ a : Vec ι, ∀ l ∈ L, n * |a ⬝ᵥ z l|^2 ≤ K * ∑ m ∈ L, |a ⬝ᵥ z m|^2) →
    n * Fintype.card ι ≤ K * L.card

end
end Four

/- Interpolation of a motion from the other wires at two separated cohorts of events. -/
namespace Four.Scene
noncomputable section
open Finset

/-- A two-value interpolation estimate, keeping the denominator on the left. -/
private lemma blend_sq {d y a b p q δ H : ℝ} (hδ : 0 ≤ δ) (hd : δ ≤ |d|)
    (ha : |a| ≤ H) (hb : |b| ≤ H) (he : d * y = a * p - b * q) :
    δ ^ 2 * y ^ 2 ≤ 2 * H ^ 2 * (p ^ 2 + q ^ 2) := by
  have hd' : δ ^ 2 ≤ d ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ hδ hd 2
  have ha' := sq_le_sq' (abs_le.mp ha).1 (abs_le.mp ha).2
  have hb' := sq_le_sq' (abs_le.mp hb).1 (abs_le.mp hb).2
  calc
    _ ≤ d ^ 2 * y ^ 2 := mul_le_mul_of_nonneg_right hd' (sq_nonneg _)
    _ = (a * p - b * q) ^ 2 := by rw [← mul_pow, he]
    _ ≤ _ := by
      linear_combination (2 * p ^ 2) * ha' + (2 * q ^ 2) * hb' + sq_nonneg (a * p + b * q)

private def atTime (t : ℝ) (u : P) := u.2 + t * u.1

private lemma atTime_sq {t : ℝ} (ht : |t| ≤ 4) (u : P) :
    atTime t u ^ 2 ≤ 25 * ‖u‖ ^ 2 := by
  have h : |atTime t u| ≤ 5 * ‖u‖ := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, ← Real.norm_eq_abs u.1, ← Real.norm_eq_abs u.2]
    calc
      _ ≤ ‖u‖ + 4 * ‖u‖ := add_le_add (norm_snd_le u)
        (mul_le_mul ht (norm_fst_le u) (norm_nonneg _) (by norm_num))
      _ = _ := by ring
  simpa only [sq_abs, mul_pow, show (5 : ℝ) ^ 2 = 25 by norm_num] using
    pow_le_pow_left₀ (abs_nonneg _) h 2

/-- Flatness in velocity bounds the value at slot `j` using slots `k` and `m`. -/
private lemma flat_atTime {t g : ℝ} {u : Slot → P} {v : Slot → ℝ} {k m : Slot}
    (ht : |t| ≤ 4) (hf : Flat v (fun a => atTime t (u a))) (hv : ∀ a, |v a| ≤ 1)
    (hg : 0 < g) (hkm : v k + g ≤ v m) (j : Slot) :
    g ^ 2 * atTime t (u j) ^ 2 ≤ 200 * (‖u k‖ ^ 2 + ‖u m‖ ^ 2) := by
  have hd : g ≤ |v m - v k| := (le_sub_iff_add_le'.mpr hkm).trans (le_abs_self _)
  have hb (a : Slot) : |v a - v j| ≤ 2 :=
    (abs_sub _ _).trans ((add_le_add (hv a) (hv j)).trans (by norm_num))
  calc
    _ ≤ 2 * (2 : ℝ) ^ 2 * (atTime t (u k) ^ 2 + atTime t (u m) ^ 2) := by
      refine blend_sq hg.le hd (hb m) (hb k) ?_
      obtain ⟨a, b, h⟩ := hf
      dsimp only at h
      rw [h j, h k, h m]
      ring
    _ ≤ _ := by linear_combination 8 * atTime_sq ht (u k) + 8 * atTime_sq ht (u m)

/-- Two separated times control both components of a motion. -/
private lemma recover_sq {t s c : ℝ} (hc : 0 < c) (ht : |t| ≤ 4) (hs : |s| ≤ 4)
    (hd : c ≤ |t - s|) (u : P) :
    c ^ 2 * ‖u‖ ^ 2 ≤ 32 * (atTime t u ^ 2 + atTime s u ^ 2) := by
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, show (32 : ℝ) = 2 * 4 ^ 2 by norm_num]
  rcases le_total |u.1| |u.2| with h | h
  · rw [max_eq_right h, sq_abs]
    refine blend_sq hc.le hd (a := -s) (b := -t) (by rwa [abs_neg]) (by rwa [abs_neg]) ?_
    unfold atTime
    ring
  · rw [max_eq_left h, sq_abs]
    refine blend_sq hc.le hd (a := 1) (b := 1) (by norm_num) (by norm_num) ?_
    unfold atTime
    ring

/-- On a large cohort through `l`, one of the values on `l` must be small. Each
fixed other slot gives an injective map from this cohort to the wires in `L`. -/
private lemma small_in_cohort {g c : ℝ} (hg : 0 < g) (hc : 0 < c) {x : Scene g}
    {n : ℕ} (hn : 0 < (n : ℝ)) {L : Finset Wire} {U : Wire → P} (hU : x.Motion n L U)
    (l : Wire) (S : Finset Z) (hcard : c * n ≤ S.card)
    (hS : ∀ i ∈ S, i ∈ x.edges n L ∧ x.line i l.k = l ∧ |(x.pos i).1| ≤ 4 * n) :
    ∃ i ∈ S, |(x.pos i).1 / n| ≤ 4 ∧
      c * n * (g ^ 2 * atTime ((x.pos i).1 / n) (U l) ^ 2) ≤ 400 * ∑ m ∈ L, ‖U m‖ ^ 2 := by
  classical
  have ht (i : Z) (hi : i ∈ S) : |(x.pos i).1 / n| ≤ 4 := by
    rw [abs_div, abs_of_pos hn, div_le_iff₀ hn]
    exact (hS i hi).2.2
  have partner (a : Slot) (ha : l.k ≠ a) :
      ∑ i ∈ S, ‖U (x.line i a)‖ ^ 2 ≤ ∑ m ∈ L, ‖U m‖ ^ 2 := by
    let p (i : Z) := x.line i a
    have hp : Set.InjOn p S := by
      intro i hi j hj hij
      obtain ⟨hei, hli, -⟩ := hS i hi
      obtain ⟨hej, hlj, -⟩ := hS j hj
      exact x.event_inj hg (mem_filter.mp hei).2.1 (mem_filter.mp hej).2.1 ha
        (hli.trans hlj.symm) hij
    have sub : S.image p ⊆ L := by
      intro m hm
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hm
      exact (mem_filter.mp (hS i hi).1).2.2 a
    calc
      _ = ∑ m ∈ S.image p, ‖U m‖ ^ 2 := (sum_image (f := fun m => ‖U m‖ ^ 2) hp).symm
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => sq_nonneg _)
  have others : ∀ a : Slot, ∃ k m : Slot, k < m ∧ a ≠ k ∧ a ≠ m := by decide
  obtain ⟨k, m, hkm, hk, hm⟩ := others l.k
  let F (i : Z) := g ^ 2 * atTime ((x.pos i).1 / n) (U l) ^ 2
  have hne : S.Nonempty := card_pos.mp (Nat.cast_pos.mp ((mul_pos hc hn).trans_le hcard))
  obtain ⟨i, hi, hmin⟩ := S.exists_min_image F hne
  refine ⟨i, hi, ht i hi, ?_⟩
  calc
    _ ≤ (S.card : ℝ) * F i := mul_le_mul_of_nonneg_right hcard (by unfold F; positivity)
    _ = ∑ _j ∈ S, F i := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ j ∈ S, F j := sum_le_sum hmin
    _ ≤ ∑ j ∈ S, 200 * (‖U (x.line j k)‖ ^ 2 + ‖U (x.line j m)‖ ^ 2) := by
      refine sum_le_sum fun j hj => ?_
      obtain ⟨hej, hlj, -⟩ := hS j hj
      have hlive := (mem_filter.mp hej).2.1
      have hgap : x.vel j k + g ≤ x.vel j m :=
        x.gap (x.line_mem hlive k) (x.line_mem hlive m) hkm
      dsimp only [F]
      rw [← hlj]
      exact flat_atTime (u := fun a => U (x.line j a)) (ht j hj) (hU j hej)
        (fun a => (x.line j a).hue.bound) hg hgap l.k
    _ ≤ _ := by
      rw [← mul_sum, sum_add_distrib]
      linear_combination 200 * partner k hk + 200 * partner m hm

theorem interpLemma : InterpLemma := by
  intro g c hg hc
  refine ⟨max 1 (25600 / (c ^ 3 * g ^ 2)), le_max_left _ _, ?_⟩
  intro x n hn L hL U hU l hl
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  obtain ⟨S, T, hS, hT, hST, hsep⟩ := hL l hl
  obtain ⟨i, hi, ht, hi'⟩ := small_in_cohort hg hc hn' hU l S hS
    (fun i hi => hST i (mem_union_left T hi))
  obtain ⟨j, hj, hs, hj'⟩ := small_in_cohort hg hc hn' hU l T hT
    (fun j hj => hST j (mem_union_right S hj))
  have hd : c ≤ |(x.pos i).1 / n - (x.pos j).1 / n| := by
    rw [← sub_div, abs_div, abs_of_pos hn', le_div_iff₀ hn']
    exact hsep i hi j hj
  have hrec := recover_sq hc ht hs hd (U l)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _)
    (sum_nonneg fun _ _ => sq_nonneg _))
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : 0 < c ^ 3 * g ^ 2)]
  linear_combination (c * n * g ^ 2) * hrec + 32 * hi' + 32 * hj'

end
end Four.Scene

/- A bound on coordinate evaluations controls the dimension of a frame. -/
namespace Four
noncomputable section
open Finset

/-- Sum the squared coordinate norms of an orthonormal basis in two orders. -/
private theorem leverage_finrank {α : Type} [Fintype α]
    (V : Submodule ℝ (EuclideanSpace ℝ α)) {n K : ℝ} (hK : 0 ≤ K)
    (h : ∀ x : V, ∀ l : α, n * (x.val l) ^ 2 ≤ K * ‖x‖ ^ 2) :
    n * Module.finrank ℝ V ≤ K * Fintype.card α := by
  let b := stdOrthonormalBasis ℝ V
  have hl (l : α) : n * ∑ i, ((b i).val l) ^ 2 ≤ K := by
    -- Use the row of basis values as coefficients of a test vector in V.
    let v : EuclideanSpace ℝ (Fin (Module.finrank ℝ V)) :=
      WithLp.toLp 2 fun i => (b i).val l
    have hcoord : (b.repr.symm v).val l = ‖v‖ ^ 2 := by
      let p : V →ₗ[ℝ] ℝ := (PiLp.projₗ 2 (fun _ : α => ℝ) l).comp V.subtype
      change p (b.repr.symm v) = _
      rw [← b.sum_repr_symm, map_sum, EuclideanSpace.real_norm_sq_eq]
      refine sum_congr rfl fun i _ => ?_
      rw [map_smul, smul_eq_mul, pow_two]
      rfl
    have hv := h (b.repr.symm v) l
    rw [hcoord, b.repr.symm.norm_map, pow_two (‖v‖ ^ 2), ← mul_assoc] at hv
    change n * ∑ i, (v i) ^ 2 ≤ K
    rw [← EuclideanSpace.real_norm_sq_eq]
    rcases (sq_nonneg ‖v‖).eq_or_lt with hz | hp
    · rwa [← hz, mul_zero]
    · exact le_of_mul_le_mul_right hv hp
  have hb (i : Fin (Module.finrank ℝ V)) : ∑ l, ((b i).val l) ^ 2 = 1 := by
    rw [← EuclideanSpace.real_norm_sq_eq, Submodule.norm_coe, b.norm_eq_one, one_pow]
  calc
    n * (Module.finrank ℝ V : ℝ) = ∑ l, n * ∑ i, ((b i).val l) ^ 2 := by
      rw [← mul_sum, sum_comm]
      simp [hb]
    _ ≤ ∑ _ : α, K := sum_le_sum fun l _ => hl l
    _ = _ := by simp [mul_comm]

/-- Uniform leverage for a frame bounds the number of independent coordinates. -/
theorem leverageLemma : LeverageLemma := by
  intro ι _ L z n K _ hK hframe h
  let T : Vec ι →ₗ[ℝ] EuclideanSpace ℝ L :=
    { toFun := fun a => WithLp.toLp 2 fun l : L => a ⬝ᵥ z l
      map_add' := fun a b => PiLp.ext fun l => add_dotProduct a b (z l)
      map_smul' := fun c a => PiLp.ext fun l => smul_dotProduct c a (z l) }
  have hinj : Function.Injective T := by
    refine (injective_iff_map_eq_zero T).mpr fun a ha => hframe a fun l hl => ?_
    exact congrArg (fun x : EuclideanSpace ℝ L => x ⟨l, hl⟩) ha
  have hrange : ∀ x : T.range, ∀ l : L, n * (x.val l) ^ 2 ≤ K * ‖x‖ ^ 2 := by
    rintro ⟨_, a, rfl⟩ l
    change n * (a ⬝ᵥ z l) ^ 2 ≤ K * ‖T a‖ ^ 2
    rw [EuclideanSpace.real_norm_sq_eq, univ_eq_attach]
    simpa only [sq_abs, ← sum_attach L] using! h a l l.property
  have hd := leverage_finrank T.range (zero_le_one.trans hK) hrange
  rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_pi, Fintype.card_coe] at hd
  exact hd

end
end Four

/-
# Sampling through a continuous aperture

Use two continuous ramps, one falling just inside the aperture and one falling
just outside it. Taking the minimum of the two weighted tests gives a lower
bound even for a signed test. The two ramps agree eventually off the boundary.
-/
namespace Four
noncomputable section
open Filter Topology MeasureTheory Finset

namespace Aperture

private def ramp (t : ℝ) : ℝ := min 1 (max 0 t)

private lemma ramp_zero {t : ℝ} (ht : t ≤ 0) : ramp t = 0 := by
  simp [ramp, max_eq_left ht]

private lemma ramp_one {t : ℝ} (ht : 1 ≤ t) : ramp t = 1 :=
  min_eq_left (ht.trans (le_max_right _ _))

/-- A continuous minorant of `v` times the indicator of `t ≥ 0`. -/
private def cut (v t : ℝ) : ℝ := min (v * ramp t) (v * ramp (t+1))

private lemma cut_inside (v : ℝ) {t : ℝ} (ht : 0 ≤ t) : cut v t ≤ v := by
  unfold cut
  rw [ramp_one (show 1 ≤ t + 1 by linarith), mul_one]
  exact min_le_right _ _

private lemma cut_outside (v : ℝ) {t : ℝ} (ht : t ≤ 0) : cut v t ≤ 0 := by
  unfold cut
  rw [ramp_zero ht, mul_zero]
  exact min_le_left _ _

private lemma cut_one (v : ℝ) {t : ℝ} (ht : 1 ≤ t) : cut v t = v := by
  simp only [cut, ramp_one ht, ramp_one (show 1 ≤ t + 1 by linarith), mul_one, min_self]

private lemma cut_zero (v : ℝ) {t : ℝ} (ht : t ≤ -1) : cut v t = 0 := by
  simp only [cut, ramp_zero (show t ≤ 0 by linarith), ramp_zero (show t + 1 ≤ 0 by linarith),
    mul_zero, min_self]

private lemma cut_norm (v t : ℝ) : ‖cut v t‖ ≤ ‖v‖ := by
  have h (x : ℝ) : |v * ramp x| ≤ |v| := by
    have hx : 0 ≤ ramp x := le_min zero_le_one (le_max_left _ _)
    rw [abs_mul, abs_of_nonneg hx]
    exact mul_le_of_le_one_right (abs_nonneg _) (min_le_left _ _)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_le]
  exact ⟨le_min (abs_le.mp (h t)).1 (abs_le.mp (h (t+1))).1,
    min_le_of_left_le (abs_le.mp (h t)).2⟩

private def region (q : Hue → ℝ) : Set Deck := {p | |p.2| ≤ q p.1}

private def lower (q : Hue → ℝ) (f : Deck → ℝ) (j : ℕ) (p : Deck) : ℝ :=
  cut (f p) (((j:ℝ)+1) * (q p.1 - |p.2|))

variable {q : Hue → ℝ} {f : Deck → ℝ}

private lemma cont_lower (hq : Aperture q) (hf : Continuous f) (j : ℕ) :
    Continuous (lower q f j) := by
  have h := hq.1
  unfold lower cut ramp
  fun_prop

private lemma lower_le (q : Hue → ℝ) (f : Deck → ℝ) (j : ℕ) (p : Deck) :
    lower q f j p ≤ (region q).indicator f p := by
  by_cases hp : p ∈ region q
  · rw [Set.indicator_of_mem hp]
    apply cut_inside
    exact mul_nonneg (by positivity) (sub_nonneg.mpr hp)
  · rw [Set.indicator_of_notMem hp]
    apply cut_outside
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr (le_of_not_ge hp))

private lemma lower_zero (hq : Aperture q) (f : Deck → ℝ) (j : ℕ) (p : Deck)
    (hp : 4 ≤ |p.2|) : lower q f j p = 0 := by
  have h : 1 ≤ ((j:ℝ)+1) * (|p.2| - q p.1) :=
    one_le_mul_of_one_le_of_one_le (by simp) (by linarith [(hq.2 p.1).2])
  apply cut_zero
  linarith

private lemma tendsto_lower (f : Deck → ℝ) (p : Deck) (hp : |p.2| ≠ q p.1) :
    Tendsto (fun j => lower q f j p) atTop (𝓝 ((region q).indicator f p)) := by
  have ht : Tendsto (fun j : ℕ => (j:ℝ) + 1) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  apply EventuallyEq.tendsto
  rcases lt_or_gt_of_ne hp with h | h
  · filter_upwards [(ht.atTop_mul_const (sub_pos.mpr h)).eventually (eventually_ge_atTop 1)]
      with j hj
    rw [Set.indicator_of_mem (show p ∈ region q from h.le)]
    exact cut_one _ hj
  · filter_upwards [(ht.atTop_mul_const (sub_pos.mpr h)).eventually (eventually_ge_atTop 1)]
      with j hj
    rw [Set.indicator_of_notMem (show p ∉ region q from h.not_ge)]
    apply cut_zero
    linarith

private lemma off_boundary (ν : Measure Hue) (hq : Aperture q) :
    ∀ᵐ p ∂ν.prod (volume : Measure ℝ), |p.2| ≠ q p.1 := by
  refine (Measure.ae_prod_iff_ae_ae ?_).mpr (Eventually.of_forall fun s => ?_)
  · exact (isOpen_ne_fun continuous_snd.abs (hq.1.comp continuous_fst)).measurableSet
  · filter_upwards [volume.ae_ne (q s), volume.ae_ne (-q s)] with b h₁ h₂
    exact fun h => ((abs_eq (zero_le_one.trans (hq.2 s).1)).mp h).elim h₁ h₂

private lemma lower_integrals (ν : Measure Hue) [IsFiniteMeasure ν] (hq : Aperture q)
    (hf : Continuous f) :
    Tendsto (fun j => ∫ s, ∫ b, lower q f j (s,b) ∂volume ∂ν) atTop
      (𝓝 (∫ p, f p ∂chamber ν q)) := by
  let K : Set Deck := Set.univ ×ˢ Set.Icc (-4:ℝ) 4
  let B := K.indicator (fun p => ‖f p‖)
  have hK : IsCompact K := isCompact_univ.prod isCompact_Icc
  have hB : Integrable B (ν.prod (volume : Measure ℝ)) :=
    (hf.norm.continuousOn.integrableOn_compact hK).integrable_indicator hK.measurableSet
  have hb (j : ℕ) : ∀ᵐ p ∂ν.prod (volume : Measure ℝ), ‖lower q f j p‖ ≤ B p := by
    refine Eventually.of_forall fun p => ?_
    by_cases hp : p ∈ K
    · rw [show B p = ‖f p‖ from Set.indicator_of_mem hp _]
      exact cut_norm _ _
    · have h : 4 ≤ |p.2| := le_of_not_ge fun h => hp ⟨Set.mem_univ _, abs_le.mp h⟩
      rw [show B p = 0 from Set.indicator_of_notMem hp _, lower_zero hq f j p h, norm_zero]
  have hm (j : ℕ) : AEStronglyMeasurable (lower q f j) (ν.prod volume) :=
    (cont_lower hq hf j).aestronglyMeasurable
  have heq (j : ℕ) := integral_prod _ (hB.mono' (hm j) (hb j))
  simp_rw [← heq]
  have hr : MeasurableSet (region q) :=
    (isClosed_le continuous_snd.abs (hq.1.comp continuous_fst)).measurableSet
  change Tendsto _ atTop (𝓝 (∫ p in region q, f p ∂ν.prod volume))
  rw [← integral_indicator hr]
  refine tendsto_integral_of_dominated_convergence B hm hB hb ?_
  filter_upwards [off_boundary ν hq] with p hp
  exact tendsto_lower f p hp

variable {g : ℝ} {x : Scene g}

/-- For positive scales the hard test already vanishes on all the additional
wires of the larger window used by the continuous approximations. -/
private lemma sum_indicator (hx : x.Fine) (hq : Aperture q) (f : Deck → ℝ)
    {n : ℕ} (hn : 0 < n) :
    (∑ l ∈ x.win (4*(n:ℝ)), (region q).indicator f (Scene.dataAt n l)) =
      ∑ l ∈ (x.win (3*(n:ℝ))).filter (fun l => |l.b| ≤ (n:ℝ)*q l.hue),
        f (Scene.dataAt n l) := by
  classical
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr hn
  calc
    _ = ∑ l ∈ (x.win (4*(n:ℝ))).filter (fun l => |l.b| ≤ (n:ℝ)*q l.hue),
        f (Scene.dataAt n l) := by
      rw [sum_filter]
      refine sum_congr rfl fun l _ => ?_
      have h : Scene.dataAt n l ∈ region q ↔ |l.b| ≤ (n:ℝ)*q l.hue := by
        change |l.b / (n:ℝ)| ≤ q l.hue ↔ _
        rw [abs_div, abs_of_pos hn', div_le_iff₀ hn', mul_comm]
      simp only [Set.indicator_apply, h]
    _ = _ := by
      refine sum_congr ?_ fun _ _ => rfl
      ext l
      simp only [mem_filter, hx.mem]
      constructor
      · rintro ⟨⟨hl, _⟩, hb⟩
        refine ⟨⟨hl, hb.trans ?_⟩, hb⟩
        rw [mul_comm (3:ℝ)]
        exact mul_le_mul_of_nonneg_left (hq.2 l.hue).2 hn'.le
      · rintro ⟨⟨hl, hb⟩, hg⟩
        exact ⟨⟨hl, hb.trans (mul_le_mul_of_nonneg_right (by norm_num) hn'.le)⟩, hg⟩

private lemma eventually_lower {ν : Measure Hue} [IsFiniteMeasure ν] (hx : x.Fine)
    (law : x.LawOfLines ν) (hq : Aperture q) (hf : Continuous f) {a : ℝ}
    (ha : a < ∫ p, f p ∂chamber ν q) :
    ∀ᶠ n : ℕ in atTop, a < (∑ l ∈ (x.win (3*(n:ℝ))).filter
      (fun l => |l.b| ≤ (n:ℝ)*q l.hue), f (Scene.dataAt n l)) / (n:ℝ) := by
  obtain ⟨j, hj⟩ := ((tendsto_order.mp (lower_integrals ν hq hf)).1 a ha).exists
  have hlim := law 4 (lower q f j) (cont_lower hq hf j) (by
    intro s b hb
    exact lower_zero hq f j (s,b) (by simpa only [Nat.cast_ofNat] using hb))
  simp only [Nat.cast_ofNat] at hlim
  filter_upwards [(tendsto_order.mp hlim).1 a hj, eventually_gt_atTop (0:ℕ)] with n h hn
  refine lt_of_lt_of_le h ?_
  rw [← sum_indicator hx hq f hn]
  exact div_le_div_of_nonneg_right (sum_le_sum fun l _ => lower_le q f j _) (Nat.cast_nonneg n)

end Aperture

/-- A continuous aperture cuts the line law down to the corresponding chamber. -/
theorem apertureLemma : ApertureLemma := by
  intro g x ν _ hx law q hq f hf
  refine tendsto_order.mpr ⟨fun a ha => Aperture.eventually_lower hx law hq hf ha, ?_⟩
  intro a ha
  have h : -a < ∫ p, -f p ∂chamber ν q := by
    rw [integral_neg]
    exact neg_lt_neg ha
  simpa only [Pi.neg_apply, sum_neg_distrib, neg_div, neg_lt_neg_iff] using
    Aperture.eventually_lower hx law hq hf.neg h

end
end Four

/- Integrals on aperture chambers and the limiting sample of a core of lines. -/
namespace Four
noncomputable section
open MeasureTheory Filter Topology Finset

private lemma compact_band : IsCompact (Set.univ ×ˢ Set.Icc (-3:ℝ) 3 : Set Deck) :=
  isCompact_univ.prod isCompact_Icc

private lemma chamber_compact {q : Hue → ℝ} (hq : Aperture q) :
    IsCompact {p : Deck | |p.2| ≤ q p.1} :=
  compact_band.of_isClosed_subset (isClosed_le continuous_snd.abs (hq.1.comp continuous_fst))
    fun p hp => ⟨Set.mem_univ _, abs_le.mp (le_trans hp (hq.2 p.1).2)⟩

lemma chamber_integrable {ν : Measure Hue} [IsFiniteMeasure ν] {q : Hue → ℝ}
    (hq : Aperture q) {f : Deck → ℝ} (hf : Continuous f) :
    Integrable f (chamber ν q) := by
  change IntegrableOn f {p : Deck | |p.2| ≤ q p.1} (ν.prod volume)
  exact hf.continuousOn.integrableOn_compact (chamber_compact hq)

/-- The vertical sections of a chamber are the closed intervals prescribed by `q`. -/
lemma chamber_integral {ν : Measure Hue} [IsFiniteMeasure ν] {q : Hue → ℝ}
    (hq : Aperture q) {f : Deck → ℝ} (hf : Continuous f) :
    (∫ p, f p ∂chamber ν q) = ∫ s, ∫ b in Set.Icc (-(q s)) (q s), f (s,b) ∂volume ∂ν := by
  have hm := (chamber_compact hq).measurableSet
  have hi : IntegrableOn f {p : Deck | |p.2| ≤ q p.1} (ν.prod volume) := chamber_integrable hq hf
  unfold chamber
  rw [← integral_indicator hm, integral_prod _ (hi.integrable_indicator hm)]
  congr 1
  funext s
  rw [← integral_indicator measurableSet_Icc]
  congr 1
  funext b
  simp only [Set.indicator_apply, Set.mem_ofPred_eq, abs_le, Set.mem_Icc]

lemma chamber_le {ν : Measure Hue} [IsFiniteMeasure ν] {q : Hue → ℝ}
    (hq : Aperture q) : (∫ _p, (1:ℝ) ∂chamber ν q) ≤ 6 * ν.real Set.univ := by
  rw [chamber_integral hq continuous_const]
  calc
    _ ≤ ∫ _s, (6:ℝ) ∂ν := by
      refine integral_mono_of_nonneg ?_ (integrable_const _) ?_
      · exact Eventually.of_forall fun _ => integral_nonneg fun _ => zero_le_one
      · refine Eventually.of_forall fun s => ?_
        simp only [setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Icc]
        exact max_le (by linarith [(hq.2 s).2]) (by norm_num)
    _ = _ := by rw [integral_const, smul_eq_mul, mul_comm]

/-- Both endpoints of each vertical section are Lebesgue-null. -/
lemma chamber_open {ν : Measure Hue} [IsFiniteMeasure ν] {q : Hue → ℝ}
    (hq : Aperture q) : ∀ᵐ p ∂chamber ν q, |p.2| < q p.1 := by
  have hne : ∀ᵐ p ∂ν.prod (volume : Measure ℝ), |p.2| ≠ q p.1 := by
    refine (Measure.ae_prod_iff_ae_ae ?_).mpr (Eventually.of_forall fun s => ?_)
    · exact (isOpen_ne_fun continuous_snd.abs (hq.1.comp continuous_fst)).measurableSet
    · filter_upwards [volume.ae_ne (q s), volume.ae_ne (-q s)] with b h₁ h₂
      exact fun h => ((abs_eq (zero_le_one.trans (hq.2 s).1)).mp h).elim h₁ h₂
  exact (ae_restrict_iff' (chamber_compact hq).measurableSet).mpr
    (hne.mono fun _ h hp => lt_of_le_of_ne hp h)

/-- Passing from the hull window to a core loses only a vanishing fraction
of the normalized sum, since all the tests are bounded on the sampled band. -/
theorem coreSampleLemma : CoreSampleLemma := by
  classical
  intro g c x ν _ L hx hl hc f hf
  have hz : Sampled (chamber ν hull) x.zone := apertureLemma hx hl hull aperture_hull
  obtain ⟨B, hB, hb⟩ := (compact_band.image hf).isBounded.exists_pos_norm_le
  refine (hz f hf).congr_dist (Metric.tendsto_nhds.mpr fun ε hε => ?_)
  filter_upwards [hc.loss (ε / 2 / B) (by positivity), eventually_gt_atTop 0] with n hcard hn
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr hn
  simp only [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg dist_nonneg]
  rw [Real.dist_eq, ← sub_div, ← sum_sdiff_eq_sub (hc.sub n), abs_div, abs_of_pos hn',
    div_lt_iff₀ hn']
  refine lt_of_le_of_lt (abs_sum_le_sum_abs _ _) ?_
  calc
    _ ≤ ∑ _l ∈ x.zone n \ L n, B := by
      refine sum_le_sum fun l hl => ?_
      rw [← Real.norm_eq_abs]
      refine hb _ (Set.mem_image_of_mem f ⟨Set.mem_univ _, abs_le.mp ?_⟩)
      change |l.b / (n:ℝ)| ≤ 3
      rw [abs_div, abs_of_pos hn', div_le_iff₀ hn']
      exact (hx.mem.mp (mem_filter.mp (mem_sdiff.mp hl).1).1).2
    _ = ((x.zone n \ L n).card : ℝ) * B := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ε / 2 / B * n * B := mul_le_mul_of_nonneg_right hcard hB.le
    _ = ε / 2 * n := by rw [mul_right_comm, div_mul_cancel₀ _ hB.ne']
    _ < ε * n := mul_lt_mul_of_pos_right (half_lt_self hε) hn'

end
end Four

/- Eventual independence of continuous coordinates on samples of a chamber. -/
namespace Four
noncomputable section
open Filter Topology MeasureTheory Finset

/-- A continuous function vanishing almost everywhere in a chamber vanishes throughout
almost every open vertical section. -/
theorem chamber_zero {ν : Measure Hue} [IsFiniteMeasure ν] {q : Hue → ℝ} (hq : Aperture q)
    {f : Deck → ℝ} (hf : Continuous f) (h : ∀ᵐ p ∂chamber ν q, f p = 0) :
    ∀ᵐ s ∂ν, ∀ b : ℝ, |b| < q s → f (s,b) = 0 := by
  have hm : MeasurableSet {p : Deck | |p.2| ≤ q p.1} :=
    (isClosed_le continuous_snd.abs (hq.1.comp continuous_fst)).measurableSet
  unfold chamber at h
  filter_upwards [Measure.ae_ae_of_ae_prod ((ae_restrict_iff' hm).mp h)] with s hs
  have he : (fun b => f (s,b)) =ᵐ[volume.restrict (Set.Ioo (-q s) (q s))] fun _ => 0 := by
    rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
    exact hs.mono fun b hb hlt => hb (abs_lt.mpr hlt).le
  have hc : Continuous (fun b => f (s,b)) := hf.comp (continuous_const.prodMk continuous_id)
  intro b hb
  exact Measure.eqOn_Ioo_of_ae_eq volume he hc.continuousOn continuous_const.continuousOn
    (abs_lt.mp hb)

private lemma integrable_chamber {ν : Measure Hue} [IsFiniteMeasure ν] {q : Hue → ℝ}
    (hq : Aperture q) {f : Deck → ℝ} (hf : Continuous f) : Integrable f (chamber ν q) := by
  have hK : IsCompact (Set.univ ×ˢ Set.Icc (-3:ℝ) 3 : Set Deck) :=
    isCompact_univ.prod isCompact_Icc
  change IntegrableOn f {p : Deck | |p.2| ≤ q p.1} (ν.prod volume)
  exact (hf.continuousOn.integrableOn_compact hK).mono_set fun p hp =>
    ⟨Set.mem_univ _, abs_le.mp (le_trans hp (hq.2 p.1).2)⟩

private lemma chamber_zero_of_integral_sq {ν : Measure Hue} [IsFiniteMeasure ν] {q : Hue → ℝ}
    (hq : Aperture q) {f : Deck → ℝ} (hf : Continuous f)
    (h : ∫ p, f p ^ 2 ∂chamber ν q = 0) :
    ∀ᵐ s ∂ν, ∀ b : ℝ, |b| < 1 → f (s,b) = 0 := by
  have hz := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _)
    (integrable_chamber hq (hf.pow 2))).mp h
  have he : ∀ᵐ p ∂chamber ν q, f p = 0 := hz.mono fun _ hp => sq_eq_zero_iff.mp hp
  filter_upwards [chamber_zero hq hf he] with s hs b hb
  exact hs b (hb.trans_le (hq.2 s).1)

/-- Pass an annihilating relation to the limit after pairing with a fixed test `g`.
Only the coefficients vary, so it suffices to sample the finitely many tests `zᵢ * g`. -/
private lemma integral_dot_mul_eq_zero {ι : Type} [Fintype ι] {ν : Measure Hue} [IsFiniteMeasure ν]
    {L : ℕ → Finset Wire} {q : Hue → ℝ} (hq : Aperture q) (hs : Sampled (chamber ν q) L)
    {z : Deck → Vec ι} (hz : Continuous z) {n : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    {u : ℕ → Vec ι} {a : Vec ι} (hu : Tendsto u atTop (𝓝 a))
    (hvan : ∀ j, ∀ l ∈ L (n j), u j ⬝ᵥ z (Scene.dataAt (n j) l) = 0)
    {g : Deck → ℝ} (hg : Continuous g) :
    ∫ p, (a ⬝ᵥ z p) * g p ∂chamber ν q = 0 := by
  let f (i : ι) (p : Deck) := z p i * g p
  have hf (i : ι) : Continuous (f i) := ((continuous_apply i).comp hz).mul hg
  have he (v : Vec ι) (p : Deck) : (v ⬝ᵥ z p) * g p = ∑ i, v i * f i p := by
    simp only [dotProduct, sum_mul, f, mul_assoc]
  have ht : Tendsto (fun j => ∑ i, u j i *
      ((∑ l ∈ L (n j), f i (Scene.dataAt (n j) l)) / (n j : ℝ))) atTop
      (𝓝 (∑ i, a i * ∫ p, f i p ∂chamber ν q)) := by
    refine tendsto_finsetSum _ fun i _ => ?_
    exact (tendsto_pi_nhds.mp hu i).mul ((hs _ (hf i)).comp hn)
  simp_rw [he]
  rw [integral_finsetSum _ (f := fun i p => a i * f i p)
    (fun i _ => (integrable_chamber hq (hf i)).const_mul (a i))]
  simp_rw [integral_const_mul]
  refine tendsto_nhds_unique_of_eventuallyEq ht tendsto_const_nhds ?_
  refine Eventually.of_forall fun j => ?_
  simp only [← mul_div_assoc, mul_sum, ← sum_div]
  rw [sum_comm]
  simp_rw [← he]
  rw [sum_eq_zero (fun l hl => mul_eq_zero_of_left (hvan j l hl) _), zero_div]

/-- If no nonzero relation holds on almost all unit sections, then eventually no nonzero
relation holds on the sample. -/
theorem sampleRankLemma : SampleRankLemma := by
  intro ι _ ν _ L q hq hs z hz hfull
  unfold FrameOn
  by_contra! h
  obtain ⟨n, hn, hbad⟩ := extraction_of_frequently_atTop h
  have hunit (j : ℕ) : ∃ a ∈ Metric.sphere (0 : Vec ι) 1,
      ∀ l ∈ L (n j), a ⬝ᵥ z (Scene.dataAt (n j) l) = 0 := by
    obtain ⟨a, ha, hne⟩ := hbad j
    refine ⟨‖a‖⁻¹ • a, mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm (𝕜 := ℝ) hne),
      fun l hl => ?_⟩
    rw [smul_dotProduct, ha l hl, smul_zero]
  choose u hu hv using hunit
  obtain ⟨a, ha, φ, hφ, ht⟩ := (isCompact_sphere _ _).tendsto_subseq hu
  have hc : Continuous (fun p => a ⬝ᵥ z p) := continuous_const.dotProduct hz
  have ha0 : a = 0 := by
    apply hfull
    apply chamber_zero_of_integral_sq hq hc
    simp_rw [pow_two]
    exact integral_dot_mul_eq_zero hq hs hz (hn.comp hφ).tendsto_atTop ht
      (fun j => hv (φ j)) hc
  simp [ha0] at ha

end
end Four

/- Almost-everywhere palette identities and the two basic affine coordinates. -/
namespace Four.Scene
noncomputable section
open Filter MeasureTheory

variable {g a : ℝ} {μ : Law g}

private lemma read_abs_nonneg (f : Hue → ℝ) (x : Scene g) :
    0 ≤ read (fun s => |f s|) x := by
  unfold read
  split
  · exact Finset.sum_nonneg fun _ _ => mul_nonneg (tent_nn _) (abs_nonneg _)
  · exact le_rfl

private lemma zero_of_read_abs {x : Scene g} (hx : x.Fine) {f : Hue → ℝ}
    (h : read (fun s => |f s|) x = 0) {l : Wire} (hl : l ∈ x.lines) (hb : |l.b| < 1) :
    f l.hue = 0 := by
  rw [read, if_pos hx] at h
  have hn (k : Wire) (_ : k ∈ x.win 1) : 0 ≤ tent k.b * |f k.hue| :=
    mul_nonneg (tent_nn _) (abs_nonneg _)
  have hz := (Finset.sum_eq_zero_iff_of_nonneg hn).mp h l (hx.mem.mpr ⟨hl, hb.le⟩)
  have ht : 0 < tent l.b := lt_max_of_lt_right (sub_pos.mpr hb)
  exact abs_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left ht.ne')

/-- A continuous palette identity holds precisely when almost every scene satisfies
it on every wire, including those outside the central window. -/
theorem palette_zero (hi : μ ∈ Invar g) (hs : Spend μ a) {f : Hue → ℝ} (hf : Continuous f) :
    (∀ᵐ s ∂palette μ, f s = 0) ↔ ∀ᵐ x ∂(μ : Measure (Scene g)), ∀ l ∈ x.lines, f l.hue = 0 := by
  have hp : Integrable (fun s => |f s|) (palette μ) :=
    hf.abs.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hr : Integrable (read (fun s => |f s|)) (μ : Measure (Scene g)) :=
    integrable_read (hs.integrable hi) ⟨_, hf.abs⟩
  have hz := integral_eq_zero_iff_of_nonneg (fun s => abs_nonneg (f s)) hp
  rw [palette_colors (hs.integrable hi) _ hf.abs,
    integral_eq_zero_iff_of_nonneg (read_abs_nonneg f) hr] at hz
  simp only [EventuallyEq, Pi.zero_apply, abs_eq_zero] at hz
  rw [← hz]
  constructor
  · intro h
    -- Take all vertical translates simultaneously, then center the chosen wire.
    have hshift : ∀ᵐ x ∂(μ : Measure (Scene g)), ∀ k : ℤ,
        read (fun s => |f s|) ((act g).shift (0, k) x) = 0 :=
      ae_all_iff.mpr fun k => (hi (0, k)).quasiMeasurePreserving.ae h
    filter_upwards [hs.fine hi, hshift] with x hx hxshift l hl
    let j : Z := (0, round l.b)
    have hm : l.move j ∈ ((act g).shift j x).lines := by
      rw [lines_shift]
      exact ⟨l, hl, rfl⟩
    have hb : |(l.move j).b| < 1 := by
      simpa [j, Wire.b, Wire.move, Wire.off, up] using
        (abs_sub_round l.b).trans_lt (by norm_num : (1 : ℝ) / 2 < 1)
    exact zero_of_read_abs (l := l.move j) (hx.shift j) (hxshift (round l.b)) hm hb
  · intro h
    filter_upwards [hs.fine hi, h] with x hx hz'
    rw [read, if_pos hx]
    refine Finset.sum_eq_zero fun l hl => ?_
    rw [hz' l (hx.mem.mp hl).1, abs_zero, mul_zero]

lemma Best.velocities {r : ℝ} (h : Best μ r) (hg : 0 < g) :
    ∀ A B : ℝ, (∀ᵐ s ∂palette μ, A + B*s.v = 0) → A = 0 ∧ B = 0 := by
  intro A B hab
  have hf : Continuous (fun s : Hue => A + B * s.v) :=
    continuous_const.add (continuous_const.mul cont_vel)
  have hz := (palette_zero h.ext.1 h.spend hf).mp hab
  by_contra hne
  apply h.pos.ne'
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hz] with x hx
  change x.event = 0
  refine if_neg fun hl => ?_
  apply hne
  have hv : (x.line 0 0).v < (x.line 0 1).v :=
    (lt_add_of_pos_right _ hg).trans_le (x.gap (x.line_mem hl 0) (x.line_mem hl 1)
      (show (0 : Slot) < 1 by decide))
  have he (k : Slot) : A + B * (x.line 0 k).v = 0 := hx _ (x.line_mem hl k)
  have heq : B * (x.line 0 0).v = B * (x.line 0 1).v :=
    add_left_cancel ((he 0).trans (he 1).symm)
  have hB : B = 0 := by
    by_contra hB
    exact hv.ne (mul_left_cancel₀ hB heq)
  exact ⟨by simpa [hB] using he 0, hB⟩

lemma Best.trivial {r : ℝ} (h : Best μ r) (hg : 0 < g) : BasisLaw μ 0 := by
  constructor
  · refine Eventually.of_forall fun x j i _ => ?_
    rcases j with _ | (_ | k)
    · exact ⟨1, 0, fun _ => by simp⟩
    · exact ⟨0, 1, fun _ => by simp [vel]⟩
    · exact Fin.elim0 k
  · intro u hu
    have hz : ∀ᵐ s ∂palette μ, u none + u (some none) * s.v = 0 := by
      filter_upwards [hu] with s hs
      simpa only [dotProduct, Axis, Fintype.sum_option, Fintype.sum_empty, zed_one, zed_v,
        mul_one, add_zero] using hs
    obtain ⟨h₁, h₂⟩ := h.velocities hg _ _ hz
    funext j
    rcases j with _ | (_ | k)
    · exact h₁
    · exact h₂
    · exact Fin.elim0 k

end
end Four.Scene

/- Bounding the number of independent affine coordinates by sampling a crowded core. -/
namespace Four.Scene
noncomputable section
open Filter Topology MeasureTheory Finset

/-- Every linear combination of fitting coordinates is again affine on live pencils. -/
lemma Fits.dot {g : ℝ} {x : Scene g} {d : ℕ} (h : Fits d x) (a : Vec (Axis d)) :
    Pencil (fun s => a ⬝ᵥ zed d s) x := by
  intro i hi
  choose b c he using fun j => h j i hi
  dsimp only at he
  refine ⟨a ⬝ᵥ b, a ⬝ᵥ c, fun k => ?_⟩
  unfold dotProduct
  rw [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [he j k]
  ring

private lemma sampled_frame {d : ℕ} {ν : Measure Hue} [IsFiniteMeasure ν]
    {L : ℕ → Finset Wire} (hf : Full ν (zed d)) (hs : Sampled (chamber ν hull) L) :
    ∀ᶠ n : ℕ in atTop, FrameOn (L n) (fun l => zed d l.hue) := by
  refine sampleRankLemma aperture_hull hs (fun p : Deck => zed d p.1)
    ((cont_zed d).comp continuous_fst) ?_
  intro a ha
  exact hf a (ha.mono fun _ h => h 0 (by simp))

private lemma Best.palette_bound {g r : ℝ} {μ : Law g} (hm : Best μ r) (hr : Price g r) :
    (palette μ).real Set.univ ≤ 1 / r := by
  have he : (palette μ).real Set.univ = density μ / r := by
    rw [← hr.fee_eq hm]
    simpa [fee] using palette_colors (hm.spend.integrable hm.ext.1) (fun _ => 1) continuous_const
  rw [he]
  exact div_le_div_of_nonneg_right (density_le_one μ) hr.pos.le

/-- Interpolation bounds the contribution of each wire for every linear combination.
On a spanning core, leverage then bounds the dimension by the scaled wire count. -/
private lemma basis_bound (hs : CoreSampleLemma) {g r : ℝ} (hg : 0 < g) (hr : Price g r) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {μ : Law g} {d : ℕ}, Best μ r → BasisLaw μ d →
      (d : ℝ) ≤ K * ∫ _p, (1 : ℝ) ∂chamber (palette μ) hull := by
  classical
  obtain ⟨c, hc, hcore⟩ := cores hg hr
  obtain ⟨K, hK, hint⟩ := interpLemma g c hg hc
  refine ⟨K, zero_le_one.trans hK, ?_⟩
  intro μ d hm hb
  obtain ⟨x, hx, hfit⟩ := ((typical_ae hm.ext hm.spend).and hb.fits).exists
  obtain ⟨L, hL⟩ := hcore hm hx
  have hsamp := hs hx.1 (hx.law hm.ext.1 hm.spend) hL
  have hlim := hsamp (fun _ => 1) continuous_const
  simp only [sum_const, nsmul_eq_mul, mul_one] at hlim
  have hdim : d ≤ Fintype.card (Axis d) := by
    simp only [Axis, Fintype.card_option, Fintype.card_fin]
    omega
  refine (Nat.cast_le.mpr hdim).trans (ge_of_tendsto (hlim.const_mul K) ?_)
  filter_upwards [eventually_gt_atTop (0 : ℕ), hL.many, sampled_frame hb.full hsamp]
    with n hn hcrowd hframe
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [← mul_div_assoc, le_div_iff₀' hn']
  refine leverageLemma hn' hK hframe ?_
  intro a l hl
  let U : Wire → P := fun m => (0, a ⬝ᵥ zed d m.hue)
  have hmot : x.Motion n (L n) U := by
    intro i hi
    have hlive : x.live i := (mem_filter.mp hi).2.1
    simpa only [U, mul_zero, add_zero] using hfit.dot a i hlive
  simpa [U, Prod.norm_def, Real.norm_eq_abs] using hint x n hn (L n) hcrowd U hmot l hl

/-- Choose the largest attainable number of extra coordinates among the chosen laws. -/
theorem maxLemma (hs : CoreSampleLemma)
    (hl : ∀ {ν : Measure Hue} [IsFiniteMeasure ν] {q : Hue → ℝ}, Aperture q →
      (∫ _p, (1 : ℝ) ∂chamber ν q) ≤ 6 * ν.real Set.univ) : MaxLemma := by
  intro hdense
  obtain ⟨g, r, hg, hr, μ, hμ⟩ := price hdense
  obtain ⟨K, hK, hbound⟩ := basis_bound hs hg hr
  let S := {d : ℕ | ∃ ν : Law g, Chosen ν r ∧ BasisLaw ν d}
  have hne : S.Nonempty := ⟨0, μ, hμ, hμ.toBest.trivial hg⟩
  have hbd : BddAbove S := by
    obtain ⟨N, hN⟩ := exists_nat_ge (K * (6 * (1 / r)))
    refine ⟨N, ?_⟩
    rintro d ⟨ν, hν, hb⟩
    apply (Nat.cast_le (α := ℝ)).mp
    refine (hbound hν.toBest hb).trans (le_trans ?_ hN)
    apply mul_le_mul_of_nonneg_left _ hK
    exact (hl aperture_hull).trans (mul_le_mul_of_nonneg_left
      (hν.toBest.palette_bound hr) (by norm_num))
  obtain ⟨ν, hν, hb⟩ := Nat.sSup_mem hne hbd
  refine ⟨g, r, sSup S, ν, hg, hr, hν, hb, ?_⟩
  intro ρ d hρ ha
  exact le_csSup hbd (show d ∈ S from ⟨ρ, hρ, ha⟩)

end
end Four.Scene
