import Submission.Labels

/-!
# Stationary extensions and balance identities

Maximize the number of independent affine labels, and freeze unused coordinates. An
extra affine label on an extreme extension is now a linear combination of the retained
ones. Dual linear probes express the resulting constraints as identities of line and
crossing expectations. Pass the identities to arbitrary invariant extensions using a
compact face and approximation by finite observations.
-/

/- Invariant extensions by one more incidence-linear coordinate. -/
namespace Four
noncomputable section
open Filter Topology MeasureTheory Finset

def blank : I1 := ⟨0,by constructor <;> norm_num⟩

def clear (d : ℕ) (s : Hue) : Hue := (s.k, s.2.1, fun i => if i < d then s.tag i else blank)
def extra (d : ℕ) (s : Hue) : ℝ := s.tag d
@[fun_prop] lemma cont_extra (d : ℕ) : Continuous (extra d) := cont_tag d
@[fun_prop] lemma cont_clear (d : ℕ) : Continuous (clear d) := by
  refine continuous_fst.prodMk (continuous_snd.fst.prodMk (continuous_pi fun i => ?_))
  by_cases h : i < d
  · simp only [h, if_true]; exact (continuous_apply i).comp continuous_snd.snd
  · simp only [h, if_false]; exact continuous_const
@[simp] lemma clear_clear (d : ℕ) (s : Hue) : clear d (clear d s) = clear d s := by
  simp [clear,Hue.tag,Hue.k]
  funext i; split <;> rfl
@[simp] lemma zed_clear (d : ℕ) (s : Hue) : zed d (clear d s) = zed d s := by
  funext i
  rcases i with _|(_|i)
  · rfl
  · rfl
  · simp [clear, Hue.tag, i.isLt]

/-- A test for affinity, continuous even if velocities coincide. -/
def flaw (v f : Slot → ℝ) (k : Slot) : ℝ :=
  (v 1 - v 0) * (f k - f 0) - (v k - v 0) * (f 1 - f 0)

namespace Scene
variable {g r : ℝ}

def flush (d : ℕ) (x : Scene g) : Scene g := x.dye (fun l => (clear d l.hue).tag)
@[fun_prop] lemma cont_flush (d : ℕ) : Continuous (flush (g := g) d) :=
  cont_dye (((cont_clear d).comp continuous_fst).snd.snd)
@[simp] lemma flush_live (d : ℕ) (x : Scene g) (i : Z) : (flush d x).live i ↔ x.live i :=
  dye_live ..
@[simp] lemma flush_hue (d : ℕ) (x : Scene g) (i : Z) (k : Slot) :
    ((flush d x).line i k).hue = clear d (x.line i k).hue := by rw [flush,dye_line]; rfl

/-- A factor relation used to fix the original coordinates. -/
def Projects (μ : Law g) (d : ℕ) (ν : Law g) :=
  MeasurePreserving (flush d) (ν : Measure (Scene g)) (μ : Measure (Scene g))

def Frozen (μ : Law g) (d : ℕ) := Projects μ d μ

def fault (d : ℕ) (x : Scene g) := if x.live 0 then
  ∑ k, |flaw (x.vel 0) (fun j => extra d (x.line 0 j).hue) k| else 0

def fiber (μ : Law g) (d : ℕ) : Set (Law g) := {ν | ν ∈ Invar g ∧ Projects μ d ν ∧
  (∫ x, fault d x ∂(ν : Measure (Scene g))) = 0}

def BaseLemma := DenseSpaced → ∃ (g r : ℝ) (d : ℕ) (μ : Law g),
  0 < g ∧ Price g r ∧ Maximal μ r d ∧ Frozen μ d

def FirmLemma := ∀ {g r : ℝ} {μ : Law g} {d : ℕ}, 0 < g → Maximal μ r d →
  ∀ ν ∈ fiber μ d, Extremal (Invar g) ν →
    ∃ a : Vec (Axis d), ∀ᵐ s ∂palette ν, extra d s = a ⬝ᵥ zed d s

end Scene

/-- Dual tests recovering coefficient vectors on the full measure and on each
complement of one slot. -/
structure Duals (d : ℕ) (ν : Measure Hue) where
  D : Hue → Vec (Axis d)
  J : Duo → ℝ
  cd : Continuous D
  cj : Continuous J
  d_spec : ∀ (a : Vec (Axis d)) (j : Axis d),
    (∫ s, D s j * (a ⬝ᵥ zed d s) ∂ν) = a j
  j_spec : ∀ (a : Vec (Axis d)) (s : Hue),
    (∫ t, mask s t * (J (s,t) * (a ⬝ᵥ zed d t)) ∂ν) = a ⬝ᵥ zed d s

def DualLemma := ∀ {g r : ℝ} {μ : Scene.Law g} {d : ℕ}, 0 < g → Scene.Maximal μ r d →
  Nonempty (Duals d (Scene.palette μ))

end
end Four

/- Forgetting the higher tags is an equivariant projection. It preserves the
incidence scores and the affine constraints on the retained coordinates. -/
namespace Four.Scene
noncomputable section
open MeasureTheory Filter Topology

variable {g r : ℝ} {μ ν : Law g} {d : ℕ}

lemma flush_shift (d : ℕ) (j : Z) (x : Scene g) :
    flush d ((act g).shift j x) = (act g).shift j (flush d x) :=
  Subtype.ext (dye_roll (x := x) (y := (act g).shift j x) j rfl
    (fun l => (clear d l.hue).tag))

@[simp] lemma flush_flush (d : ℕ) (x : Scene g) : flush d (flush d x) = flush d x := by
  apply Subtype.ext
  funext i
  refine Prod.ext rfl (Prod.ext rfl (funext fun k => Prod.ext (Prod.ext rfl ?_) rfl))
  exact congrArg Hue.tag (clear_clear d (x.line i k).hue)

@[simp] lemma flush_event (d : ℕ) (x : Scene g) : event (flush d x) = event x := rfl

private def clearWire (d : ℕ) (l : Wire) : Wire := l.tint (clear d l.hue).tag

-- Retagging does not identify distinct wires of the same scene.
private lemma clearWire_inj (d : ℕ) (x : Scene g) : Set.InjOn (clearWire d) x.lines :=
  x.tint_inj (fun l => (clear d l.hue).tag)

private lemma sum_patch_flush (d : ℕ) (x : Scene g) (s : Finset Z) (F : Wire → ℝ) :
    ∑ l ∈ (flush d x).patch s, F l = ∑ l ∈ x.patch s, F (clearWire d l) := by
  classical
  have hp : (flush d x).patch s = (x.patch s).image (clearWire d) := by
    ext l
    rw [mem_patch, Finset.mem_image]
    constructor
    · rintro ⟨i, hi, ha, k, rfl⟩
      exact ⟨x.line i k, x.mem_patch.mpr ⟨i, hi, ha, k, rfl⟩, rfl⟩
    · rintro ⟨l, hl, rfl⟩
      obtain ⟨i, hi, ha, k, rfl⟩ := x.mem_patch.mp hl
      exact ⟨i, hi, ha, k, rfl⟩
  rw [hp, Finset.sum_image ((clearWire_inj d x).mono (x.patch_sub s))]

@[simp] lemma flush_bill (d : ℕ) (x : Scene g) (n : ℕ) : bill n (flush d x) = bill n x :=
  sum_patch_flush d x (sq n) (fun l => tent l.b)

@[simp] lemma flush_pair (d : ℕ) (x : Scene g) (n : ℕ) :
    pairPatch (fun _ => 1) n (flush d x) = pairPatch (fun _ => 1) n x := by
  simp only [pairPatch, sum_patch_flush]
  rfl

private lemma flush_fine (d : ℕ) (x : Scene g) : (flush d x).Fine ↔ x.Fine := by
  simp only [Fine, ← flush_shift, flush_bill]

private lemma sum_win_flush (d : ℕ) (x : Scene g) (hx : x.Fine) (R : ℝ) (F : Wire → ℝ) :
    ∑ l ∈ (flush d x).win R, F l = ∑ l ∈ x.win R, F (clearWire d l) := by
  classical
  have hl : (flush d x).lines = clearWire d '' x.lines :=
    x.lines_dye (fun l => (clear d l.hue).tag)
  have hw : (flush d x).win R = (x.win R).image (clearWire d) := by
    ext l
    rw [((flush_fine d x).mpr hx).mem, hl, Finset.mem_image]
    constructor
    · rintro ⟨⟨m, hm, rfl⟩, hb⟩
      exact ⟨m, hx.mem.mpr ⟨hm, hb⟩, rfl⟩
    · rintro ⟨m, hm, rfl⟩
      exact ⟨⟨m, (hx.mem.mp hm).1, rfl⟩, (hx.mem.mp hm).2⟩
  have hs : ↑(x.win R) ⊆ x.lines := fun _ h => (hx.mem.mp h).1
  rw [hw, Finset.sum_image ((clearWire_inj d x).mono hs)]

lemma flush_read (d : ℕ) (x : Scene g) (f : Hue → ℝ) :
    read f (flush d x) = read (fun s => f (clear d s)) x := by
  classical
  simp only [read, flush_fine]
  split
  · rename_i hx
    exact sum_win_flush d x hx 1 (fun l => tent l.b * f l.hue)
  · rfl

lemma flush_pairs (d : ℕ) (x : Scene g) (f : Duo → ℝ) :
    pairs f (flush d x) = pairs (fun p => f (clear d p.1, clear d p.2)) x := by
  classical
  simp only [pairs, flush_fine]
  split
  · rename_i hx
    simp only [sum_win_flush d x hx]
    rfl
  · rfl

lemma Projects.density (h : Projects μ d ν) : Scene.density ν = Scene.density μ := by
  unfold Projects at h
  unfold Scene.density
  rw [← h.map_eq, integral_map h.measurable.aemeasurable cont_event.aestronglyMeasurable]
  simp only [flush_event]

lemma Projects.charge (h : Projects μ d ν) (n : ℕ) : Scene.charge ν n = Scene.charge μ n := by
  unfold Projects at h
  unfold Scene.charge
  rw [← h.map_eq, integral_map h.measurable.aemeasurable (cont_bill n).aestronglyMeasurable]
  simp only [flush_bill]

lemma Projects.chosen (h : Projects μ d ν) (he : Extremal (Invar g) ν) :
    Chosen μ r ↔ Chosen ν r := by
  have hm : Extremal (Invar g) μ := (act g).factor (act g) he (flush d) h (flush_shift d)
  constructor
  · intro hc
    refine ⟨⟨he, ?_, ?_⟩, ?_⟩
    · simpa only [h.density] using hc.pos
    · simpa only [Spend, h.density, h.charge] using hc.spend
    · simpa only [h.density] using hc.small
  · intro hc
    refine ⟨⟨hm, ?_, ?_⟩, ?_⟩
    · simpa only [h.density] using hc.pos
    · simpa only [Spend, h.density, h.charge] using hc.spend
    · simpa only [h.density] using hc.small

lemma flush_fits (d : ℕ) (x : Scene g) : Fits d (flush d x) ↔ Fits d x := by
  have hv (i : Z) : (flush d x).vel i = x.vel i := rfl
  simp only [Fits, Pencil, flush_live, hv, flush_hue, zed_clear]

-- For one coordinate and one event, project the closed set of scenes with
-- witnesses (a,b) for flatness. This projection is σ-compact, hence Borel.
private lemma measurable_fits (d : ℕ) : MeasurableSet {x : Scene g | Fits d x} := by
  unfold Fits Pencil
  rw [Set.ofPred_forall]
  refine MeasurableSet.iInter fun j => ?_
  rw [Set.ofPred_forall]
  refine MeasurableSet.iInter fun i => MeasurableSet.imp (clopen_live i).isClosed.measurableSet ?_
  let E : Set (Scene g × ℝ × ℝ) := {p | ∀ k,
    zed d (p.1.line i k).hue j = p.2.1 + p.1.vel i k * p.2.2}
  have hE : IsClosed E := by
    unfold E
    rw [Set.ofPred_forall]
    refine isClosed_iInter fun k => isClosed_eq ?_ ?_
    · exact (continuous_apply j).comp ((cont_zed d).comp ((cont_line i k).fst.comp continuous_fst))
    · exact continuous_snd.fst.add
        ((cont_vel.comp ((cont_line i k).fst.comp continuous_fst)).mul continuous_snd.snd)
  have he : {x : Scene g | Flat (x.vel i) (fun k => zed d (x.line i k).hue j)} =
      Prod.fst '' E := by
    ext x
    constructor
    · rintro ⟨a, b, h⟩
      exact ⟨(x, a, b), h, rfl⟩
    · rintro ⟨⟨x, a, b⟩, h, rfl⟩
      exact ⟨a, b, h⟩
  have hs : IsSigmaCompact E := isSigmaCompact_iff_sigmaCompactSpace.mpr hE.sigmaCompactSpace
  obtain ⟨K, hK, hU⟩ := hs.image continuous_fst
  rw [he, ← hU]
  exact MeasurableSet.iUnion fun n => (hK n).isClosed.measurableSet

lemma Projects.fits (h : Projects μ d ν) :
    (∀ᵐ x ∂(μ : Measure (Scene g)), Fits d x) ↔ (∀ᵐ x ∂(ν : Measure (Scene g)), Fits d x) := by
  unfold Projects at h
  rw [← h.map_eq, ae_map_iff h.measurable.aemeasurable (measurable_fits d)]
  simp only [flush_fits]

end
end Four.Scene

/- Closed affine constraints and the compact face of invariant extensions. -/
namespace Four
noncomputable section
open Filter MeasureTheory Finset

lemma flat_flaw {v f : Slot → ℝ} (hv : v 0 ≠ v 1) : Flat v f ↔ ∀ k, flaw v f k = 0 := by
  constructor
  · rintro ⟨a, b, h⟩ k
    simp only [flaw, h]
    ring
  · intro h
    have hd : v 1 - v 0 ≠ 0 := sub_ne_zero.mpr hv.symm
    let b := (f 1 - f 0) / (v 1 - v 0)
    have hb : (v 1 - v 0) * b = f 1 - f 0 := mul_div_cancel₀ _ hd
    refine ⟨f 0 - v 0 * b, b, fun k => ?_⟩
    have hk := h k
    rw [flaw, ← hb] at hk
    apply mul_left_cancel₀ hd
    linear_combination hk

namespace Scene
variable {g : ℝ}

private lemma vel_ne (hg : 0 < g) (x : Scene g) {i : Z} (hi : x.live i) :
    x.vel i 0 ≠ x.vel i 1 :=
  (lt_of_lt_of_le (lt_add_of_pos_right _ hg) (x.good.gap i hi i hi 0 1 (by decide))).ne

private lemma cont_flaw {f : Hue → ℝ} (hf : Continuous f) (i : Z) (k : Slot) :
    Continuous (fun x : Scene g => flaw (x.vel i) (fun j => f (x.line i j).hue) k) := by
  have hv (j : Slot) : Continuous (fun x : Scene g => x.vel i j) :=
    cont_vel.comp (cont_line i j).fst
  have hh (j : Slot) : Continuous (fun x : Scene g => f (x.line i j).hue) :=
    hf.comp (cont_line i j).fst
  exact (((hv 1).sub (hv 0)).mul ((hh k).sub (hh 0))).sub
    (((hv k).sub (hv 0)).mul ((hh 1).sub (hh 0)))

lemma closed_pencil (hg : 0 < g) {f : Hue → ℝ} (hf : Continuous f) :
    IsClosed {x : Scene g | Pencil f x} := by
  have he : {x : Scene g | Pencil f x} =
      {x | ∀ i, x.live i → ∀ k, flaw (x.vel i) (fun j => f (x.line i j).hue) k = 0} := by
    ext x
    exact forall_congr' fun i => forall_congr' fun hi => flat_flaw (vel_ne hg x hi)
  rw [he, Set.ofPred_forall]
  refine isClosed_iInter fun i => isClosed_imp (clopen_live i).isOpen ?_
  rw [Set.ofPred_forall]
  exact isClosed_iInter fun k => isClosed_eq (cont_flaw hf i k) continuous_const

lemma closed_fits (hg : 0 < g) (d : ℕ) : IsClosed {x : Scene g | Fits d x} := by
  unfold Fits
  rw [Set.ofPred_forall]
  exact isClosed_iInter fun j => closed_pencil hg ((continuous_apply j).comp (cont_zed d))

@[fun_prop] lemma cont_fault (d : ℕ) : Continuous (fault (g := g) d) := by
  have hc : Continuous (fun x : Scene g =>
      ∑ k, |flaw (x.vel 0) (fun j => extra d (x.line 0 j).hue) k|) :=
    continuous_finsetSum _ fun k _ => (cont_flaw (cont_extra d) 0 k).abs
  refine ((clopen_live 0).continuous_indicator hc).congr fun x => ?_
  simp only [Set.indicator, Set.mem_ofPred_eq, fault]

lemma fault_nn (d : ℕ) (x : Scene g) : 0 ≤ fault d x := by
  unfold fault
  split
  · exact sum_nonneg fun _ _ => abs_nonneg _
  · exact le_rfl

/-- Invariance transports the zero fault at the origin to every lattice point. -/
lemma fiber_pencil {μ ν : Law g} {d : ℕ} (hg : 0 < g) (hν : ν ∈ fiber μ d) :
    ∀ᵐ x ∂(ν : Measure (Scene g)), Pencil (extra d) x := by
  have hzero : fault d =ᵐ[(ν : Measure (Scene g))] 0 :=
    (integral_eq_zero_iff_of_nonneg (fault_nn d)
      ((cont_fault d).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).mp
        hν.2.2
  unfold Pencil
  refine ae_all_iff.mpr fun i => ?_
  filter_upwards [(hν.1 i).quasiMeasurePreserving.ae hzero] with x hx
  intro hi
  change fault d ((act g).shift i x) = 0 at hx
  have hl : ((act g).shift i x).live 0 := (live_shift i x 0).mpr (by rwa [zero_add])
  rw [fault, if_pos hl] at hx
  unfold vel at hx
  simp only [line_shift, zero_add] at hx
  refine (flat_flaw (vel_ne hg x hi)).mpr fun k => ?_
  exact abs_eq_zero.mp ((sum_eq_zero_iff_of_nonneg (fun _ _ => abs_nonneg _)).mp hx k (mem_univ k))

private def projectLaw (d : ℕ) (ν : Law g) : Law g :=
  ν.map (cont_flush d).measurable.aemeasurable

private lemma projects_iff {μ ν : Law g} {d : ℕ} : Projects μ d ν ↔ projectLaw d ν = μ :=
  ⟨fun h => ProbabilityMeasure.toMeasure_injective h.map_eq,
    fun h => ⟨(cont_flush d).measurable, congrArg ProbabilityMeasure.toMeasure h⟩⟩

lemma fiber_compact (μ : Law g) (d : ℕ) : IsCompact (fiber μ d) := by
  have hp : IsClosed {ν : Law g | Projects μ d ν} := by
    simp_rw [projects_iff]
    exact isClosed_eq (ProbabilityMeasure.continuous_map (cont_flush d)) continuous_const
  have hz : IsClosed {ν : Law g | (∫ x, fault d x ∂(ν : Measure (Scene g))) = 0} :=
    isClosed_eq (ProbabilityMeasure.continuous_integral_continuousMap
      (⟨fault d, cont_fault d⟩ : C(Scene g, ℝ))) continuous_const
  exact (act g).compact_inv.inter_right (hp.inter hz)

private lemma project_inv {ν : Law g} {d : ℕ}
    (hs : ∀ j x, flush d ((act g).shift j x) = (act g).shift j (flush d x))
    (hν : ν ∈ Invar g) : projectLaw d ν ∈ Invar g := by
  intro j
  refine ⟨((act g).cont j).measurable, ?_⟩
  have hc : (act g).shift j ∘ flush d = flush d ∘ (act g).shift j :=
    funext fun x => (hs j x).symm
  rw [projectLaw, ProbabilityMeasure.toMeasure_map,
    Measure.map_map ((act g).cont j).measurable (cont_flush d).measurable, hc,
    ← Measure.map_map (cont_flush d).measurable ((act g).cont j).measurable, (hν j).map_eq]

lemma fiber_face {μ : Law g} {d : ℕ} (he : Extremal (Invar g) μ)
    (hs : ∀ j x, flush d ((act g).shift j x) = (act g).shift j (flush d x)) :
    Face (Invar g) (fiber μ d) := by
  refine ⟨fun _ h => h.1, ?_⟩
  intro ρ ν ξ hρ hν hξ t ht ht' hmix
  -- The projected mixture is a decomposition of the extreme base law.
  have hm : Mix t μ (projectLaw d ν) (projectLaw d ξ) := by
    rw [← projects_iff.mp hρ.2.1]
    intro f
    simp only [projectLaw, ProbabilityMeasure.toMeasure_map,
      integral_map (cont_flush (g := g) d).measurable.aemeasurable
        f.continuous.aestronglyMeasurable]
    exact hmix ⟨f ∘ flush d, f.continuous.comp (cont_flush d)⟩
  obtain ⟨hpν, hpξ⟩ := he.2 (project_inv hs hν) (project_inv hs hξ) ht ht' hm
  -- Both weights are positive, so the two nonnegative expectations vanish separately.
  have hn (σ : Law g) : 0 ≤ ∫ x, fault d x ∂(σ : Measure (Scene g)) :=
    integral_nonneg (fault_nn d)
  have hz := (hmix ⟨fault d, cont_fault d⟩).symm.trans hρ.2.2
  have hu := sub_pos.mpr ht'
  obtain ⟨hzν, hzξ⟩ := (add_eq_zero_iff_of_nonneg (mul_nonneg ht.le (hn ν))
    (mul_nonneg hu.le (hn ξ))).mp hz
  exact ⟨⟨hν, projects_iff.mpr hpν, (mul_eq_zero.mp hzν).resolve_left ht.ne'⟩,
    ⟨hξ, projects_iff.mpr hpξ, (mul_eq_zero.mp hzξ).resolve_left hu.ne'⟩⟩

end Scene
end
end Four

/- Dual coefficient tests for the palette and for the complement of each slot. -/
namespace Four
noncomputable section
open Filter MeasureTheory Finset

private def offSlot (i : Slot) (s : Hue) : ℝ := if i = s.k then 0 else 1

private lemma continuous_offSlot (i : Slot) : Continuous (offSlot i) :=
  (show Continuous (fun j : Slot => if i = j then (0 : ℝ) else 1) from
    continuous_of_discreteTopology).comp continuous_fst

private lemma offSlot_nonneg (i : Slot) (s : Hue) : 0 ≤ offSlot i s := by
  unfold offSlot
  split <;> norm_num

/-- Two velocities outside the omitted slot determine the affine function. -/
private lemma flat_zero_off {v f : Slot → ℝ} (hv : StrictMono v) (hf : Flat v f)
    (i : Slot) (hz : ∀ j, i ≠ j → f j = 0) (k : Slot) : f k = 0 := by
  have hex : ∀ c : Slot, ∃ p q : Slot, c ≠ p ∧ c ≠ q ∧ p < q := by decide
  obtain ⟨p, q, hp, hq, hpq⟩ := hex i
  obtain ⟨a, b, hab⟩ := hf
  have he : v p * b = v q * b := by
    apply add_left_cancel (a := a)
    rw [← hab p, ← hab q, hz p hp, hz q hq]
  have hb : b = 0 := by
    by_contra hne
    exact (hv hpq).ne (mul_right_cancel₀ hne he)
  simpa only [hab, hb, mul_zero, add_zero] using hz p hp

private lemma pencil_dot {g : ℝ} {x : Scene g} {d : ℕ} (hx : x.Fits d) (a : Vec (Axis d)) :
    Scene.Pencil (fun s => a ⬝ᵥ zed d s) x := by
  intro n hn
  choose u v huv using fun j : Axis d => hx j n hn
  refine ⟨a ⬝ᵥ u, a ⬝ᵥ v, fun k => ?_⟩
  have he : zed d (x.line n k).hue = u + x.vel n k • v := funext fun j => huv j k
  change a ⬝ᵥ zed d (x.line n k).hue = _
  rw [he, dotProduct_add, dotProduct_smul, smul_eq_mul]

/-- Affinity on live edges lets us recover a missing slot before using fullness. -/
private lemma offSlot_full {g r : ℝ} {μ : Scene.Law g} {d : ℕ} (hg : 0 < g)
    (hm : Scene.Maximal μ r d) (i : Slot) (a : Vec (Axis d))
    (ha : ∀ᵐ s ∂Scene.palette μ, offSlot i s * (a ⬝ᵥ zed d s) = 0) : a = 0 := by
  have hc : Continuous (fun s => a ⬝ᵥ zed d s) := continuous_const.dotProduct (cont_zed d)
  have hzero := (Scene.palette_zero hm.ext.1 hm.spend ((continuous_offSlot i).mul hc)).mp ha
  apply hm.full
  apply (Scene.palette_zero hm.ext.1 hm.spend hc).mpr
  filter_upwards [hm.fits, hzero] with x hx hz l hl
  obtain ⟨n, hn, k, rfl⟩ := hl
  have hv : StrictMono (x.vel n) := fun p q hpq =>
    (lt_add_of_pos_right _ hg).trans_le (x.gap (x.line_mem hn p) (x.line_mem hn q) hpq)
  refine flat_zero_off hv (pencil_dot hx a n hn) i ?_ k
  intro j hj
  have he : offSlot i (x.line n j).hue = 1 := if_neg hj
  simpa only [Pi.mul_apply, he, one_mul] using hz _ (x.line_mem hn j)

/-- Invert the weighted Gram map. The inverse gives a test for every target vector,
with continuous dependence on that vector. -/
private lemma dual_inverse {ι : Type} [Fintype ι] {ν : Measure Hue} [IsFiniteMeasure ν]
    {z : Hue → Vec ι} (hz : Continuous z) {w : Hue → ℝ} (hw : Continuous w)
    (hn : ∀ s, 0 ≤ w s)
    (hfull : ∀ a : Vec ι, (∀ᵐ s ∂ν, w s * (a ⬝ᵥ z s) = 0) → a = 0) :
    ∃ B : Vec ι →L[ℝ] Vec ι, ∀ a y : Vec ι,
      (∫ s, w s * ((B y ⬝ᵥ z s) * (a ⬝ᵥ z s)) ∂ν) = a ⬝ᵥ y := by
  let F (b : Vec ι) (j : ι) (s : Hue) := w s * ((b ⬝ᵥ z s) * z s j)
  have hi (b : Vec ι) (j : ι) : Integrable (F b j) ν := by
    have hc : Continuous (F b j) :=
      hw.mul ((continuous_const.dotProduct hz).mul ((continuous_apply j).comp hz))
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let G : Vec ι →ₗ[ℝ] Vec ι := {
    toFun := fun b j => ∫ s, F b j s ∂ν
    map_add' := by
      intro a b
      funext j
      change (∫ s, F (a + b) j s ∂ν) = (∫ s, F a j s ∂ν) + ∫ s, F b j s ∂ν
      rw [← integral_add (hi a j) (hi b j)]
      simp only [F, add_dotProduct, add_mul, mul_add]
    map_smul' := by
      intro c b
      funext j
      change (∫ s, F (c • b) j s ∂ν) = c * ∫ s, F b j s ∂ν
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun s => ?_)
      simp only [F, smul_dotProduct, smul_eq_mul]
      ring }
  have pair (a b : Vec ι) :
      (∫ s, w s * ((b ⬝ᵥ z s) * (a ⬝ᵥ z s)) ∂ν) = a ⬝ᵥ G b := by
    have he (s : Hue) : w s * ((b ⬝ᵥ z s) * (a ⬝ᵥ z s)) = ∑ j, a j * F b j s := by
      simp only [dotProduct, F, mul_sum]
      exact sum_congr rfl fun j _ => by ring
    change _ = ∑ j, a j * ∫ s, F b j s ∂ν
    simp_rw [he]
    rw [integral_finsetSum _ (f := fun j s => a j * F b j s)
      (fun j _ => (hi b j).const_mul (a j))]
    simp_rw [integral_const_mul]
  have inj : Function.Injective G := by
    refine (injective_iff_map_eq_zero G).mpr fun a ha => hfull a ?_
    have h := pair a a
    rw [ha, dotProduct_zero] at h
    have hc : Continuous (fun s => a ⬝ᵥ z s) := continuous_const.dotProduct hz
    have hi' : Integrable (fun s => w s * ((a ⬝ᵥ z s) * (a ⬝ᵥ z s))) ν :=
      (hw.mul (hc.mul hc)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hzero := (integral_eq_zero_iff_of_nonneg
      (fun s => mul_nonneg (hn s) (mul_self_nonneg (a ⬝ᵥ z s))) hi').mp h
    filter_upwards [hzero] with s hs
    rw [Pi.zero_apply, mul_eq_zero, mul_self_eq_zero] at hs
    exact mul_eq_zero.mpr hs
  let E := LinearEquiv.ofBijective G ⟨inj, LinearMap.injective_iff_surjective.mp inj⟩
  refine ⟨LinearMap.toContinuousLinearMap E.symm.toLinearMap, fun a y => ?_⟩
  exact (pair a (E.symm y)).trans (congrArg (fun v => a ⬝ᵥ v) (E.apply_symm_apply y))

theorem dualLemma : DualLemma := by
  intro g r μ d hg hm
  obtain ⟨B, hB⟩ := dual_inverse (ν := Scene.palette μ) (cont_zed d) (w := fun _ => 1)
    continuous_const (fun _ => zero_le_one) (by
      intro a ha
      apply hm.full
      simpa only [one_mul] using ha)
  choose C hC using fun i : Slot => dual_inverse (cont_zed d) (continuous_offSlot i)
    (offSlot_nonneg i) (offSlot_full hg hm i)
  have hc : Continuous C := continuous_of_discreteTopology
  refine ⟨{
    D := fun s j => B (Pi.single j 1) ⬝ᵥ zed d s
    J := fun p => C p.1.k (zed d p.1) ⬝ᵥ zed d p.2
    cd := continuous_pi fun j => continuous_const.dotProduct (cont_zed d)
    cj := ((hc.comp continuous_fst.fst).clm_apply ((cont_zed d).comp continuous_fst)).dotProduct
      ((cont_zed d).comp continuous_snd)
    d_spec := ?_
    j_spec := fun a s => hC s.k a (zed d s) }⟩
  intro a j
  simpa only [one_mul, dotProduct_single, mul_one] using hB a (Pi.single j 1)

end
end Four

/- Existence of an extreme law with maximal affine labels. -/
namespace Four.Scene

theorem max_exists : MaxLemma := maxLemma coreSampleLemma chamber_le

end Four.Scene

/- Passing linear identities from extreme extensions to all stationary extensions. -/
namespace Four
noncomputable section
open Filter Topology MeasureTheory Finset

namespace Scene
variable {g : ℝ}

def mass (ν : Law g) (f : Hue → ℝ) := ∫ x, read f x ∂(ν : Measure (Scene g))
def links (ν : Law g) (f : Duo → ℝ) := ∫ x, pairs f x ∂(ν : Measure (Scene g))

/-- Test one extra label, with the retained coordinates recorded separately. -/
def asTag (d : ℕ) (s : Hue) : Deck := (clear d s, extra d s)
@[fun_prop] lemma cont_asTag (d : ℕ) : Continuous (asTag d) := (cont_clear d).prodMk (cont_extra d)

/-- Evaluate the same test on a linearly dependent label. -/
def graph (d : ℕ) (a : Vec (Axis d)) (s : Hue) : Deck := (s, a ⬝ᵥ zed d s)

def Balance (η : Measure Hue) (d : ℕ) (f : Deck → ℝ) (F : Deck × Deck → ℝ) :=
  ∀ a : Vec (Axis d), (∫ s, f (graph d a s) ∂η) =
    ∫ s, ∫ t, mask s t * F (graph d a s, graph d a t) ∂η ∂η

def Balanced (ν : Law g) (d : ℕ) (f : Deck → ℝ) (F : Deck × Deck → ℝ) :=
  mass ν (fun s => f (asTag d s)) = links ν (fun p => F (asTag d p.1, asTag d p.2))

def BalanceLemma := ∀ {g r : ℝ} {μ : Law g} {d : ℕ}, 0 < g → Maximal μ r d →
  ∀ (f : Deck → ℝ) (F : Deck × Deck → ℝ), Continuous f → Continuous F →
    Balance (palette μ) d f F → ∀ ν ∈ fiber μ d, Balanced ν d f F

/-- The two tests can be treated together, without continuity on all laws. -/
def FiberPush := ∀ {g r : ℝ} {μ : Law g} {d : ℕ}, 0 < g → Maximal μ r d →
    ∀ (f : Hue → ℝ) (F : Duo → ℝ), Continuous f → Continuous F →
      (∀ ν ∈ fiber μ d, Extremal (Invar g) ν → mass ν f = links ν F) →
      ∀ ν ∈ fiber μ d, mass ν f = links ν F
end Scene
end
end Four

/- Freezing all but the coordinates of a maximal basis. -/
namespace Four.Scene
noncomputable section
open Filter MeasureTheory

variable {g r : ℝ} {μ ν : Law g} {d : ℕ}

lemma Frozen.fixed (h : Frozen μ d) :
    ∀ᵐ x ∂(μ : Measure (Scene g)), flush d x = x := by
  unfold Frozen Projects at h
  rw [← h.map_eq]
  refine (ae_map_iff h.measurable.aemeasurable ?_).mpr (Eventually.of_forall (flush_flush d))
  exact (isClosed_eq (cont_flush d) continuous_id).measurableSet

/-- A linear relation on the retained labels can be checked on the countable
family of live lines, before or after the projection. -/
private lemma Projects.dot_zero_iff (h : Projects μ d ν) (hm : Chosen μ r) (hn : Chosen ν r)
    (a : Vec (Axis d)) :
    (∀ᵐ s ∂palette μ, a ⬝ᵥ zed d s = 0) ↔ (∀ᵐ s ∂palette ν, a ⬝ᵥ zed d s = 0) := by
  have hf : Continuous (fun s => a ⬝ᵥ zed d s) := continuous_const.dotProduct (cont_zed d)
  rw [palette_zero hm.ext.1 hm.spend hf, palette_zero hn.ext.1 hn.spend hf]
  have test (x : Scene g) : (∀ l ∈ x.lines, a ⬝ᵥ zed d l.hue = 0) ↔
      ∀ i, x.live i → ∀ k, a ⬝ᵥ zed d (x.line i k).hue = 0 := by
    constructor
    · exact fun hx i hi k => hx _ (x.line_mem hi k)
    · rintro hx _ ⟨i, hi, k, rfl⟩
      exact hx i hi k
  have meas : MeasurableSet {x : Scene g | ∀ l ∈ x.lines, a ⬝ᵥ zed d l.hue = 0} := by
    simp only [test]
    rw [Set.ofPred_forall]
    refine MeasurableSet.iInter fun i => MeasurableSet.imp (clopen_live i).isClosed.measurableSet ?_
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun k =>
      (isClosed_eq (hf.comp (cont_line i k).fst) continuous_const).measurableSet
  unfold Projects at h
  rw [← h.map_eq, ae_map_iff h.measurable.aemeasurable meas]
  simp only [test, flush_live, flush_hue, zed_clear]

lemma Projects.basis_iff (h : Projects μ d ν) (he : Extremal (Invar g) ν) (hc : Chosen ν r) :
    BasisLaw μ d ↔ BasisLaw ν d := by
  have hz := h.dot_zero_iff ((h.chosen he).mpr hc) hc
  constructor
  · intro hb
    exact ⟨h.fits.mp hb.fits, fun a ha => hb.full a ((hz a).mpr ha)⟩
  · intro hb
    exact ⟨h.fits.mpr hb.fits, fun a ha => hb.full a ((hz a).mp ha)⟩

/-- Project a maximal law onto its basis. Maximality's dimension bound is
unchanged, and idempotence makes the new law frozen. -/
theorem baseLemma : BaseLemma := by
  intro hdense
  obtain ⟨g, r, d, μ, hg, hr, hm⟩ := max_exists hdense
  let ν : Law g := μ.map (cont_flush d).measurable.aemeasurable
  have hp : Projects ν d μ := ⟨(cont_flush d).measurable, rfl⟩
  refine ⟨g, r, d, ν, hg, hr, ⟨(hp.chosen hm.ext).mpr hm.toChosen,
    (hp.basis_iff hm.ext hm.toChosen).mpr hm.toBasisLaw, hm.cap⟩, ?_⟩
  refine ⟨hp.measurable, ?_⟩
  rw [← hp.map_eq, Measure.map_map hp.measurable hp.measurable,
    show flush (g := g) d ∘ flush d = flush d from funext (flush_flush d)]

end
end Four.Scene

/- At an extreme extension of a maximal law, the extra affine label must be a
linear combination of the retained coordinates. -/
namespace Four.Scene
noncomputable section
open Filter MeasureTheory

variable {d : ℕ}

private lemma fits_succ {g : ℝ} {x : Scene g} (h : Fits d x) (he : Pencil (extra d) x) :
    Fits (d + 1) x := by
  rintro (_ | (_ | i))
  · exact h none
  · exact h (some none)
  · refine Fin.lastCases ?_ (fun j => ?_) i
    · exact he
    · exact h (some (some j))

private def oldCoeffs (b : Vec (Axis (d + 1))) : Vec (Axis d)
  | none => b none
  | some none => b (some none)
  | some (some i) => b (some (some i.castSucc))

private lemma dot_succ (b : Vec (Axis (d + 1))) (s : Hue) :
    b ⬝ᵥ zed (d + 1) s = oldCoeffs b ⬝ᵥ zed d s + b (some (some (Fin.last d))) * extra d s := by
  simp only [dotProduct, Axis, Fintype.sum_option, Fin.sum_univ_castSucc, oldCoeffs,
    zed_one, zed_v, zed_tag, Fin.val_castSucc, Fin.val_last, extra, add_assoc]

private lemma extra_of_not_full {η : Measure Hue} (h : Full η (zed d))
    (hn : ¬ Full η (zed (d + 1))) :
    ∃ a : Vec (Axis d), ∀ᵐ s ∂η, extra d s = a ⬝ᵥ zed d s := by
  obtain ⟨b, hb⟩ := not_forall.mp hn
  obtain ⟨hz, hne⟩ := Classical.not_imp.mp hb
  let c := b (some (some (Fin.last d)))
  have hrel : ∀ᵐ s ∂η, oldCoeffs b ⬝ᵥ zed d s + c * extra d s = 0 :=
    hz.mono fun s hs => (dot_succ b s).symm.trans hs
  -- Otherwise the nontrivial relation would involve only the old coordinates.
  have hc : c ≠ 0 := by
    intro hc
    have ha : oldCoeffs b = 0 := h _ (hrel.mono fun s hs => by
      simpa only [hc, zero_mul, add_zero] using hs)
    apply hne
    funext i
    rcases i with _ | (_ | i)
    · exact congrFun ha none
    · exact congrFun ha (some none)
    · refine Fin.lastCases ?_ (fun j => ?_) i
      · exact hc
      · exact congrFun ha (some (some j))
  refine ⟨-c⁻¹ • oldCoeffs b, hrel.mono fun s hs => ?_⟩
  rw [smul_dotProduct, smul_eq_mul]
  apply mul_left_cancel₀ hc
  rw [← mul_assoc, mul_neg, mul_inv_cancel₀ hc, neg_one_mul, eq_neg_iff_add_eq_zero, add_comm]
  exact hs

/-- Maximality rules out a new independent pencil coordinate in an extreme fiber law. -/
theorem firmLemma (hb : ∀ {g r : ℝ} {μ ν : Law g} {d : ℕ},
    Projects μ d ν → Extremal (Invar g) ν → Chosen ν r → (BasisLaw μ d ↔ BasisLaw ν d)) :
    FirmLemma := by
  intro g r μ d hg hm ν hν he
  have hp : Projects μ d ν := hν.2.1
  have hc : Chosen ν r := (hp.chosen he).mp hm.toChosen
  have hbase : BasisLaw ν d := (hb hp he hc).mp hm.toBasisLaw
  have hfit : ∀ᵐ x ∂(ν : Measure (Scene g)), Fits (d + 1) x := by
    filter_upwards [hbase.fits, fiber_pencil hg hν] with x hx hnew
    exact fits_succ hx hnew
  apply extra_of_not_full hbase.full
  intro hfull
  exact Nat.not_succ_le_self d (hm.cap ν (d + 1) hc ⟨hfit, hfull⟩)

end
end Four.Scene

/- Passing an equality of line and pair expectations from extreme laws to the whole fiber. -/
namespace Four.Scene
noncomputable section
open Filter Topology MeasureTheory

variable {g r : ℝ} {μ : Law g} {d : ℕ}

/-- The truncation error is bounded by the tail of a cost that depends only on the
projected scene. Thus a single estimate under the base law works on the entire fiber. -/
private lemma fiber_uniform (h : Best μ r) (d : ℕ)
    {f b : Scene g → ℝ} {u v : ℕ → Scene g → ℝ} {c : ℝ}
    (hf : Measurable f) (hu : ∀ n, Continuous (u n))
    (hb : Integrable b (μ : Measure (Scene g))) (hv : ∀ n, Continuous (v n))
    (hv₀ : ∀ n x, 0 ≤ v n x) (hc : 0 ≤ c)
    (heq : ∀ x : Scene g, x.Fine → ∀ᶠ n in atTop, v n x = b x)
    (hproj : ∀ n x, b (flush d x) - v n (flush d x) = b x - v n x)
    (hdiff : ∀ x : Scene g, x.Fine → ∀ n, |f x - u n x| ≤ c * (b x - v n x)) :
    TendstoUniformlyOn (fun n (ν : Law g) => ∫ x, u n x ∂(ν : Measure (Scene g)))
      (fun ν => ∫ x, f x ∂(ν : Measure (Scene g))) atTop (fiber μ d) := by
  let e (n : ℕ) (x : Scene g) := c * (b x - v n x)
  have ie (n : ℕ) : Integrable (e n) (μ : Measure (Scene g)) :=
    (hb.sub ((hv n).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).const_mul c
  have lim : Tendsto (fun n => ∫ x, e n x ∂(μ : Measure (Scene g))) atTop (𝓝 0) := by
    have hfin := h.spend.fine h.ext.1
    have dom (n : ℕ) : ∀ᵐ x ∂(μ : Measure (Scene g)), ‖e n x‖ ≤ c * b x := by
      filter_upwards [hfin] with x hx
      have hnn : 0 ≤ e n x := (abs_nonneg _).trans (hdiff x hx n)
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]
      exact mul_le_mul_of_nonneg_left (sub_le_self _ (hv₀ n x)) hc
    have point : ∀ᵐ x ∂(μ : Measure (Scene g)), Tendsto (fun n => e n x) atTop (𝓝 0) := by
      filter_upwards [hfin] with x hx
      apply tendsto_nhds_of_eventually_eq
      filter_upwards [heq x hx] with n hn
      simp only [e, hn, sub_self, mul_zero]
    simpa using tendsto_integral_of_dominated_convergence (F := e) (f := fun _ => 0)
      _ (fun n => (ie n).aestronglyMeasurable) (hb.const_mul c) dom point
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [lim.eventually (gt_mem_nhds hε)] with n hn
  intro ν hν
  have hp : Projects μ d ν := hν.2.1
  have hs : Spend ν (density μ / r) := fun k => by rw [hp.charge]; exact h.spend k
  unfold Projects at hp
  have ieν := hp.integrable_comp_of_integrable (ie n)
  have bound : ∀ᵐ x ∂(ν : Measure (Scene g)), ‖(f - u n) x‖ ≤ (e n ∘ flush d) x := by
    filter_upwards [hs.fine hν.1] with x hx
    simp only [Real.norm_eq_abs, Pi.sub_apply, Function.comp_apply, e, hproj]
    exact hdiff x hx n
  have iu : Integrable (u n) (ν : Measure (Scene g)) :=
    (hu n).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have idiff := ieν.mono' (hf.sub (hu n).measurable).aestronglyMeasurable bound
  have i : Integrable f (ν : Measure (Scene g)) := by
    simpa only [sub_add_cancel] using idiff.add iu
  refine lt_of_le_of_lt ?_ hn
  rw [Real.dist_eq, ← Real.norm_eq_abs, ← integral_sub' i iu, ← hp.map_eq,
    integral_map hp.measurable.aemeasurable (f := e n) (by rw [hp.map_eq]; exact (ie n).1)]
  exact norm_integral_le_of_norm_le ieν bound

private lemma mass_uniform (h : Best μ r) (d : ℕ) (f : C(Hue, ℝ)) :
    TendstoUniformlyOn (fun n (ν : Law g) => ∫ x, obs f n x ∂(ν : Measure (Scene g)))
      (fun ν => mass ν f) atTop (fiber μ d) := by
  refine fiber_uniform h d (b := fee) (v := bill) (c := ‖f‖)
    (measurable_read f.continuous) (fun n => cont_obs n f.continuous)
    (h.spend.integrable h.ext.1) cont_bill (fun n x => x.bill_nn n) (norm_nonneg _)
    (fun _ hx => hx.bill_eventually) ?_ (fun _ hx => hx.obs_diff f)
  intro n x
  simp only [fee, flush_read, flush_bill]

private lemma links_uniform (hg : 0 < g) (h : Best μ r) (d : ℕ) (F : C(Duo, ℝ)) :
    TendstoUniformlyOn (fun n (ν : Law g) => ∫ x, pairPatch F n x ∂(ν : Measure (Scene g)))
      (fun ν => links ν F) atTop (fiber μ d) := by
  refine fiber_uniform h d (b := debit) (v := pairPatch (fun _ => 1)) (c := ‖F‖)
    (pairsMeasure hg F).1 (fun n => cont_pairPatch hg n F.continuous)
    (product hg h.ext h.spend (fun _ => 1) continuous_const).1
    (fun n => cont_pairPatch hg n continuous_const) ?_ (norm_nonneg _)
    (fun _ hx => hx.pair_eventually hg (fun _ => 1)) ?_ (fun _ hx => hx.pair_diff hg F)
  · intro n x
    simp only [pairPatch, mul_one]
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => fares_nn ..
  · intro n x
    simp only [debit, flush_pairs, flush_pair]

/-- A test only needs to be continuous and to respect mixtures within the given set. -/
private def AffineTest (S : Set (Law g)) (M : Law g → ℝ) : Prop :=
  ContinuousOn M S ∧ ∀ {ρ ν ξ : Law g}, ρ ∈ S → ν ∈ S → ξ ∈ S →
    ∀ {t : ℝ}, Mix t ρ ν ξ → M ρ = t * M ν + (1 - t) * M ξ

private lemma AffineTest.of_uniform {S : Set (Law g)} {M : Law g → ℝ}
    {u : ℕ → Scene g → ℝ} (hu : ∀ n, Continuous (u n))
    (hl : TendstoUniformlyOn (fun n (ν : Law g) => ∫ x, u n x ∂(ν : Measure (Scene g)))
      M atTop S) : AffineTest S M := by
  constructor
  · apply hl.continuousOn
    exact (Eventually.of_forall fun n =>
      (ProbabilityMeasure.continuous_integral_continuousMap
        (⟨u n, hu n⟩ : C(Scene g, ℝ))).continuousOn).frequently
  · intro ρ ν ξ hρ hν hξ t hm
    apply tendsto_nhds_unique (hl.tendsto_at hρ)
    refine (((hl.tendsto_at hν).const_mul t).add
      ((hl.tendsto_at hξ).const_mul (1 - t))).congr' ?_
    exact Eventually.of_forall fun n => (hm ⟨u n, hu n⟩).symm

private lemma AffineTest.sub {S : Set (Law g)} {A B : Law g → ℝ}
    (ha : AffineTest S A) (hb : AffineTest S B) : AffineTest S (fun ν => A ν - B ν) := by
  refine ⟨ha.1.sub hb.1, ?_⟩
  intro ρ ν ξ hρ hν hξ t hm
  simp only [ha.2 hρ hν hξ hm, hb.2 hρ hν hξ hm]
  ring

/-- The maximizers form a compact face, so it suffices to know a one-sided bound
at the extreme points of the ambient invariant laws. -/
private lemma AffineTest.nonpos {S : Set (Law g)} {M : Law g → ℝ}
    (h : AffineTest S M) (hc : IsCompact S) (hf : Face (Invar g) S)
    (he : ∀ ν ∈ S, Extremal (Invar g) ν → M ν ≤ 0) (ν : Law g) (hν : ν ∈ S) : M ν ≤ 0 := by
  obtain ⟨ρ, hρ, hm⟩ := hc.exists_isMaxOn ⟨ν, hν⟩ h.1
  have hub := isMaxOn_iff.mp hm
  let T := S ∩ M ⁻¹' {M ρ}
  have hT : IsCompact T := hc.of_isClosed_subset
    (h.1.preimage_isClosed_of_isClosed hc.isClosed isClosed_singleton) Set.inter_subset_left
  have hface : Face (Invar g) T := by
    refine ⟨Set.inter_subset_left.trans hf.1, ?_⟩
    rintro σ η ξ ⟨hσ, eq⟩ hη hξ t ht ht' hmix
    obtain ⟨hηS, hξS⟩ := hf.2 hσ hη hξ ht ht' hmix
    have hM : t * M η + (1 - t) * M ξ = M ρ := (h.2 hσ hηS hξS hmix).symm.trans eq
    have hz : t * (M ρ - M η) + (1 - t) * (M ρ - M ξ) = 0 := by linarith only [hM]
    have hp := sub_pos.mpr ht'
    obtain ⟨ha, hb⟩ := (add_eq_zero_iff_of_nonneg
      (mul_nonneg ht.le (sub_nonneg.mpr (hub η hηS)))
      (mul_nonneg hp.le (sub_nonneg.mpr (hub ξ hξS)))).mp hz
    exact ⟨⟨hηS, (sub_eq_zero.mp ((mul_eq_zero.mp ha).resolve_left ht.ne')).symm⟩,
      ⟨hξS, (sub_eq_zero.mp ((mul_eq_zero.mp hb).resolve_left hp.ne')).symm⟩⟩
  obtain ⟨ξ, ⟨hξ, hξM⟩, heξ⟩ := face_has_extremal hT ⟨ρ, hρ, rfl⟩ hface
  exact (hub ν hν).trans ((Eq.symm hξM).trans_le (he ξ hξ heξ))

theorem fiberPush : FiberPush := by
  intro g r μ d hg hμ f F cf cF he ν hν
  have a : AffineTest (fiber μ d) (fun ρ => mass ρ f) :=
    AffineTest.of_uniform (fun n => cont_obs n cf) (mass_uniform hμ.toBest d ⟨f, cf⟩)
  have b : AffineTest (fiber μ d) (fun ρ => links ρ F) :=
    AffineTest.of_uniform (fun n => cont_pairPatch hg n cF) (links_uniform hg hμ.toBest d ⟨F, cF⟩)
  have hc := fiber_compact μ d
  have hf := fiber_face hμ.ext (flush_shift d)
  exact le_antisymm
    (sub_nonpos.mp ((a.sub b).nonpos hc hf
      (fun ρ hρ heρ => sub_nonpos.mpr (he ρ hρ heρ).le) ν hν))
    (sub_nonpos.mp ((b.sub a).nonpos hc hf
      (fun ρ hρ heρ => sub_nonpos.mpr (he ρ hρ heρ).ge) ν hν))

end
end Four.Scene

/- Transferring a balance identity on linear graphs to stationary extensions. -/
namespace Four.Scene
noncomputable section
open MeasureTheory Filter

/-- Forgetting the added labels pushes the palette back to the original one,
as tested against continuous functions. -/
lemma Projects.palette_eq {g r : ℝ} {μ ν : Law g} {d : ℕ} (h : Projects μ d ν)
    (he : Extremal (Invar g) ν) (hc : Chosen μ r) {f : Hue → ℝ} (hf : Continuous f) :
    (∫ s, f (clear d s) ∂palette ν) = ∫ t, f t ∂palette μ := by
  have hcν := (h.chosen he).mp hc
  rw [palette_colors (hcν.spend.integrable he.1) (fun s => f (clear d s)) (hf.comp (cont_clear d)),
    palette_colors (hc.spend.integrable hc.ext.1) _ hf]
  unfold Projects at h
  rw [← h.map_eq, integral_map h.measurable.aemeasurable (measurable_read hf).aestronglyMeasurable]
  simp only [flush_read]

private lemma Projects.palette_pair_eq {g r : ℝ} {μ ν : Law g} {d : ℕ} (h : Projects μ d ν)
    (he : Extremal (Invar g) ν) (hc : Chosen μ r) {K : Duo → ℝ} (hK : Continuous K) :
    (∫ s, ∫ t, K (clear d s, clear d t) ∂palette ν ∂palette ν) =
      ∫ s, ∫ t, K (s,t) ∂palette μ ∂palette μ := by
  have hm : Continuous (fun s => ∫ t, K (s,t) ∂palette μ) := by
    rw [← continuousOn_univ]
    exact continuousOn_integral_of_compact_support (f := fun s t => K (s,t)) isCompact_univ
      hK.continuousOn (fun _ t _ ht => (ht (Set.mem_univ t)).elim)
  refine Eq.trans ?_ (h.palette_eq he hc hm)
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  exact h.palette_eq he hc (f := fun t => K (clear d s,t))
    (hK.comp (continuous_const.prodMk continuous_id))

theorem balanceLemma (hf : FirmLemma) (ht : FiberPush) : BalanceLemma := by
  intro g r μ d hg hμ f F cf cF hb
  have cf' : Continuous (fun s => f (asTag d s)) := cf.comp (cont_asTag d)
  have cF' : Continuous (fun p : Duo => F (asTag d p.1, asTag d p.2)) :=
    cF.comp (((cont_asTag d).comp continuous_fst).prodMk ((cont_asTag d).comp continuous_snd))
  refine ht hg hμ _ _ cf' cF' ?_
  intro ν hν he
  have hp : Projects μ d ν := hν.2.1
  have hc := (hp.chosen he).mp hμ.toChosen
  obtain ⟨a, ha⟩ := hf hg hμ ν hν he
  have htag : ∀ᵐ s ∂palette ν, asTag d s = graph d a (clear d s) := by
    filter_upwards [ha] with s hs
    simp only [asTag, graph, zed_clear, hs]
  have cg : Continuous (graph d a) :=
    continuous_id.prodMk (continuous_const.dotProduct (cont_zed d))
  let K (p : Duo) := mask p.1 p.2 * F (graph d a p.1, graph d a p.2)
  have cK : Continuous K :=
    cont_mask.mul (cF.comp ((cg.comp continuous_fst).prodMk (cg.comp continuous_snd)))
  unfold mass links
  rw [← palette_colors (hc.spend.integrable he.1) _ cf', (product hg he hc.spend _ cF').2]
  calc
    _ = ∫ s, f (graph d a (clear d s)) ∂palette ν := by
      apply integral_congr_ae
      filter_upwards [htag] with s hs
      rw [hs]
    _ = ∫ s, f (graph d a s) ∂palette μ := hp.palette_eq he hμ.toChosen (cf.comp cg)
    _ = ∫ s, ∫ t, K (s,t) ∂palette μ ∂palette μ := hb a
    _ = ∫ s, ∫ t, K (clear d s, clear d t) ∂palette ν ∂palette ν :=
      (hp.palette_pair_eq he hμ.toChosen cK).symm
    _ = _ := by
      -- The two arguments lie on the graph almost everywhere, and `clear` preserves slots.
      apply integral_congr_ae
      filter_upwards [htag] with s hs
      apply integral_congr_ae
      filter_upwards [htag] with t ht'
      rw [hs, ht']
      rfl

end
end Four.Scene
