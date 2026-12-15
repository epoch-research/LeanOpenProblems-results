import Submission.Distributions

/-!
# Infinitesimal rigidity of large cores

The finite motion gauge is eventually injective by the limiting argument. Basic
motions come from varying a projection of the lifted points. After removing the
redundant scalar their parameter count matches the gauge dimension. The separate
rank assertion for the first component will also constrain field derivations.
-/

/- Tangents of the configuration and the space of projective motions. -/
namespace Four
noncomputable section
open Filter Topology MeasureTheory Finset

def unitIx (d : ℕ) : Ext d := some none
def velIx (d : ℕ) : Ext d := some (some none)
@[simp] lemma lift_unit (d : ℕ) (s : Deck) : lift d s (unitIx d) = 1 := rfl
@[simp] lemma lift_vel (d : ℕ) (s : Deck) : lift d s (velIx d) = s.1.v := rfl

/-- A finite family of linear measurements of a motion. -/
def array (n : ℕ) (L : Finset Wire) {d : ℕ} (D : Hue → Vec (Axis d))
    (U : Wire → P) (φ : P → ℝ) : Vec (Axis d) := fun j =>
  (∑ l ∈ L, beam φ (probeTag fun s => D s j) (Scene.dataAt n l,U l)) / (n:ℝ)

def checkMotion (n : ℕ) (L : Finset Wire) {d : ℕ} (D : Hue → Vec (Axis d))
    (χ : P → ℝ) (U : Wire → P) := gauge χ (array n L D U)

def basic {d : ℕ} (a b h : Vec (Ext d)) (s : Deck) : P :=
  (a ⬝ᵥ lift d s + s.1.v * (h ⬝ᵥ lift d s), b ⬝ᵥ lift d s + s.2 * (h ⬝ᵥ lift d s))

def RankTest {ι : Type} (d : ℕ) (W : ι → Deck) :=
  ∀ a h : Vec (Ext d), h (unitIx d) = 0 →
    (∀ i, a ⬝ᵥ lift d (W i) + (W i).1.v * (h ⬝ᵥ lift d (W i)) = 0) → a = 0 ∧ h = 0

/-- The incidence equations of a finite lifted system. -/
structure Net (ι κ : Type) (d : ℕ) where
  W : ι → Deck
  e : κ → Slot → ι
  t : κ → ℝ
  ord : ∀ i, StrictMono (fun k => (W (e i k)).1.v)
  along : ∀ i, ∃ x : ℝ, ∀ k, (W (e i k)).2 + t i * (W (e i k)).1.v = x
  flat : ∀ i j, Flat (fun k => (W (e i k)).1.v) (fun k => lift d (W (e i k)) j)

namespace Net
variable {ι κ : Type} {d : ℕ} (N : Net ι κ d)
abbrev col (i : ι) := lift d (N.W i)
abbrev point (i : ι) : P := ((N.W i).1.v,(N.W i).2)

def Tangent (U : ι → P) := ∀ i, Flat (fun k => (N.W (N.e i k)).1.v)
     (fun k => (U (N.e i k)).2 + N.t i * (U (N.e i k)).1)

def Rigid := RankTest d N.W ∧ ∀ U, N.Tangent U →
  ∃ a b h : Vec (Ext d), h (unitIx d) = 0 ∧ ∀ i, U i = basic a b h (N.W i)

def Realizable := N.point ∈ closure {w | Plain N.e w}
end Net

namespace Scene
variable {g r : ℝ}

def RankLemma := ∀ {g r : ℝ} {μ : Law g} {d : ℕ} {x : Scene g} {L : ℕ → Finset Wire},
  0 < g → Price g r → Maximal μ r d → x.Regular μ d L →
    ∀ᶠ n : ℕ in atTop, RankTest d (fun i : ↥(L n) => dataAt n i)

def KernelLemma := ∀ {g r : ℝ} {μ : Law g} {d : ℕ} {x : Scene g} {L : ℕ → Finset Wire},
  0 < g → Price g r → Maximal μ r d → x.Regular μ d L →
  ∀ (W : Duals d (palette μ)) (χ : P → ℝ), Test χ → (∫ y, χ y) ≠ 0 →
    ∀ᶠ n : ℕ in atTop, ∀ U : Wire → P, x.Motion n (L n) U →
      checkMotion n (L n) W.D χ U = 0 → ∀ i ∈ L n, U i = 0

def RigidCore (x : Scene g) (n d : ℕ) (L : Finset Wire) :=
  ∃ N : Net (↥L) (↥(x.edges n L)) d,
    (∀ l, N.W l = dataAt n l) ∧ (∀ i k, (N.e i k).val = x.line i.val k) ∧
    N.Rigid ∧ N.Realizable

def RigidLemma := ∀ {g r : ℝ} {μ : Law g} {d : ℕ} {x : Scene g} {L : ℕ → Finset Wire},
  0 < g → Price g r → Maximal μ r d → x.Regular μ d L →
    ∀ᶠ n : ℕ in atTop, x.RigidCore n d (L n)
end Scene

/-- Elementary finite-dimensional completion of an injective measurement test. -/
def CompleteLemma := ∀ {ι κ : Type} {d : ℕ} (N : Net ι κ d), RankTest d N.W →
  ∀ F : (ι → P) →ₗ[ℝ] Gauge d, (∀ U, N.Tangent U → F U = 0 → ∀ i, U i = 0) → N.Rigid
end
end Four

/- Completion of the space of basic motions by an injective measurement test. -/
namespace Four
noncomputable section

variable {ι κ : Type} {d : ℕ}

/-- Every linear combination of the lifted coordinates is affine along each edge. -/
lemma Net.dot_flat (N : Net ι κ d) (i : κ) (a : Vec (Ext d)) :
    Flat (fun k => (N.W (N.e i k)).1.v) (fun k => a ⬝ᵥ N.col (N.e i k)) := by
  have h := N.flat i
  unfold Flat at h
  choose b c hbc using h
  refine ⟨a ⬝ᵥ b, a ⬝ᵥ c, fun k => ?_⟩
  have hcol : N.col (N.e i k) = b + (N.W (N.e i k)).1.v • c :=
    funext fun j => hbc j k
  simp only [hcol, dotProduct_add, dotProduct_smul, smul_eq_mul]

private lemma tangent_basic (N : Net ι κ d) (a b h : Vec (Ext d)) :
    N.Tangent (fun i => basic a b h (N.W i)) := by
  intro i
  obtain ⟨x, hx⟩ := N.along i
  -- At the intersection time the multiplier of the h term is constant.
  obtain ⟨u, v, huv⟩ := N.dot_flat i (b + N.t i • a + x • h)
  refine ⟨u, v, fun k => Eq.trans ?_ (huv k)⟩
  simp only [basic, Net.col, add_dotProduct, smul_dotProduct, smul_eq_mul]
  rw [← hx k]
  ring

private lemma tangent_sub (N : Net ι κ d) {U V : ι → P} (hU : N.Tangent U)
    (hV : N.Tangent V) : N.Tangent (U - V) := by
  intro i
  obtain ⟨a, b, hu⟩ := hU i
  obtain ⟨c, e, hv⟩ := hV i
  refine ⟨a - c, b - e, fun k => ?_⟩
  simp only [Pi.sub_apply, Prod.fst_sub, Prod.snd_sub]
  linear_combination hu k - hv k

-- The two scalar parameters supply the intercept coefficients of a and b.
private def paramA : Gauge d →ₗ[ℝ] Vec (Ext d) where
  toFun p := fun
    | none => p.2.2.2.1
    | some j => p.1 j
  map_add' _ _ := by funext j; cases j <;> rfl
  map_smul' _ _ := by funext j; cases j <;> rfl

private def paramB : Gauge d →ₗ[ℝ] Vec (Ext d) where
  toFun p := fun
    | none => p.2.2.2.2
    | some j => p.2.1 j
  map_add' _ _ := by funext j; cases j <;> rfl
  map_smul' _ _ := by funext j; cases j <;> rfl

-- Omit the unit coefficient of h, which is fixed at zero in RankTest.
private def paramH : Gauge d →ₗ[ℝ] Vec (Ext d) where
  toFun p := fun
    | none => p.2.2.1 none
    | some none => 0
    | some (some j) => p.2.2.1 (some j)
  map_add' _ _ := by
    funext j
    rcases j with _ | (_ | j)
    · rfl
    · exact (zero_add (0 : ℝ)).symm
    · rfl
  map_smul' r _ := by
    funext j
    rcases j with _ | (_ | j)
    · rfl
    · exact (smul_zero r : r • (0 : ℝ) = 0).symm
    · rfl

private def basicMotion (N : Net ι κ d) : Gauge d →ₗ[ℝ] (ι → P) where
  toFun p i := basic (paramA p) (paramB p) (paramH p) (N.W i)
  map_add' p q := by
    funext i
    apply Prod.ext <;> simp [basic, add_dotProduct] <;> ring
  map_smul' r p := by
    funext i
    apply Prod.ext <;> simp [basic, smul_dotProduct] <;> ring

private lemma basicMotion_eq_zero (N : Net ι κ d) (hr : RankTest d N.W) (p : Gauge d)
    (hp : ∀ i, basicMotion N p i = 0) : p = 0 := by
  obtain ⟨ha, hh⟩ := hr (paramA p) (paramH p) rfl (fun i => congrArg Prod.fst (hp i))
  have hb : paramB p = 0 := by
    refine (hr (paramB p) 0 rfl ?_).1
    intro i
    simpa [basicMotion, basic, hh] using congrArg Prod.snd (hp i)
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)))
  · exact funext fun j => congrFun ha (some j)
  · exact funext fun j => congrFun hb (some j)
  · funext j
    cases j with
    | none => exact congrFun hh none
    | some j => exact congrFun hh (some (some j))
  · exact congrFun ha none
  · exact congrFun hb none

theorem completeLemma : CompleteLemma := by
  intro ι κ d N hr F hF
  have ht (p : Gauge d) : N.Tangent (basicMotion N p) :=
    tangent_basic N (paramA p) (paramB p) (paramH p)
  have hinj : Function.Injective (F.comp (basicMotion N)) := by
    refine (injective_iff_map_eq_zero _).2 fun p hp => ?_
    exact basicMotion_eq_zero N hr p (hF _ (ht p) hp)
  refine ⟨hr, ?_⟩
  intro U hU
  -- Only the parameter space needs to be finite dimensional.
  obtain ⟨p, hp⟩ := LinearMap.surjective_of_injective hinj (F U)
  have hz : F (U - basicMotion N p) = 0 := by
    rw [map_sub]
    exact sub_eq_zero.mpr hp.symm
  refine ⟨paramA p, paramB p, paramH p, rfl, fun i => ?_⟩
  exact sub_eq_zero.mp (hF _ (tangent_sub N hU (ht p)) hz i)

end
end Four

/- The linear gauge of a motion and its eventual injectivity on regular cores. -/
namespace Four
noncomputable section
open Filter Topology MeasureTheory Finset

/-- At a fixed position the wave, and hence its integral, varies linearly with the motion. -/
private lemma probe_linear {φ : P → ℝ} (hφ : Test φ) (h : Hue → ℝ) (s : Deck)
    (a b : ℝ) (u v : P) :
    beam φ (probeTag h) (s, a • u + b • v) =
      a * beam φ (probeTag h) (s, u) + b * beam φ (probeTag h) (s, v) := by
  have hi (w : P) : Integrable (fun t => φ (Jet.pos (s,w) t) * wave w t) :=
    beam_integrable (s,w) hφ.pulse.1 hφ.compact continuous_snd
  simp only [beam_probe, Jet.s, Jet.u, ← integral_const_mul]
  rw [← integral_add (((hi u).const_mul (h s.1)).const_mul a)
    (((hi v).const_mul (h s.1)).const_mul b)]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only [Jet.pos, Jet.s, Jet.b, wave, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul]
  ring

private lemma array_linear (n : ℕ) (L : Finset Wire) {d : ℕ} (D : Hue → Vec (Axis d))
    (a b : ℝ) (U V : Wire → P) {φ : P → ℝ} (hφ : Test φ) :
    array n L D (a • U + b • V) φ = a • array n L D U φ + b • array n L D V φ := by
  funext j
  simp only [array, Pi.add_apply, Pi.smul_apply, smul_eq_mul, probe_linear hφ,
    sum_add_distrib, ← mul_sum, add_div, mul_div_assoc]

private lemma checkMotion_linear (n : ℕ) (L : Finset Wire) {d : ℕ} (D : Hue → Vec (Axis d))
    {χ : P → ℝ} (ht : Test χ) (a b : ℝ) (U V : Wire → P) :
    checkMotion n L D χ (a • U + b • V) =
      a • checkMotion n L D χ U + b • checkMotion n L D χ V := by
  have h {φ : P → ℝ} (hφ : Test φ) := array_linear n L D a b U V hφ
  unfold checkMotion gauge
  rw [h ht, h (ht.part_ok eT), h (ht.part_ok eX),
    h ((ht.part_ok eX).part_ok eX), h ((ht.part_ok eT).part_ok eT)]
  rfl

/-- The finite test measurements, packaged as a real linear map. -/
def motionGauge (n : ℕ) (L : Finset Wire) {d : ℕ} (D : Hue → Vec (Axis d))
    (χ : P → ℝ) (ht : Test χ) : (Wire → P) →ₗ[ℝ] Gauge d where
  toFun := checkMotion n L D χ
  map_add' U V := by
    simpa only [one_smul] using checkMotion_linear n L D ht 1 1 U V
  map_smul' a U := by
    simpa only [zero_smul, add_zero, RingHom.id_apply] using checkMotion_linear n L D ht a 0 U U

lemma motionGauge_apply (n : ℕ) (L : Finset Wire) {d : ℕ} (D : Hue → Vec (Axis d))
    (χ : P → ℝ) (ht : Test χ) (U : Wire → P) :
    motionGauge n L D χ ht U = checkMotion n L D χ U := rfl

/-- The five measurements pass to the corresponding first signals in a jet sample. -/
private lemma checkMotion_limit {L : ℕ → Finset Wire} {U : ℕ → Wire → P} {k : Filter ℕ}
    {ρ : Measure Jet} (hs : SampleJets L U k ρ) {d : ℕ} {D : Hue → Vec (Axis d)}
    (hD : Continuous D) {χ : P → ℝ} (ht : Test χ) :
    Tendsto (fun n => checkMotion n (L n) D χ (U n)) k (𝓝 (gauge χ (first ρ D))) := by
  have hc {φ : P → ℝ} (hφ : Test φ) (j : Axis d) :
      Tendsto (fun n => array n (L n) D (U n) φ j) k (𝓝 (first ρ D φ j)) :=
    hs.one (beam φ (probeTag fun s => D s j))
      (beam_cont hφ.pulse.1 hφ.compact (cont_probeTag ((continuous_apply j).comp hD)))
  have ha {φ : P → ℝ} (hφ : Test φ) :
      Tendsto (fun n => array n (L n) D (U n) φ) k (𝓝 (first ρ D φ)) :=
    tendsto_pi_nhds.mpr (hc hφ)
  exact (ha ht).prodMk_nhds ((ha (ht.part_ok eT)).prodMk_nhds
    ((ha (ht.part_ok eX)).prodMk_nhds
      ((hc ((ht.part_ok eX).part_ok eX) none).prodMk_nhds
        (hc ((ht.part_ok eT).part_ok eT) (some none)))))

private lemma checkMotion_congr (n : ℕ) (L : Finset Wire) {d : ℕ} (D : Hue → Vec (Axis d))
    (χ : P → ℝ) {U V : Wire → P} (h : ∀ l ∈ L, U l = V l) :
    checkMotion n L D χ U = checkMotion n L D χ V := by
  unfold checkMotion
  refine congrArg (gauge χ) ?_
  funext φ j
  unfold array
  refine congrArg (fun x : ℝ => x / n) (sum_congr rfl ?_)
  intro l hl
  rw [h l hl]

namespace Scene

/-- Rescale a nonzero kernel vector on the finite core and extend by zero off it.
All four wires of each edge are in the core, so the rescaled affine witnesses still work. -/
private lemma normalize_kernel {g : ℝ} {x : Scene g} {n : ℕ} {L : Finset Wire}
    {d : ℕ} {D : Hue → Vec (Axis d)} {χ : P → ℝ} (ht : Test χ)
    {U : Wire → P} (hm : x.Motion n L U) (hz : checkMotion n L D χ U = 0)
    {i : Wire} (hi : i ∈ L) (hne : U i ≠ 0) :
    ∃ V : Wire → P, (∀ l, ‖V l‖ ≤ 1/8 ∧ (l ∉ L → V l = 0)) ∧
      x.Motion n L V ∧ checkMotion n L D χ V = 0 ∧ ∃ l ∈ L, ‖V l‖ = 1/8 := by
  classical
  obtain ⟨j, hj, hmax⟩ := L.exists_max_image (fun l => ‖U l‖) ⟨i, hi⟩
  have hjpos : 0 < ‖U j‖ := (norm_pos_iff.mpr hne).trans_le (hmax i hi)
  let c : ℝ := (1/8) / ‖U j‖
  have hc : 0 < c := by unfold c; positivity
  have hcj : ‖c • U j‖ = 1/8 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc]
    exact div_mul_cancel₀ _ hjpos.ne'
  let V : Wire → P := fun l => if l ∈ L then c • U l else 0
  have hV (l : Wire) (hl : l ∈ L) : V l = c • U l := if_pos hl
  refine ⟨V, ?_, ?_, ?_, j, hj, by rw [hV _ hj, hcj]⟩
  · intro l
    by_cases hl : l ∈ L
    · refine ⟨?_, fun hn => (hn hl).elim⟩
      rw [hV _ hl, ← hcj, norm_smul, norm_smul]
      exact mul_le_mul_of_nonneg_left (hmax l hl) (norm_nonneg _)
    · norm_num [V, hl]
  · intro p hp
    obtain ⟨a, b, hab⟩ := hm p hp
    refine ⟨c * a, c * b, fun k => ?_⟩
    have hk : x.line p k ∈ L := (mem_filter.mp hp).2.2 k
    dsimp only at hab ⊢
    rw [hV _ hk, Prod.smul_snd, Prod.smul_fst, smul_eq_mul, smul_eq_mul,
      mul_left_comm _ c, ← mul_add, hab k, mul_add, mul_left_comm c]
  · calc
      checkMotion n L D χ V = checkMotion n L D χ (c • U) := checkMotion_congr n L D χ hV
      _ = c • checkMotion n L D χ U := map_smul (motionGauge n L D χ ht) c U
      _ = 0 := by rw [hz, smul_zero]

/-- Frequent failures of injectivity would give a nonzero limiting jet sample with
vanishing gauge, contrary to the signal constraints of a harmonious sample. -/
theorem kernelLemma : KernelLemma := by
  intro g r μ d x L hg hp hmax hx W χ ht hi
  let good (n : ℕ) := ∀ U : Wire → P, x.Motion n (L n) U →
    checkMotion n (L n) W.D χ U = 0 → ∀ i ∈ L n, U i = 0
  change ∀ᶠ n in atTop, good n
  by_contra h
  let k := (atTop : Filter ℕ) ⊓ 𝓟 {n | ¬ good n}
  have hk : k ≤ atTop := inf_le_left
  have hne : k.NeBot := frequently_iff_neBot.mp (not_eventually.mp h)
  have hbad : ∀ᶠ n in k, ¬ good n :=
    (eventually_mem_principal {n | ¬ good n}).filter_mono inf_le_right
  have aux (n : ℕ) : ∃ U : Wire → P, (∀ l, ‖U l‖ ≤ 1/8 ∧ (l ∉ L n → U l = 0)) ∧
      (¬ good n → x.Motion n (L n) U ∧ checkMotion n (L n) W.D χ U = 0 ∧
        ∃ l ∈ L n, ‖U l‖ = 1/8) := by
    by_cases hn : good n
    · refine ⟨0, ?_, fun h' => (h' hn).elim⟩
      intro l
      norm_num
    · unfold good at hn
      push Not at hn
      obtain ⟨U, hm, hz, i, hil, hu⟩ := hn
      obtain ⟨V, hs, hv⟩ := normalize_kernel ht hm hz hil hu
      exact ⟨V, hs, fun _ => hv⟩
  choose U hu hv using aux
  have hs : small U L := hu
  have hm := hbad.mono fun n hn => (hv n hn).1
  have hz := hbad.mono fun n hn => (hv n hn).2.1
  have he := hbad.mono fun n hn => (hv n hn).2.2
  obtain ⟨k', hk', hne', ρ, hρ, hb, hj⟩ := jetExtract hk hg hmax hx hs hm he
  have hh := harmony (hk'.trans hk) hg hmax hx hs (hm.filter_mono hk') hj
  apply gauge_ne hg hp hmax hb hh W χ ht hi
  exact tendsto_nhds_unique_of_eventuallyEq (checkMotion_limit hj W.cd ht)
    tendsto_const_nhds (hz.filter_mono hk')

end Scene
end
end Four

/- Eventual independence of the first components of the basic motions. -/
namespace Four.Scene
noncomputable section
open Filter MeasureTheory

variable {d : ℕ}

/-- The coordinates of the lift other than the constant one. -/
private def skipUnit : Axis d → Ext d
  | none => none
  | some i => some (some i)

private def rankRow (d : ℕ) (p : Deck) : Vec (Ext d ⊕ Axis d) :=
  Sum.elim (lift d p) (p.1.v • (fun i => lift d p (skipUnit i)))

private lemma cont_rankRow (d : ℕ) : Continuous (rankRow d) := by
  refine continuous_pi fun i => ?_
  rcases i with i | i
  · exact (continuous_apply i).comp (cont_lift d)
  · exact (cont_vel.comp continuous_fst).mul ((continuous_apply (skipUnit i)).comp (cont_lift d))

private def rankCoeffs (a h : Vec (Ext d)) : Vec (Ext d ⊕ Axis d) :=
  Sum.elim a (fun i => h (skipUnit i))

private lemma rankCoeffs_surj (u : Vec (Ext d ⊕ Axis d)) :
    ∃ a h : Vec (Ext d), h (unitIx d) = 0 ∧ rankCoeffs a h = u := by
  let h : Vec (Ext d)
    | none => u (.inr none)
    | some none => 0
    | some (some i) => u (.inr (some i))
  refine ⟨fun i => u (.inl i), h, rfl, ?_⟩
  funext i
  rcases i with i | (_ | i) <;> rfl

private lemma rankRow_dot {a h : Vec (Ext d)} (h0 : h (unitIx d) = 0) (p : Deck) :
    rankCoeffs a h ⬝ᵥ rankRow d p = a ⬝ᵥ lift d p + p.1.v * (h ⬝ᵥ lift d p) := by
  rw [dotProduct, Fintype.sum_sum_type]
  change a ⬝ᵥ lift d p + (fun i => h (skipUnit i)) ⬝ᵥ
    (p.1.v • (fun i => lift d p (skipUnit i))) = _
  rw [dotProduct_smul, smul_eq_mul]
  change h (some none) = 0 at h0
  simp only [dotProduct, Ext, Axis, Fintype.sum_option, skipUnit, h0, zero_mul, zero_add]

/-- Varying the intercept detects the two intercept coefficients. On the zero
section the cubic identity leaves only the ambiguity removed by `h0`. -/
private lemma rank_limit {g r : ℝ} {μ : Law g} (hg : 0 < g) (hp : Price g r)
    (hm : Maximal μ r d) {a h : Vec (Ext d)} (h0 : h (unitIx d) = 0)
    (hv : ∀ᵐ s ∂palette μ, ∀ b : ℝ, |b| < 1 →
      a ⬝ᵥ lift d (s,b) + s.v * (h ⬝ᵥ lift d (s,b)) = 0) : a = 0 ∧ h = 0 := by
  let A : Vec (Axis d) := fun i => a (some i)
  let H : Vec (Axis d) := fun i => h (some i)
  have hz : ∀ᵐ s ∂palette μ, a none + h none * s.v = 0 ∧
      A ⬝ᵥ zed d s + s.v * (H ⬝ᵥ zed d s) = 0 := by
    filter_upwards [hv] with s hs
    have hdot (u : Vec (Ext d)) (b : ℝ) :
        u ⬝ᵥ lift d (s,b) = u none * b + (fun i => u (some i)) ⬝ᵥ zed d s := by
      rw [dotProduct, Fintype.sum_option]
      rfl
    have hz := hs 0 (by norm_num)
    have hh := hs (1/2) (by norm_num)
    simp only [hdot, mul_zero, zero_add] at hz hh
    exact ⟨by linear_combination 2 * hh - 2 * hz, hz⟩
  obtain ⟨ha, hh⟩ := hm.velocities hg (a none) (h none) (hz.mono fun _ hs => hs.1)
  obtain ⟨K, L, hK, hH, hA⟩ := cubicLemma hg hp hm ((2 : ℝ) • A) H 0 (by
    filter_upwards [hz] with s hs
    rw [smul_dotProduct, smul_eq_mul, zero_dotProduct]
    linear_combination 2 * hs.2)
  have hK0 : K = 0 := by simpa [eOne] using (congrFun hK none).symm
  have hL0 : L = 0 := by
    have hH0 : H none = 0 := h0
    simpa [hH0, hK0, eOne] using (congrFun hH none).symm
  simp [hK0, hL0] at hA hH
  constructor
  · funext i
    rcases i with _ | i
    · exact ha
    · exact congrFun hA i
  · funext i
    rcases i with _ | i
    · exact hh
    · exact congrFun hH i

theorem rankLemma : RankLemma := by
  intro g r μ d x L hg hp hm hx
  obtain ⟨c, _, hc⟩ := hx.core
  have hs := coreSampleLemma hx.typical.1 (hx.typical.law hm.ext.1 hm.spend) hc
  have hf := sampleRankLemma aperture_hull hs (rankRow d) (cont_rankRow d) (by
    intro u hu
    obtain ⟨a, h, h0, rfl⟩ := rankCoeffs_surj u
    simp_rw [rankRow_dot h0] at hu
    obtain ⟨rfl, rfl⟩ := rank_limit hg hp hm h0 hu
    funext i
    cases i <;> rfl)
  filter_upwards [hf] with n hn a h h0 he
  have hz : rankCoeffs a h = 0 := by
    apply hn
    intro l hl
    rw [rankRow_dot h0]
    exact he ⟨l, hl⟩
  constructor
  · funext i
    exact congrFun hz (.inl i)
  · funext i
    rcases i with _ | (_ | i)
    · exact congrFun hz (.inr none)
    · exact h0
    · exact congrFun hz (.inr (some i))

end
end Four.Scene

/- Rescale the induced finite scene and transfer the motion test to its net. -/
namespace Four
noncomputable section
open Filter MeasureTheory Finset

namespace Scene

private lemma hits_rescale (t : ℝ) {l p : P} (h : Hits l p) :
    Hits (l.1, l.2 / t) (p.1 / t, p.2 / t) := by
  change p.2 / t = l.2 / t + p.1 / t * l.1
  rw [show p.2 = l.2 + p.1 * l.1 from h, add_div, div_mul_eq_mul_div]

/-- Rescaling intercepts takes approximable configurations to approximable ones.
Use the inverse dilation to rule out a new fivefold intersection. -/
private lemma rescale_closure {ι κ : Type} {e : κ → Slot → ι} {w : ι → P}
    {t : ℝ} (ht : t ≠ 0) (hw : w ∈ closure {v | Plain e v}) :
    (fun i => ((w i).1, (w i).2 / t)) ∈ closure {v | Plain e v} := by
  let f : (ι → P) → ι → P := fun v i => ((v i).1, (v i).2 / t)
  have hc : Continuous f := continuous_pi fun i =>
    (continuous_apply i).fst.prodMk ((continuous_apply i).snd.div_const t)
  have hm : Set.MapsTo f {v | Plain e v} {v | Plain e v} := by
    rintro v ⟨hv, he, hn⟩
    refine ⟨hv, ?_, ?_⟩
    · intro a
      obtain ⟨p, hp⟩ := he a
      exact ⟨(p.1 / t, p.2 / t), fun k => hits_rescale t (hp k)⟩
    · rintro u hu ⟨p, hp⟩
      apply hn u hu
      refine ⟨(p.1 * t, p.2 * t), fun i => ?_⟩
      have hi : p.2 = (v (u i)).2 / t + p.1 * (v (u i)).1 := hp i
      change p.2 * t = (v (u i)).2 + p.1 * t * (v (u i)).1
      rw [hi, add_mul, div_mul_cancel₀ _ ht, mul_right_comm p.1]
  exact hm.closure hc hw

variable {g : ℝ} (x : Scene g)

open scoped Classical in
private def edgeLine (n : ℕ) (L : Finset Wire) (i : ↥(x.edges n L)) (k : Slot) : ↥L :=
  ⟨x.line i.val k, (mem_filter.mp i.property).2.2 k⟩

open scoped Classical in
private def coreNet {d : ℕ} (hg : 0 < g) (hf : Fits d x) (n : ℕ) (L : Finset Wire) :
    Net (↥L) (↥(x.edges n L)) d where
  W l := dataAt n l.val
  e := edgeLine x n L
  t i := (x.pos i.val).1 / n
  ord i := by
    have hi : x.live i.val := (mem_filter.mp i.property).2.1
    change StrictMono (x.vel i.val)
    exact fun k m hkm => (lt_add_of_pos_right _ hg).trans_le
      (x.gap (x.line_mem hi k) (x.line_mem hi m) hkm)
  along i := ⟨(x.pos i.val).2 / n, fun k => (hits_rescale n (x.hits i.val k)).symm⟩
  flat i j := by
    cases j with
    | none =>
      refine ⟨(x.pos i.val).2 / n, -((x.pos i.val).1 / n), fun k => ?_⟩
      change (x.line i.val k).b / n = (x.pos i.val).2 / n +
        (x.line i.val k).v * -((x.pos i.val).1 / n)
      rw [mul_neg, mul_comm, ← sub_eq_add_neg]
      exact eq_sub_of_add_eq (hits_rescale n (x.hits i.val k)).symm
    | some j => exact hf j i.val (mem_filter.mp i.property).2.1

/-- Pick one active port per wire. The link relation tests wire identity, so
this gives a pattern even when different wires have identical coordinates. -/
private lemma coreNet_realizable {d n : ℕ} {L : Finset Wire} (hg : 0 < g) (hf : Fits d x)
    (hn : 0 < n) (hL : (L : Set Wire) ⊆ x.lines) : (coreNet x hg hf n L).Realizable := by
  classical
  have ports : ∀ l : ↥L, ∃ a : Port, x.live a.1 ∧ x.line a.1 a.2 = l.val := by
    intro l
    obtain ⟨i, hi, k, he⟩ := hL l.property
    exact ⟨(i, k), hi, he⟩
  choose h ha he using ports
  let c : ↥(x.edges n L) → Z := Subtype.val
  have hc : ∀ i, x.live (c i) := fun i => (mem_filter.mp i.property).2.1
  have hp : x.raw.Pattern (edgeLine x n L) h c := by
    refine ⟨ha, ?_, hc, ?_⟩
    · intro l m hlm
      have eq := (x.linked_iff (a := h l) (b := h m) (ha l) (ha m)).mp hlm
      exact Subtype.ext ((he l).symm.trans (eq.trans (he m)))
    · intro i k
      exact (x.linked_iff (a := h (edgeLine x n L i k)) (b := (c i, k))
        (ha _) (hc i)).mpr (he _)
  have hw : (fun l : ↥L => l.val.pt) ∈ closure {w | Plain (edgeLine x n L) w} := by
    have eq : (fun l => (x.line (h l).1 (h l).2).pt) = fun l : ↥L => l.val.pt :=
      funext fun l => congrArg Wire.pt (he l)
    rw [← eq]
    exact x.good.approx _ _ _ _ _ hp
  exact rescale_closure (t := n) (by exact_mod_cast hn.ne') hw

open scoped Classical in
/-- Extend a variation on the finite net by zero off its wires. -/
private def extendMotion (L : Finset Wire) : (↥L → P) →ₗ[ℝ] (Wire → P) where
  toFun U l := if h : l ∈ L then U ⟨l, h⟩ else 0
  map_add' U V := by
    funext l
    by_cases hl : l ∈ L <;> simp [hl]
  map_smul' a U := by
    funext l
    by_cases hl : l ∈ L <;> simp [hl]

private lemma extendMotion_mem {L : Finset Wire} (U : ↥L → P) (l : ↥L) :
    extendMotion L U l.val = U l := dif_pos l.property

private lemma coreNet_motion {d n : ℕ} {L : Finset Wire} (hg : 0 < g) (hf : Fits d x)
    (U : ↥L → P) (hU : (coreNet x hg hf n L).Tangent U) :
    x.Motion n L (extendMotion L U) := by
  intro i hi
  have he (k : Slot) : extendMotion L U (x.line i k) = U (edgeLine x n L ⟨i, hi⟩ k) :=
    extendMotion_mem U (edgeLine x n L ⟨i, hi⟩ k)
  simp only [he]
  exact hU ⟨i, hi⟩

theorem rigidLemma (hr : RankLemma) (hk : KernelLemma) (hc : CompleteLemma)
    (hlin : ∀ (n : ℕ) (L : Finset Wire) {d : ℕ} (D : Hue → Vec (Axis d)) (χ : P → ℝ),
      Test χ → ∃ F : (Wire → P) →ₗ[ℝ] Gauge d, ∀ U, F U = checkMotion n L D χ U) :
    RigidLemma := by
  intro g r μ d x L hg hp hm hx
  obtain ⟨W⟩ := dualLemma hg hm
  obtain ⟨χ, ht, -, -, hχ, -⟩ := identityTest 1 zero_lt_one
  have hχ0 : (∫ y, χ y) ≠ 0 := hχ.trans_ne one_ne_zero
  obtain ⟨_, _, hcore⟩ := hx.core
  filter_upwards [hr hg hp hm hx, hk hg hp hm hx W χ ht hχ0,
    eventually_gt_atTop (0 : ℕ)] with n hrank hker hn
  let N := coreNet x hg hx.fits n (L n)
  have hsub : (L n : Set Wire) ⊆ x.lines := fun _ hl =>
    (hx.typical.1.zone_mem.mp (hcore.sub n hl)).1
  refine ⟨N, fun _ => rfl, fun _ _ => rfl, ?_, coreNet_realizable x hg hx.fits hn hsub⟩
  obtain ⟨F, hF⟩ := hlin n (L n) W.D χ ht
  apply hc N hrank (F.comp (extendMotion (L n)))
  intro U hU hzero l
  have hz : checkMotion n (L n) W.D χ (extendMotion (L n) U) = 0 := by
    rw [← hF]
    exact hzero
  have hmot := coreNet_motion x hg hx.fits U hU
  exact (extendMotion_mem U l).symm.trans (hker _ hmot hz _ l.property)

end Scene
end
end Four
