import FormalConjecturesUtil

/-! A stationary weak (1,1) maximal inequality for centered squares in the rank lattice `ℤ²`. -/

open MeasureTheory Filter
open scoped ENNReal Topology

namespace Erdos104.SquareMax

abbrev Grid := ℤ × ℤ

/-- Lattice sites within sup distance `r` of `x`, including the boundary. -/
def sq (x : Grid) (r : ℕ) : Finset Grid :=
  (Finset.Icc (x.1 - r) (x.1 + r)) ×ˢ (Finset.Icc (x.2 - r) (x.2 + r))

lemma mem_sq {x y : Grid} {r : ℕ} : y ∈ sq x r ↔
    (x.1 - r ≤ y.1 ∧ y.1 ≤ x.1 + r) ∧ (x.2 - r ≤ y.2 ∧ y.2 ≤ x.2 + r) := by
  simp only [sq, Finset.mem_product, Finset.mem_Icc]

@[simp] lemma card_sq (x : Grid) (r : ℕ) : (sq x r).card = (2*r + 1)^2 := by
  simp only [sq, Finset.card_product, Int.card_Icc]
  have h (a : ℤ) : (a + ↑r + 1 - (a - ↑r)).toNat = 2*r+1 := by omega
  simp [h, pow_two]

@[simp] lemma self_mem_sq (x : Grid) (r : ℕ) : x ∈ sq x r := by
  rw [mem_sq]; omega

lemma mem_double_of_touch {x y : Grid} {r s : ℕ} (hs : s ≤ r)
    (h : ¬ Disjoint (sq y s) (sq x r)) : y ∈ sq x (2*r) := by
  obtain ⟨z, hz₁, hz₂⟩ := Finset.not_disjoint_iff.mp h
  rw [mem_sq] at hz₁ hz₂ ⊢
  omega

/-- The finite centered lattice-square covering estimate. Each bad origin in `S` has a
square with excess mass ≥ `a * card`; all the squares used lie in `U`. -/
theorem finite_max {a : ℝ≥0∞} {w : Grid → ℝ≥0∞} (r : Grid → ℕ) (S U : Finset Grid)
    (hs : ∀ x ∈ S, sq x (r x) ⊆ U)
    (hbad : ∀ x ∈ S, a * (sq x (r x)).card ≤ ∑ i ∈ sq x (r x), w i) :
    a * S.card ≤ 4 * ∑ i ∈ U, w i := by
  classical
  induction S using Finset.strongInductionOn generalizing U with
  | _ S ih =>
    by_cases he : S.Nonempty
    · obtain ⟨x, hx, hmax⟩ := S.exists_max_image r he
      let Q := sq x (r x)
      let T := S.filter (fun y => Disjoint (sq y (r y)) Q)
      have hTS : T ⊆ S := Finset.filter_subset _ _
      have hxT : x ∉ T := by
        intro hm
        exact Finset.disjoint_left.mp (Finset.mem_filter.mp hm).2 (self_mem_sq x _) (self_mem_sq x _)
      have hT : T ⊂ S := Finset.ssubset_iff_of_subset hTS |>.2 ⟨x,hx,hxT⟩
      have hQ : Q ⊆ U := hs x hx
      have htQ : ∀ y ∈ T, sq y (r y) ⊆ U \ Q := by
        intro y hy z hz
        obtain ⟨hyS, hdis⟩ := Finset.mem_filter.mp hy
        exact Finset.mem_sdiff.mpr ⟨hs y hyS hz, fun hzQ => Finset.disjoint_left.mp hdis hz hzQ⟩
      have h_ind := ih T hT (U \ Q) htQ (fun y hy => hbad y (hTS hy))
      have hclose : S \ T ⊆ sq x (2*r x) := by
        intro y hy
        obtain ⟨hyS, hyT⟩ := Finset.mem_sdiff.mp hy
        apply mem_double_of_touch (hmax y hyS)
        exact fun h => hyT (Finset.mem_filter.mpr ⟨hyS,h⟩)
      have hc : (S \ T).card ≤ 4 * Q.card := by
        refine (Finset.card_le_card hclose).trans ?_
        simp only [Q, card_sq]
        ring_nf; omega
      have hp : a * ((S \ T).card : ℝ≥0∞) ≤ 4 * ∑ i ∈ Q, w i := calc
        _ ≤ a * ((4 * Q.card : ℕ) : ℝ≥0∞) := by gcongr
        _ = 4 * (a * Q.card) := by push_cast; ring
        _ ≤ _ := by gcongr; exact hbad x hx
      rw [← Finset.card_sdiff_add_card_eq_card hTS, Nat.cast_add, mul_add]
      refine (add_le_add hp h_ind).trans ?_
      rw [← mul_add, add_comm, Finset.sum_sdiff hQ]
    · simp [Finset.not_nonempty_iff_eq_empty.mp he]

lemma sq_image (x : Grid) (r : ℕ) : sq x r = (sq 0 r).image (fun z => x + z) := by
  ext y
  simp only [Finset.mem_image]
  constructor
  · intro hy
    refine ⟨y-x, ?_, by abel⟩
    rw [mem_sq] at hy ⊢
    simp only [Prod.fst_zero, Prod.snd_zero, Prod.fst_sub, Prod.snd_sub] at *
    omega
  · rintro ⟨z,hz,rfl⟩
    rw [mem_sq] at hz ⊢
    simp only [Prod.fst_zero, Prod.snd_zero, Prod.fst_add, Prod.snd_add] at *
    omega

section Transference
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Sum of a stationary observable over the centered square. -/
noncomputable def ssum (τ : Grid → Ω → Ω) (f : Ω → ℝ≥0∞) (r : ℕ) (ω : Ω) : ℝ≥0∞ :=
  ∑ z ∈ sq 0 r, f (τ z ω)

/-- Truncated exceedance event for centered-square averages. -/
def exc (τ : Grid → Ω → Ω) (f : Ω → ℝ≥0∞) (a : ℝ≥0∞) (L : ℕ) : Set Ω :=
  ⋃ r ∈ Set.Iic L, {ω | a * (sq 0 r).card ≤ ssum τ f r ω}

omit [MeasurableSpace Ω] in
lemma mem_exc {τ : Grid → Ω → Ω} {f : Ω → ℝ≥0∞} {a : ℝ≥0∞} {L : ℕ} {ω : Ω} :
    ω ∈ exc τ f a L ↔ ∃ r ≤ L, a * (sq 0 r).card ≤ ssum τ f r ω := by simp [exc]

lemma measurable_exc {τ : Grid → Ω → Ω} (hτ : ∀ z, Measurable (τ z))
    {f : Ω → ℝ≥0∞} (hf : Measurable f) (a : ℝ≥0∞) (L : ℕ) : MeasurableSet (exc τ f a L) := by
  apply MeasurableSet.biUnion (Set.to_countable _)
  intro r _
  exact measurableSet_le measurable_const (Finset.measurable_sum _ (fun z _ => hf.comp (hτ z)))

omit [MeasurableSpace Ω] in
private lemma exc_pointwise {τ : Grid → Ω → Ω} (hadd : ∀ x y ω, τ y (τ x ω) = τ (x+y) ω)
    (f : Ω → ℝ≥0∞) (a : ℝ≥0∞) (L : ℕ) (ω : Ω) :
    a * (∑ x ∈ sq 0 L, (exc τ f a L).indicator 1 (τ x ω)) ≤ 4 * ssum τ f (2*L) ω := by
  classical
  let S := (sq 0 L).filter (fun x => τ x ω ∈ exc τ f a L)
  have hex : ∀ x ∈ S, ∃ r, r ≤ L ∧ a * (sq 0 r).card ≤ ssum τ f r (τ x ω) :=
    fun _ h => mem_exc.mp (Finset.mem_filter.mp h).2
  let r (x : Grid) : ℕ := if h : x ∈ S then (hex x h).choose else 0
  have hr : ∀ x ∈ S, r x ≤ L ∧ a * (sq 0 (r x)).card ≤ ssum τ f (r x) (τ x ω) := by
    intro x hx
    simpa only [r, dif_pos hx] using (hex x hx).choose_spec
  have hs : ∀ x ∈ S, sq x (r x) ⊆ sq 0 (2*L) := by
    intro x hx y hy
    have h1 := (hr x hx).1
    have h2 := (Finset.mem_filter.mp hx).1
    rw [mem_sq] at hy h2 ⊢
    omega
  have hbad : ∀ x ∈ S, a * (sq x (r x)).card ≤ ∑ i ∈ sq x (r x), f (τ i ω) := by
    intro x hx
    rw [card_sq, sq_image, Finset.sum_image (by intro z _ y _ h; exact add_left_cancel h)]
    simpa only [card_sq, ssum, hadd] using (hr x hx).2
  simp only [Set.indicator_apply, Pi.one_apply, Finset.sum_boole]
  exact finite_max r S _ hs hbad

/-- A measure-preserving rank-lattice shift has the centered-square weak (1,1)
maximal estimate, with universal constant `16` even without ergodicity. -/
theorem weak_max {τ : Grid → Ω → Ω} (hτ : ∀ z, MeasurePreserving (τ z) μ μ)
    (hadd : ∀ x y ω, τ y (τ x ω) = τ (x+y) ω) {f : Ω → ℝ≥0∞} (hf : Measurable f) (a : ℝ≥0∞) :
    a * μ (⋃ L, exc τ f a L) ≤ 16 * ∫⁻ ω, f ω ∂μ := by
  classical
  have hmono : Monotone (exc τ f a) := by
    intro L M hLM ω h
    obtain ⟨r,hr,hw⟩ := mem_exc.mp h
    exact mem_exc.mpr ⟨r,hr.trans hLM,hw⟩
  rw [hmono.measure_iUnion, ENNReal.mul_iSup]
  refine iSup_le (fun L => ?_)
  let A := exc τ f a L
  let I : Ω → ℝ≥0∞ := A.indicator 1
  have hs : MeasurableSet A := measurable_exc (fun z => (hτ z).measurable) hf a L
  have hI : Measurable I := measurable_const.indicator hs
  have hh := lintegral_mono (μ := μ) (exc_pointwise hadd f a L)
  change (∫⁻ ω, a * ∑ x ∈ sq 0 L, I (τ x ω) ∂μ) ≤
    ∫⁻ ω, 4 * ∑ z ∈ sq 0 (2*L), f (τ z ω) ∂μ at hh
  have hmI (z : Grid) : Measurable (fun ω => I (τ z ω)) := hI.comp (hτ z).measurable
  have hmf (z : Grid) : Measurable (fun ω => f (τ z ω)) := hf.comp (hτ z).measurable
  rw [lintegral_const_mul a (Finset.measurable_sum (sq 0 L) (fun z _ => hmI z)),
    lintegral_const_mul 4 (Finset.measurable_sum (sq 0 (2*L)) (fun z _ => hmf z)),
    lintegral_finsetSum (sq 0 L) (fun z _ => hmI z),
    lintegral_finsetSum (sq 0 (2*L)) (fun z _ => hmf z)] at hh
  simp only [(hτ _).lintegral_comp hI, (hτ _).lintegral_comp hf, I,
    lintegral_indicator_one hs, Finset.sum_const, nsmul_eq_mul] at hh
  let C : ℝ≥0∞ := (sq 0 L).card
  have hc : (sq 0 (2*L)).card ≤ 4*(sq 0 L).card := by rw [card_sq, card_sq]; ring_nf; omega
  have hc' : ((sq 0 (2*L)).card : ℝ≥0∞) ≤ 4*C := by dsimp [C]; exact_mod_cast hc
  have hC : C ≠ 0 := by simp [C, card_sq]
  have hCt : C ≠ ∞ := ENNReal.natCast_ne_top _
  apply (ENNReal.mul_le_mul_iff_right hC hCt).mp
  calc
    C * (a * μ A) = a * (C * μ A) := by ring
    _ ≤ 4 * ((sq 0 (2*L)).card * ∫⁻ ω, f ω ∂μ) := hh
    _ ≤ 4 * ((4*C) * ∫⁻ ω, f ω ∂μ) := by gcongr
    _ = C * (16 * ∫⁻ ω, f ω ∂μ) := by ring

omit [MeasurableSpace Ω] in
private lemma mem_iUnion_exc {τ : Grid → Ω → Ω} {f : Ω → ℝ≥0∞} {a : ℝ≥0∞} {ω : Ω} :
    ω ∈ ⋃ L, exc τ f a L ↔ ∃ r, a * (sq 0 r).card ≤ ssum τ f r ω := by
  rw [Set.mem_iUnion]
  simp only [mem_exc]
  constructor
  · rintro ⟨_, r, _, hr⟩; exact ⟨r,hr⟩
  · rintro ⟨r,hr⟩; exact ⟨r,r,le_rfl,hr⟩

/-- Integrable total token mass gives an almost surely quadratic bound on mass in *all*
lattice windows centered at the root. -/
theorem ae_bounded {τ : Grid → Ω → Ω} (hτ : ∀ z, MeasurePreserving (τ z) μ μ)
    (hadd : ∀ x y ω, τ y (τ x ω) = τ (x+y) ω) {f : Ω → ℝ≥0∞} (hf : Measurable f)
    (hfin : ∫⁻ ω, f ω ∂μ ≠ ∞) :
    ∀ᵐ ω ∂μ, ∃ N : ℕ, ∀ r, ssum τ f r ω < (N : ℝ≥0∞) * (sq 0 r).card := by
  classical
  rw [ae_iff]
  let B := {ω | ¬∃ N : ℕ, ∀ r, ssum τ f r ω < (N : ℝ≥0∞) * (sq 0 r).card}
  change μ B = 0
  have hb (N : ℕ) : B ⊆ ⋃ L, exc τ f N L := by
    intro ω hω
    apply mem_iUnion_exc.mpr
    change ¬∃ N : ℕ, ∀ r, _ < _ at hω
    push Not at hω
    exact hω N
  have hb' : ∀ N : ℕ, (N : ℝ≥0∞) * μ B ≤ 16 * ∫⁻ ω, f ω ∂μ := fun N =>
    (mul_le_mul_right (measure_mono (hb N)) _).trans (weak_max hτ hadd hf N)
  have hu : (∞ : ℝ≥0∞) * μ B ≤ 16 * ∫⁻ ω, f ω ∂μ := by
    simpa only [← ENNReal.iSup_mul, ENNReal.iSup_natCast] using iSup_le hb'
  by_contra h
  rw [ENNReal.top_mul h] at hu
  exact (ENNReal.mul_ne_top (by norm_num) hfin) (top_le_iff.mp hu)

/-- Bad token masses tending to zero in mean give a single realization with uniformly
small mass in ALL large-scale windows. No summability of the means or multiparameter
ergodicity is needed. -/
theorem ae_small_of_antitone {τ : Grid → Ω → Ω} (hτ : ∀ z, MeasurePreserving (τ z) μ μ)
    (hadd : ∀ x y ω, τ y (τ x ω) = τ (x+y) ω) {f : ℕ → Ω → ℝ≥0∞} (hf : ∀ n, Measurable (f n))
    (hanti : Antitone f) (hvan : Tendsto (fun n => ∫⁻ ω, f n ω ∂μ) atTop (𝓝 0))
    (a : ℝ≥0∞) (ha : a ≠ 0) :
    ∀ᵐ ω ∂μ, ∃ n : ℕ, ∀ m ≥ n, ∀ r, ssum τ (f m) r ω < a * (sq 0 r).card := by
  classical
  rw [ae_iff]
  let B := {ω | ¬ ∃ n : ℕ, ∀ m ≥ n, ∀ r, ssum τ (f m) r ω < a * (sq 0 r).card}
  change μ B = 0
  have hb (n : ℕ) : B ⊆ ⋃ L, exc τ (f n) a L := by
    intro ω hω
    apply mem_iUnion_exc.mpr
    change ¬∃ n : ℕ, ∀ m ≥ n, ∀ r, _ < _ at hω
    push Not at hω
    obtain ⟨m,hnm,r,hr⟩ := hω n
    refine ⟨r,hr.trans ?_⟩
    exact Finset.sum_le_sum fun z _ => hanti hnm _
  have hu : a * μ B ≤ 16 * (0 : ℝ≥0∞) := ge_of_tendsto'
    (ENNReal.Tendsto.const_mul (a := 16) hvan (Or.inr (by norm_num)))
    (fun n => (mul_le_mul_right (measure_mono (hb n)) _).trans (weak_max hτ hadd (hf n) a))
  exact (mul_eq_zero.mp (bot_unique (by simpa using hu))).resolve_left ha

end Transference
end Erdos104.SquareMax
