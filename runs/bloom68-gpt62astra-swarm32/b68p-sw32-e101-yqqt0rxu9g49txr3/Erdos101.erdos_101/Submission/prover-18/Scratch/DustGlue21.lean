import Submission.Scratch.FlatDust21

/-! Strict chart transport and the finite-roster, high-probability form of proper dust. -/
noncomputable section
open Filter MeasureTheory Set E101Strip
open scoped Topology
namespace E101Flat.Glue

variable {X k V : Type*} [Field k] [AddCommGroup V] [Module k V]

/-- The scalar belongs to the target chart. No measurable choice of it is needed. -/
theorem mem_transport_of_ray {σ τ : k →+* k} [RingHomInvPair σ τ] [RingHomInvPair τ σ]
    (e : V ≃ₛₗ[σ] V) {u v : V} (ray : ∃ a : k, a ≠ 0 ∧ v = a • e u) (W : Submodule k V) :
    v ∈ Submodule.orderIsoMapComap e W ↔ u ∈ W := by
  obtain ⟨a, ha, rfl⟩ := ray
  rw [Submodule.smul_mem_iff _ ha, Submodule.orderIsoMapComap_apply,
    Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply]

section Cocycle
attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

/-- Supplies `Roster.cov` with `trans t x := Submodule.orderIsoMapComap (e t x)`.
Even the scalar-field automorphism can depend on time and chart. -/
theorem cov_of_projective {base : Plane → X → X} {idx : Plane → X → Equiv.Perm ℕ} {q : X → ℕ → V}
    (σ : Plane → X → k ≃+* k) (e : ∀ t x, V ≃ₛₗ[(σ t x : k →+* k)] V)
    (ray : ∀ t x i, ∃ a : k, a ≠ 0 ∧ q (base t x) i = a • e t x (q x (idx t x i))) :
    ∀ t x i (W : Submodule k V),
      q (base t x) i ∈ Submodule.orderIsoMapComap (e t x) W ↔ q x (idx t x i) ∈ W :=
  fun t x i W => mem_transport_of_ray (e t x) (ray t x i) W

end Cocycle

/-- A nonidentity GL map, a scale factor different from 1 (2, invertible in ℚ),
and a nonzero ray: testing the moved representative is exactly testing the original one. -/
theorem swap_rescale (W : Submodule ℚ (ℚ × ℚ)) :
    ((0, 2) : ℚ × ℚ) ∈ Submodule.orderIsoMapComap (LinearEquiv.prodComm ℚ ℚ ℚ) W ↔
      ((1, 0) : ℚ × ℚ) ∈ W := by
  apply mem_transport_of_ray
  exact ⟨2, by norm_num, by ext <;> norm_num [LinearEquiv.prodComm_apply]⟩

/-- Closed witness: the horizontal axis is genuinely nonzero and proper, and its
transport contains the scaled vertical vector. -/
theorem swap_hits_proper : ∃ W : Submodule ℚ (ℚ × ℚ), W ≠ ⊥ ∧ W ≠ ⊤ ∧
    ((0, 2) : ℚ × ℚ) ∈ Submodule.orderIsoMapComap (LinearEquiv.prodComm ℚ ℚ ℚ) W := by
  let H := LinearMap.ker (LinearMap.snd ℚ ℚ ℚ)
  have hu : ((1, 0) : ℚ × ℚ) ∈ H := rfl
  have hv : ((0, 1) : ℚ × ℚ) ∉ H := (one_ne_zero : (1 : ℚ) ≠ 0)
  refine ⟨H, ?_, ?_, (swap_rescale H).2 hu⟩
  · intro he; rw [he, Submodule.mem_bot] at hu
    exact (one_ne_zero : (1 : ℚ) ≠ 0) (congrArg Prod.fst hu)
  · exact fun he => hv (he ▸ Submodule.mem_top)

/-- Actual input labels in the flat, counted with their original multiplicities. -/
def idsIn (I : Finset ℕ) (q : ℕ → V) (W : Submodule k V) : Finset ℕ := by
  classical exact I.filter (fun i => q i ∈ W)

@[simp] theorem mem_idsIn {I : Finset ℕ} {q : ℕ → V} {W : Submodule k V} {i : ℕ} :
    i ∈ idsIn I q W ↔ i ∈ I ∧ q i ∈ W := by classical exact Finset.mem_filter

variable [MeasurableSpace X]

/-- The sign convention on intercepts actually forces conservation of slopes. -/
theorem slope_shift (L : Roster X k V) (t : Plane) (x : X) (i : ℕ) :
    L.m (L.base t x) i = L.m x (L.idx t x i) := by
  let g : Plane := (1, 0)
  let j := (L.idx g (L.base t x)).symm i
  have hj : L.idx g (L.base t x) j = i := Equiv.apply_symm_apply ..
  have h := L.intercept (g+t) x j
  rw [← L.base_add, L.intercept g, ← L.idx_add, hj, L.intercept t] at h
  change _ + _ * 1 - 0 = _ + _ * (1 + t.1) - (0 + t.2) at h
  linarith

/-- The exceptional event allows the proper flat to depend on the site and the radius. -/
def badSites (L : Roster X k V) (ε R : ℝ) : Set X :=
  {x | ∃ W : Submodule k V, W ≠ ⊤ ∧ ε*R ≤ ((idsIn (L.ids R x) (L.q x) W).card : ℝ)}

theorem badSites_eq_heavy (L : Roster X k V) (ε R : ℝ) :
    badSites L ε R = heavy (k := k) L.q (L.ids R) (ε*R) := by
  ext x; rw [heavy_iff]
  constructor
  · rintro ⟨W, hW, ht⟩
    exact ⟨W, hW, _, fun _ hi => (mem_idsIn.mp hi).1, fun _ hi => (mem_idsIn.mp hi).2, ht⟩
  · rintro ⟨W, hW, F, hI, hm, ht⟩
    refine ⟨W, hW, ht.trans (Nat.cast_le.mpr (Finset.card_le_card ?_))⟩
    exact fun i hi => mem_idsIn.mpr ⟨hI hi, hm i hi⟩

variable [FiniteDimensional k V] [Countable V]

theorem measurableSet_badSites (L : Roster X k V) (ε R : ℝ) : MeasurableSet (badSites L ε R) :=
  badSites_eq_heavy L ε R ▸ measurableSet_heavy L.hq (L.hids R)

variable [MeasurableSpace (Submodule k V)]

/-- Exactly the fixed-marginal, positive-mass version of the `proper_dust` hypothesis. -/
abbrev NoStationaryFlat (L : Roster X k V) (P : ProbabilityMeasure X) : Prop :=
  ∀ ν : ProbabilityMeasure (X × Submodule k V), ν.map measurable_fst.aemeasurable = P →
    (∀ t, MeasurePreserving (flatStep L t) (ν : Measure (X × Submodule k V)) ν) →
    (∀ᵐ z ∂(ν : Measure (X × Submodule k V)), z.2 ≠ ⊤) →
    (ν : Measure (X × Submodule k V)) {z | z.2 ≠ ⊥} = 0

variable [MeasurableSingletonClass (Submodule k V)] [Nontrivial V]
variable [TopologicalSpace X] [PolishSpace X] [BorelSpace X]
variable (L : Roster X k V) (P : ProbabilityMeasure X)
    (hp : ∀ t, MeasurePreserving (L.base t) (P : Measure X) P)
    (hi : Integrable (fun x => ((L.ids 1 x).card : ℝ)) (P : Measure X))
    (hT : ∀ t W, Measurable (fun x => L.trans t x W)) (hmin : NoStationaryFlat L P)

include hp hi hT hmin

/-- The probability that *some* proper flat carries at least `ε*R` actual labels tends to zero. -/
theorem tendsto_badSites {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun R : ℝ => (P : Measure X).real (badSites L ε R)) atTop (𝓝 0) := by
  simpa only [badSites_eq_heavy] using proper_dust L P hp hi hT hmin hε

/-- Even a different deterministic observation site at each radius has the same bad probability. -/
theorem tendsto_badSites_at (s : ℝ → Plane) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun R : ℝ => (P : Measure X).real (L.base (s R) ⁻¹' badSites L ε R)) atTop (𝓝 0) := by
  apply (tendsto_badSites L P hp hi hT hmin hε).congr
  intro R
  exact congrArg ENNReal.toReal ((hp (s R)).measure_preimage
    (measurableSet_badSites L ε R).nullMeasurableSet).symm

/-- For finite-roster good reduction: one Borel good set at a given scale, for ALL `W`. -/
theorem eventually_goodSites {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∀ᶠ R : ℝ in atTop, ∃ G : Set X, MeasurableSet G ∧ (P : Measure X).real Gᶜ < η ∧
      ∀ x ∈ G, ∀ W : Submodule k V, W ≠ ⊤ → ((idsIn (L.ids R x) (L.q x) W).card : ℝ) < ε*R := by
  filter_upwards [(tendsto_badSites L P hp hi hT hmin hε).eventually_lt_const hη] with R hR
  exact ⟨(badSites L ε R)ᶜ, (measurableSet_badSites L ε R).compl, by simpa only [compl_compl] using hR,
    fun x hx W hW => lt_of_not_ge (fun hn => hx ⟨W, hW, hn⟩)⟩

end E101Flat.Glue
