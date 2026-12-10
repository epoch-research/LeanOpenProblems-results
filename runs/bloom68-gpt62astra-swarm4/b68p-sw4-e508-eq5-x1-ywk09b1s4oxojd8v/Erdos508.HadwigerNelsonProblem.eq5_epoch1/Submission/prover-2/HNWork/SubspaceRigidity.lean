import Submission.HNWork.Stationary
import Submission.HNWork.SubspacePowers

/-!
# Rigidity of rotation-invariant random rational subspaces

The random-subspace lemma of §3 of `regular/REPORT.md`, for the physical
algebraic plane `HNWork.Stationary.Ω` and its full group of rotations `U`.

* `RotationInvariantLaw` tests only finite lists of membership observations.
  `rotationInvariantLaw_of_reindex` is an alternative interface for symmetries
  given by measure-preserving transformations on the labels.
* `ae_restrict_eq_bot_or_eq_top` treats a finite conjugation-stable number field
  containing `i`. Positive atoms have finite orbit, and the power-generation
  theorem `adjoin_unitPowers_eq_top` excludes proper nonzero atoms.
* `ae_eq_bot_or_eq_top` is the global conclusion. The law may be a mixture of
  the two extremes. No measurable space on the lattice of subspaces of the
  infinite-dimensional plane is used.
-/

noncomputable section

open Set Function MeasureTheory
open scoped Pointwise ComplexConjugate
open HNWork.Stationary

namespace HNWork.SubspaceRigidity

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {W : α → Submodule ℚ Ω}

/-- The event of a prescribed in/out pattern on the listed sites. -/
def observation {ι : Type*} (W : α → Submodule ℚ Ω) (t : ι → Ω) (p : ι → Prop) : Set α :=
  {x | ∀ i, t i ∈ W x ↔ p i}

/-- Measurability is required only site by site. -/
def MeasurableMembership (W : α → Submodule ℚ Ω) : Prop :=
  ∀ z : Ω, MeasurableSet {x | z ∈ W x}

/-- Invariance of the law under physical rotations, expressed on finite
observations (including negative as well as positive membership tests). -/
def RotationInvariantLaw (μ : Measure α) (W : α → Submodule ℚ Ω) : Prop :=
  ∀ (u : U) (n : ℕ) (t : Fin n → Ω) (p : Fin n → Prop),
    μ (observation W t p) = μ (observation W (fun j ↦ (u : Ω) * t j) p)

theorem measurableSet_observation (hm : MeasurableMembership W) {ι : Type*} [Countable ι]
    (t : ι → Ω) (p : ι → Prop) : MeasurableSet (observation W t p) := by
  rw [observation, ofPred_forall]
  apply MeasurableSet.iInter
  intro i
  by_cases h : p i
  · simpa [h] using hm (t i)
  · simp only [h, iff_false]
    exact (hm (t i)).compl

/-- A sufficient reindexing hypothesis. Both the null exceptional sets and the
measure-preserving maps may depend on the rotation, and the null sets may also
depend on the site. No action identities on the label space are required. -/
theorem rotationInvariantLaw_of_reindex (hm : MeasurableMembership W)
    (h : ∀ u : U, ∃ T : α → α, MeasurePreserving T μ μ ∧
      ∀ z : Ω, ∀ᵐ x ∂μ, z ∈ W (T x) ↔ (u : Ω) * z ∈ W x) : RotationInvariantLaw μ W := by
  intro u n t p
  obtain ⟨T, hT, ht⟩ := h u
  rw [← hT.measure_preimage (measurableSet_observation hm t p).nullMeasurableSet]
  apply measure_congr
  filter_upwards [ae_all_iff.mpr (fun i : Fin n ↦ ht (t i))] with x hx
  exact propext (forall_congr' fun i ↦ iff_congr (hx i) Iff.rfl)

/-- The probability of an entire countable pattern is determined by the finite
observations. This is continuity from above, not an independence assumption. -/
private theorem measure_observation_eq_iInf [IsFiniteMeasure μ] (hm : MeasurableMembership W)
    {ι : Type*} {a : ℕ → ι} (ha : Surjective a) (t : ι → Ω) (p : ι → Prop) :
    μ (observation W t p) = ⨅ n, μ (observation W (fun j : Fin n ↦ t (a j))
      (fun j ↦ p (a j))) := by
  let B (n : ℕ) := observation W (fun j : Fin n ↦ t (a j)) (fun j ↦ p (a j))
  have hanti : Antitone B := fun _ _ h _ hx j ↦ hx ⟨j.val, lt_of_lt_of_le j.isLt h⟩
  have hall : observation W t p = ⋂ n, B n := by
    ext x
    rw [mem_iInter]
    constructor
    · exact fun hx n j ↦ hx (a j)
    · intro hx i
      obtain ⟨k, rfl⟩ := ha i
      exact hx (k+1) ⟨k, Nat.lt_succ_self _⟩
  rw [hall]
  exact hanti.measure_iInter (fun _ ↦ (measurableSet_observation hm _ _).nullMeasurableSet)
    ⟨0, measure_ne_top _ _⟩

private theorem measure_observation_rotate [IsFiniteMeasure μ] (hm : MeasurableMembership W)
    (hr : RotationInvariantLaw μ W) {ι : Type*} [Countable ι] [Nonempty ι]
    (u : U) (t : ι → Ω) (p : ι → Prop) :
    μ (observation W t p) = μ (observation W (fun j ↦ (u : Ω) * t j) p) := by
  obtain ⟨a, ha⟩ := exists_surjective_nat ι
  rw [measure_observation_eq_iInf hm ha, measure_observation_eq_iInf hm ha]
  exact iInf_congr fun n ↦ hr u n _ _

/-- An atom of positive mass in a countable invariant distribution has finite
orbit. It suffices to have the rotation identities on the individual fibers. -/
theorem finite_orbit_of_atom [IsFiniteMeasure μ] {β G : Type*} [Countable β] [Group G]
    [MulAction G β] (V : α → β) (hm : ∀ b, MeasurableSet {x | V x = b})
    (hr : ∀ (g : G) (b : β), μ {x | V x = b} = μ {x | V x = g • b})
    {b : β} (hb : μ {x | V x = b} ≠ 0) : (MulAction.orbit G b).Finite := by
  have hd : Pairwise (Disjoint on fun c : β ↦ {x | V x = c}) :=
    fun _ _ h ↦ Set.disjoint_left.mpr fun _ hx hy ↦ h (hx.symm.trans hy)
  have hsum : (∑' c : β, μ {x | V x = c}) ≠ ⊤ := by
    rw [← measure_iUnion hd hm]; exact measure_ne_top _ _
  apply (ENNReal.finite_const_le_of_tsum_ne_top hsum hb).subset
  rintro _ ⟨g, rfl⟩
  exact (hr g b).le

/-- The acting group is abelian, so the stabilizer is normal and the orbit size
itself works as the common exponent (no factorial is needed). -/
private theorem exists_fixing_power {G β : Type*} [CommGroup G] [MulAction G β] (b : β)
    (h : (MulAction.orbit G b).Finite) : ∃ N : ℕ, N ≠ 0 ∧ ∀ g : G, g ^ N • b = b := by
  refine ⟨(MulAction.stabilizer G b).index, ?_, fun g ↦ (MulAction.stabilizer G b).pow_index_mem g⟩
  rw [MulAction.index_stabilizer]
  exact ((Set.ncard_pos h).mpr (MulAction.nonempty_orbit b)).ne'

private theorem countable_subspaces (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K] :
    Countable (Submodule ℚ K) := by
  have : Countable K := Finsupp.Countable.of_moduleFinite (R := ℚ)
  exact (show Surjective (fun s : Finset K ↦ Submodule.span ℚ (s : Set K)) from
    fun S ↦ IsNoetherian.noetherian S).countable

private def rotations (K : IntermediateField ℚ ℂ) : Subgroup Kˣ where
  carrier := {g | ‖((g : K) : ℂ)‖ = 1}
  one_mem' := by simp
  mul_mem' := by intro a b ha hb; simp_all
  inv_mem' := by intro a ha; simpa [ha]

/-- Inclusion of a finite complex number field into the physical algebraic plane. -/
def intoOmega (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K] : K →ₐ[ℚ] Ω :=
  IntermediateField.inclusion (le_algebraicClosure ℚ ℂ K)

/-- Pull a rational subspace back along the inclusion of a finite number field. -/
def restrictTo (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K] (S : Submodule ℚ Ω) :
    Submodule ℚ K := S.comap (intoOmega K).toLinearMap

omit [MeasurableSpace α] in
private lemma fiber_restrict (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
    (S : Submodule ℚ K) : {x | restrictTo K (W x) = S} = observation W (intoOmega K) (· ∈ S) := by
  ext x
  exact SetLike.ext_iff

private lemma measure_fiber_rotate [IsFiniteMeasure μ] (hm : MeasurableMembership W)
    (hr : RotationInvariantLaw μ W) (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
    (g : rotations K) (S : Submodule ℚ K) :
    μ {x | restrictTo K (W x) = S} = μ {x | restrictTo K (W x) = g • S} := by
  have : Countable K := Finsupp.Countable.of_moduleFinite (R := ℚ)
  let u : U := ⟨intoOmega K (g : Kˣ), mem_sphere_zero_iff_norm.mpr g.property⟩
  rw [fiber_restrict, measure_observation_rotate hm hr u]
  congr 1
  ext x
  have hmS (t : K) : g • t ∈ g • S ↔ t ∈ S :=
    (Set.smul_mem_smul_set_iff : g • t ∈ g • (S : Set K) ↔ _)
  constructor
  · intro h
    apply SetLike.ext
    intro t
    obtain ⟨w, rfl⟩ := (MulAction.surjective g) t
    exact (h w).trans (hmS w).symm
  · intro h t
    change g • t ∈ restrictTo K (W x) ↔ t ∈ S
    rw [show restrictTo K (W x) = g • S from h]
    exact hmS t

/-- **Random-subspace lemma on a number field.** The restriction has a countable law;
every positive atom is closed under a common positive power of every unit and
therefore is zero or full. Only finiteness of the label measure is needed. -/
theorem ae_restrict_eq_bot_or_eq_top [IsFiniteMeasure μ] (hm : MeasurableMembership W)
    (hr : RotationInvariantLaw μ W) (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
    (hI : Complex.I ∈ K) (hc : ∀ b ∈ K, conj b ∈ K) :
    ∀ᵐ x ∂μ, restrictTo K (W x) = ⊥ ∨ restrictTo K (W x) = ⊤ := by
  let V (x : α) := restrictTo K (W x)
  have : Countable K := Finsupp.Countable.of_moduleFinite (R := ℚ)
  have : Countable (Submodule ℚ K) := countable_subspaces K
  have hmV (S : Submodule ℚ K) : MeasurableSet {x | V x = S} := by
    rw [show {x | V x = S} = _ from fiber_restrict K S]
    exact measurableSet_observation hm _ _
  have h (S : Submodule ℚ K) : ∀ᵐ x ∂μ, V x = S → S = ⊥ ∨ S = ⊤ := by
    by_cases h0 : μ {x | V x = S} = 0
    · have hn : ∀ᵐ x ∂μ, V x ≠ S := ae_iff.mpr (by simpa using h0)
      exact hn.mono fun _ hx he ↦ (hx he).elim
    have hf := finite_orbit_of_atom V hmV (measure_fiber_rotate hm hr K) h0
    obtain ⟨N, hN, hfix⟩ := exists_fixing_power S hf
    apply ae_of_all μ (fun _ _ ↦ eq_bot_or_top_of_unitPowers K hI hc S hN ?_)
    intro u hu w hw
    have hne : u ≠ 0 := by rintro rfl; simp at hu
    let g : rotations K := ⟨Units.mk0 u hne, hu⟩
    have hh : g ^ N • w ∈ (g ^ N) • S := Submodule.smul_mem_pointwise_smul w (g ^ N) S hw
    rw [hfix g] at hh
    exact hh
  filter_upwards [ae_all_iff.mpr h] with x hx using hx (V x) rfl

/-- The fields `ℚ(z, conj z, i)` supply a countable cover of the algebraic plane
by fields to which the finite-dimensional lemma applies. -/
theorem exists_numberField_slice (z : Ω) : ∃ K : IntermediateField ℚ ℂ,
    FiniteDimensional ℚ K ∧ (z : ℂ) ∈ K ∧ Complex.I ∈ K ∧ ∀ b ∈ K, conj b ∈ K := by
  classical
  let s : Finset ℂ := {(z : ℂ), conj (z : ℂ), Complex.I}
  let K := IntermediateField.adjoin ℚ (s : Set ℂ)
  have hmem {a : ℂ} : a ∈ s ↔ a = (z : ℂ) ∨ a = conj (z : ℂ) ∨ a = Complex.I := by simp [s]
  have hgen : (s : Set ℂ) ⊆ K := IntermediateField.subset_adjoin ℚ _
  have hzK : (z : ℂ) ∈ K := hgen (hmem.mpr (Or.inl rfl))
  have hcK : conj (z : ℂ) ∈ K := hgen (hmem.mpr (Or.inr (Or.inl rfl)))
  have hiK : Complex.I ∈ K := hgen (hmem.mpr (Or.inr (Or.inr rfl)))
  let c := (Complex.conjAe.restrictScalars ℚ).toAlgHom
  have hfd : FiniteDimensional ℚ K := by
    apply IntermediateField.finiteDimensional_adjoin
    intro a ha
    obtain h | h | h := hmem.mp ha
    · exact h ▸ (mem_algebraicClosure_iff.mp z.2).isIntegral
    · exact h ▸ (IsIntegral.map c (mem_algebraicClosure_iff.mp z.2).isIntegral)
    · exact h ▸ Complex.isIntegral_rat_I
  have hconj : K ≤ K.comap c := by
    apply IntermediateField.adjoin_le_iff.mpr
    intro a ha
    change conj a ∈ K
    obtain rfl | rfl | rfl := hmem.mp ha
    · exact hcK
    · simpa using hzK
    · simpa using K.neg_mem hiK
  exact ⟨K, hfd, hzK, hiK, fun _ hb ↦ hconj hb⟩

/-- All nonzero sites have the same membership event modulo null sets, namely
membership of `1`. The comparison is made in one finite field containing both. -/
theorem ae_mem_iff_one [IsFiniteMeasure μ] (hm : MeasurableMembership W)
    (hr : RotationInvariantLaw μ W) {z : Ω} (hz : z ≠ 0) :
    ∀ᵐ x ∂μ, z ∈ W x ↔ (1 : Ω) ∈ W x := by
  obtain ⟨K, hfd, hzK, hI, hc⟩ := exists_numberField_slice z
  let t : K := ⟨(z : ℂ), hzK⟩
  have ht : t ≠ 0 := fun he ↦ hz (congrArg (intoOmega K) he)
  filter_upwards [ae_restrict_eq_bot_or_eq_top hm hr K hI hc] with x hx
  change t ∈ restrictTo K (W x) ↔ (1 : K) ∈ restrictTo K (W x)
  rcases hx with h | h <;> simp [h, ht]

/-- **Random-subspace lemma (§3).** For any finite measure (in particular, any
probability measure), a rational subspace of `Ω` with measurable membership
events and rotation-invariant finite observations is almost surely zero or full. -/
theorem ae_eq_bot_or_eq_top [IsFiniteMeasure μ] (hm : MeasurableMembership W)
    (hr : RotationInvariantLaw μ W) : ∀ᵐ x ∂μ, W x = ⊥ ∨ W x = ⊤ := by
  have hall (z : Ω) : ∀ᵐ x ∂μ, z ≠ 0 → (z ∈ W x ↔ (1 : Ω) ∈ W x) := by
    by_cases hz : z = 0
    · simp [hz]
    · exact (ae_mem_iff_one hm hr hz).mono fun _ hx _ ↦ hx
  filter_upwards [ae_all_iff.mpr hall] with x hx
  by_cases h1 : (1 : Ω) ∈ W x
  · right
    refine Submodule.eq_top_iff'.mpr fun z ↦ ?_
    by_cases hz : z = 0
    · simp [hz]
    · exact (hx z hz).mpr h1
  · left
    apply bot_unique
    intro z hz
    by_contra he
    exact h1 ((hx z (by simpa using he)).mp hz)

/-- Reindexing form of the random-subspace lemma, with almost-sure equivariance
at each individual site. -/
theorem ae_eq_bot_or_eq_top_of_reindex [IsFiniteMeasure μ] (hm : MeasurableMembership W)
    (h : ∀ u : U, ∃ T : α → α, MeasurePreserving T μ μ ∧
      ∀ z : Ω, ∀ᵐ x ∂μ, z ∈ W (T x) ↔ (u : Ω) * z ∈ W x) :
    ∀ᵐ x ∂μ, W x = ⊥ ∨ W x = ⊤ :=
  ae_eq_bot_or_eq_top hm (rotationInvariantLaw_of_reindex hm h)

end HNWork.SubspaceRigidity
