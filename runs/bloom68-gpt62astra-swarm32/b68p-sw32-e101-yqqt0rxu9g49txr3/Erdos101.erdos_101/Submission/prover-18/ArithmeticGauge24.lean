import Mathlib

/-!
Finite-menu normalization of scalars in homogeneous vector charts integral outside
finitely many places. The rounding is Borel, and only Northcott properness of the
joint log map is needed, not the description of its image in Dirichlet's theorem.
-/

noncomputable section
namespace E101Gauge24

open scoped BigOperators
open Set Submodule Module

section Abstract
variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [AddCommGroup G] [MeasurableSpace G]

private theorem exists_rounded_projection (f : G →+ E) :
    ∃ (P : E →ₗ[ℝ] E) (r : E → G) (C : ℝ),
      Measurable r ∧ (∀ u, P (f u) = f u) ∧ (∀ x, ‖P x - f (r x)‖ ≤ C) := by
  classical
  obtain ⟨v, hv, hspan, hli⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ (Set.range f)
  choose a ha using hv
  let W := Submodule.span ℝ (Set.range v)
  let b := Basis.span hli
  obtain ⟨W', hc⟩ := W.exists_isCompl
  let p := W.projectionOnto W' hc
  let P := W.projection W' hc
  let idx := Fin (Module.finrank ℝ (Submodule.span ℝ (Set.range f)))
  let c (x : E) : idx → ℝ := fun j => b.repr (p x) j
  let g (z : idx → ℤ) := ∑ j, (z j) • a j
  let r (x : E) := g fun j => ⌊c x j⌋
  refine ⟨P, r, ∑ j, ‖v j‖, ?_, ?_, ?_⟩
  · have hg : Measurable g := measurable_of_countable g
    apply hg.comp
    apply measurable_pi_lambda
    intro j
    have hcont : Continuous (fun x : E => c x j) := ((b.coord j).comp p).continuous_of_finiteDimensional
    exact Int.measurable_floor.comp hcont.measurable
  · intro u
    apply Submodule.projection_apply_of_mem_left
    change f u ∈ Submodule.span ℝ (Set.range v)
    rw [hspan]
    exact Submodule.subset_span (Set.mem_range_self _)
  · intro x
    have hP : P x = ∑ j, c x j • v j := by
      have h := congrArg (fun z : W => (z : E)) (b.sum_repr (p x))
      change (p x : E) = ∑ j, b.repr (p x) j • v j
      simpa only [Submodule.coe_sum, Submodule.coe_smul, b, Basis.coe_span_apply] using h.symm
    have hr : f (r x) = ∑ j, (⌊c x j⌋ : ℝ) • v j := by
      simp only [r, g, map_sum, map_zsmul, ha, Int.cast_smul_eq_zsmul]
    rw [hP, hr, ← Finset.sum_sub_distrib]
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro j _
    rw [← sub_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (Int.floor_le _))]
    exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [Int.lt_floor_add_one (c x j)])

/-- A scalar difference that takes values in a group with proper joint log map
can be normalized to a finite menu using only *individual* Borel corrections to four
log-norm vectors. The common additive offset of a chart change cancels. -/
theorem finite_menu (f : G →+ E) (hproper : ∀ B : ℝ, {u : G | ‖f u‖ ≤ B}.Finite) :
    ∃ (r : E → G) (_ : Measurable r) (T : Finset G), ∀ (x₁ x₂ y₁ y₂ : E) (u : G),
      y₁ - y₂ = x₁ - x₂ + f u → u + (r x₁ - r x₂) - (r y₁ - r y₂) ∈ T := by
  classical
  obtain ⟨P, r, C, hr, hf, hc⟩ := exists_rounded_projection f
  refine ⟨r, hr, (hproper (4*C)).toFinset, ?_⟩
  intro x₁ x₂ y₁ y₂ u hu
  simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, map_sub, map_add]
  have he := congrArg P hu
  simp only [map_sub, map_add, hf] at he
  have hh : f u + (f (r x₁) - f (r x₂)) - (f (r y₁) - f (r y₂)) =
      ((P y₁ - f (r y₁)) - (P y₂ - f (r y₂))) -
        ((P x₁ - f (r x₁)) - (P x₂ - f (r x₂))) := by rw [show f u = (P y₁ - P y₂) - (P x₁ - P x₂) by rw [he]; abel]; abel
  rw [hh]
  have he1 := norm_sub_le (P y₁ - f (r y₁)) (P y₂ - f (r y₂))
  have he2 := norm_sub_le (P x₁ - f (r x₁)) (P x₂ - f (r x₂))
  exact (norm_sub_le _ _).trans (by linarith [hc y₁, hc y₂, hc x₁, hc x₂])
end Abstract

section NumberField
open NumberField Real
variable {K : Type*} [Field K] [NumberField K]

/-- The units of a number field whose divisor is supported on a given finite place set. -/
def SUnits (S : Finset (FinitePlace K)) : Subgroup Kˣ where
  carrier := {u | ∀ p ∉ S, p (u : K) = 1}
  mul_mem' := by rintro a b ha hb p hp; simp [Units.val_mul, map_mul, ha p hp, hb p hp]
  one_mem' := by intro p _; simp
  inv_mem' := by rintro a ha p hp; simp [Units.val_inv_eq_inv_val, map_inv₀, ha p hp]

abbrev PlaceLogSpace (S : Finset (FinitePlace K)) := (InfinitePlace K ⊕ ↥S) → ℝ

def placeValue {S : Finset (FinitePlace K)} : InfinitePlace K ⊕ ↥S → AbsoluteValue K ℝ :=
  Sum.elim (fun v => v.val) (fun q => q.val.val)

/-- The log at all Archimedean places and at all places in `S`. -/
def logVector (S : Finset (FinitePlace K)) (a : Kˣ) : PlaceLogSpace S :=
  fun p => Real.log (placeValue p (a : K))

private def logHom (S : Finset (FinitePlace K)) : Additive (SUnits S) →+ PlaceLogSpace S where
  toFun a := logVector S (a.toMul : Kˣ)
  map_zero' := by ext p; simp [logVector]
  map_add' x y := by
    ext p
    change Real.log (placeValue p (_ * _)) = Real.log (placeValue p _) + Real.log (placeValue p _)
    rw [map_mul, Real.log_mul]
    all_goals (apply (map_ne_zero _).mpr; exact Units.ne_zero _)

/-- Northcott gives properness of the joint log map on these units; no regulator bound. -/
theorem finite_SUnits_small_logs (S : Finset (FinitePlace K)) (B : ℝ) :
    {u : Additive (SUnits S) | ‖logHom S u‖ ≤ B}.Finite := by
  classical
  let U := Additive (SUnits S)
  let h (u : U) : K := ((u.toMul : Kˣ) : K)
  have hi : Function.Injective h := Units.val_injective.comp (Subtype.coe_injective.comp Additive.toMul.injective)
  let C : ℝ := (∑ v : InfinitePlace K, (v.mult : ℝ) * |B|) + ∑ _v ∈ S, |B|
  apply ((NumberField.finite_setOfPred_logHeight₁_le K C).preimage hi.injOn).subset
  intro u hu
  change Height.logHeight₁ (h u) ≤ C
  change ‖logHom S u‖ ≤ B at hu
  have hb (p : InfinitePlace K ⊕ ↥S) : Real.posLog (placeValue p (h u)) ≤ |B| := by
    rw [Real.posLog_apply]
    exact max_le (abs_nonneg _) <| (le_abs_self _).trans <| (norm_le_pi_norm (logHom S u) p).trans (hu.trans (le_abs_self _))
  rw [NumberField.logHeight₁_eq]
  have hsupport : Function.support (fun w : FinitePlace K => Real.posLog (w (h u))) ⊆ ↑S := by
    intro v hv
    by_contra hn
    apply hv
    change Real.posLog (v (h u)) = 0
    have hv1 : v (h u) = 1 := u.toMul.property v hn
    rw [hv1, Real.posLog_one]
  rw [finsum_eq_sum_of_support_subset _ hsupport]
  exact add_le_add (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hb (.inl i)) (by positivity))
    (Finset.sum_le_sum fun i hi => hb (.inr ⟨i, hi⟩))

/-- Number-field version stated multiplicatively. Under a projective chart change
write the logarithms of place norms of the two columns before and after the change
as `x₁ x₂` and `y₁ y₂`. Their common chart term disappears upon subtraction. If
the two column scalars have ratio `u`, then after pointwise rescaling the remaining
ratio belongs to one fixed finite menu. This is uniform in both charts. -/
theorem SUnit_finite_menu (S : Finset (FinitePlace K)) :
    ∃ (r : PlaceLogSpace S → Kˣ), (∀ a, MeasurableSet (r ⁻¹' {a})) ∧
      (∀ x, r x ∈ SUnits S) ∧ ∃ (T : Finset Kˣ), ∀ (x₁ x₂ y₁ y₂ : PlaceLogSpace S) (u : Kˣ),
        u ∈ SUnits S → y₁ - y₂ = x₁ - x₂ + logVector S u →
        u * (r x₁ / r x₂) / (r y₁ / r y₂) ∈ T := by
  classical
  let U := Additive (SUnits S)
  let : MeasurableSpace U := ⊤
  let val (z : U) : Kˣ := (z.toMul : Kˣ)
  obtain ⟨r, hm, T, hT⟩ := finite_menu (logHom S) (finite_SUnits_small_logs S)
  refine ⟨val ∘ r, fun a => hm (MeasurableSpace.measurableSet_top (s := val ⁻¹' {a})),
    fun x => (r x).toMul.property, T.image val, ?_⟩
  intro x₁ x₂ y₁ y₂ u hu he
  exact Finset.mem_image.mpr ⟨_, hT x₁ x₂ y₁ y₂ (Additive.ofMul ⟨u, hu⟩) he, rfl⟩

open scoped nonZeroDivisors Pointwise

private theorem mul_span_range {R I : Type*} [CommRing R] (a : R) (f : I → R) :
    Ideal.span {a} * Ideal.span (Set.range f) = Ideal.span (Set.range (fun i => a * f i)) := by
  rw [Ideal.span_mul_span']
  congr 1
  ext z
  simp [Set.mem_range, eq_comm]

/-- After enlarging `S` by primes depending *only on the number field*, all rays
in every finite-dimensional homogeneous coordinate space have representatives of
sup norm 1 at all finite places outside `S`. No principal ideal hypothesis. -/
theorem exists_primitive_away (K : Type*) [Field K] [NumberField K] :
    ∃ (B : Finset (FinitePlace K)), ∀ {ι : Type*} [Finite ι] (q : ι → K), q ≠ 0 →
      ∃ (t : Kˣ), ∀ p ∉ B, (∀ i, p ((t : K) * q i) ≤ 1) ∧ (∃ i, p ((t : K) * q i) = 1) := by
  classical
  choose J hJ using (ClassGroup.mk0_surjective (R := 𝓞 K))
  have hJ0 (c : ClassGroup (𝓞 K)) : (J c : Ideal (𝓞 K)) ≠ ⊥ :=
    mem_nonZeroDivisors_iff_ne_zero.mp (J c).2
  choose w hwJ hw0 using fun c => (Submodule.ne_bot_iff _).mp (hJ0 c)
  let X (c : ClassGroup (𝓞 K)) := Function.mulSupport (fun p : FinitePlace K => p ((w c : 𝓞 K) : K))
  have hf : (⋃ c, X c).Finite := Set.finite_iUnion fun c => FinitePlace.hasFiniteMulSupport_int (hw0 c)
  refine ⟨hf.toFinset, ?_⟩
  intro ι _ q hq
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite (𝓞 K)⁰ q
  choose z hz using hd
  have hzd (i) : (z i : K) = ((d : 𝓞 K) : K) * q i := hz i
  have hd0 : ((d : 𝓞 K) : K) ≠ 0 := by exact_mod_cast mem_nonZeroDivisors_iff_ne_zero.mp d.2
  let I := Ideal.span (Set.range z)
  have hI : I ≠ 0 := by
    intro he
    apply hq
    ext i
    have hi : z i = 0 := Ideal.span_eq_bot.mp he _ (Set.mem_range_self _)
    have hzero : ((d : 𝓞 K) : K) * q i = 0 := by rw [← hzd, hi]; rfl
    exact (mul_eq_zero.mp hzero).resolve_left hd0
  let c := ClassGroup.mk0 (⟨I, mem_nonZeroDivisors_iff_ne_zero.mpr hI⟩ : (Ideal (𝓞 K))⁰)
  obtain ⟨a, b, ha, hb, hab⟩ := ClassGroup.mk0_eq_mk0_iff.mp (hJ c).symm
  change Ideal.span {a} * I = Ideal.span {b} * (J c : Ideal (𝓞 K)) at hab
  have hmem (i) : ∃ z' ∈ (J c : Ideal (𝓞 K)), b * z' = a * z i := by
    apply Ideal.mem_span_singleton_mul.mp
    rw [← hab]
    exact Ideal.mem_span_singleton_mul.mpr ⟨_, Ideal.subset_span (Set.mem_range_self _), rfl⟩
  choose u hu heq using hmem
  have hspan : Ideal.span (Set.range u) = (J c : Ideal (𝓞 K)) := by
    apply (Ideal.span_singleton_mul_right_inj hb).mp
    rw [← hab]
    change Ideal.span {b} * Ideal.span _ = Ideal.span {a} * Ideal.span _
    rw [mul_span_range, mul_span_range]
    simp only [heq]
  have ha0 : (a : K) ≠ 0 := by exact_mod_cast ha
  have hb0 : (b : K) ≠ 0 := by exact_mod_cast hb
  let t := Units.mk0 ((b : K)⁻¹ * a * (d : 𝓞 K)) (by simp [ha0, hb0, hd0])
  have hqeq (i) : (t : K) * q i = u i := by
    have hi : (b : K) * u i = (a : K) * z i := by exact_mod_cast heq i
    rw [hzd] at hi
    change (b : K)⁻¹ * (a : K) * (d : 𝓞 K) * q i = u i
    field_simp
    linear_combination -hi
  refine ⟨t, fun p hp => ?_⟩
  have hpc : p ((w c : 𝓞 K) : K) = 1 := by
    by_contra hc
    exact hp (hf.mem_toFinset.mpr (Set.mem_iUnion.mpr ⟨c, hc⟩))
  have hnon : w c ∉ p.maximalIdeal.asIdeal :=
    (FinitePlace.norm_eq_one_iff_notMem K p.maximalIdeal (w c)).mp (by rwa [FinitePlace.norm_embedding_eq])
  have hun : ∃ i, u i ∉ p.maximalIdeal.asIdeal := by
    by_contra! H
    have hsubset : Ideal.span (Set.range u) ≤ p.maximalIdeal.asIdeal :=
      Ideal.span_le.mpr (by rintro x ⟨i,rfl⟩; exact H i)
    rw [hspan] at hsubset
    exact hnon (hsubset (hwJ c))
  obtain ⟨j, hj⟩ := hun
  simp only [hqeq]
  refine ⟨fun i => ?_, j, ?_⟩
  · rw [← FinitePlace.norm_embedding_eq]; exact FinitePlace.norm_le_one K p.maximalIdeal _
  · rw [← FinitePlace.norm_embedding_eq]; exact (FinitePlace.norm_eq_one_iff_notMem K p.maximalIdeal _).mpr hj

/-- Local sup (projective lattice) norm in an arithmetic coordinate frame. -/
def placeSup {ι : Type*} (p : FinitePlace K) (v : ι → K) : ℝ := ⨆ i, p (v i)

def PrimitiveAway {ι : Type*} (S : Finset (FinitePlace K)) (v : ι → K) : Prop :=
  ∀ p ∉ S, placeSup p v = 1

theorem placeSup_smul {ι : Type*} (p : FinitePlace K) (a : Kˣ) (v : ι → K) :
    placeSup p ((a : K) • v) = p (a : K) * placeSup p v := by
  simp only [placeSup, Pi.smul_apply, smul_eq_mul, map_mul]
  exact (Real.mul_iSup_of_nonneg (p.val.nonneg (a : K)) (fun i => p (v i))).symm

theorem exists_primitive_reps (K : Type*) [Field K] [NumberField K] (S : Finset (FinitePlace K)) :
    ∃ S' : Finset (FinitePlace K), S ⊆ S' ∧
      ∀ {ι : Type*} [Finite ι] (q : ι → K), q ≠ 0 → ∃ a : Kˣ, PrimitiveAway S' ((a : K) • q) := by
  classical
  obtain ⟨B, hB⟩ := exists_primitive_away K
  refine ⟨B ∪ S, Finset.subset_union_right, ?_⟩
  intro ι _ q hq
  obtain ⟨a, ha⟩ := hB q hq
  refine ⟨a, fun p hp => ?_⟩
  obtain ⟨h₁, i, hi⟩ := ha p (fun h => hp (Finset.mem_union_left _ h))
  have := Nonempty.intro i
  apply le_antisymm (ciSup_le fun _ => h₁ _)
  rw [← hi]
  apply Finite.le_ciSup (fun j => p (((a : K) • q) j)) i

/-- Projective integrality outside `S` only needs to hold up to *local* scalars.
It implies the ratio of any two primitive-coordinate-change factors is an S-unit;
no global common integral matrix lift or choice of ideal generator is needed. -/
theorem ratio_mem_SUnits {ι : Type*} (S : Finset (FinitePlace K)) (M : (ι → K) → (ι → K))
    (hM : ∀ p ∉ S, ∃ c : ℝ, ∀ v, placeSup p (M v) = c * placeSup p v)
    {v w : ι → K} {a b : Kˣ} (hpv : PrimitiveAway S v) (hpw : PrimitiveAway S w)
    (hqv : PrimitiveAway S ((a : K) • M v)) (hqw : PrimitiveAway S ((b : K) • M w)) :
    a / b ∈ SUnits S := by
  intro p hp
  obtain ⟨c, hc⟩ := hM p hp
  have ha := hqv p hp
  have hb := hqw p hp
  rw [placeSup_smul, hc, hpv p hp, mul_one] at ha
  rw [placeSup_smul, hc, hpw p hp, mul_one] at hb
  have hcn : c ≠ 0 := fun h => by simp [h] at ha
  rw [Units.val_div_eq_div_val]
  rw [map_div₀, mul_right_cancel₀ hcn (ha.trans hb.symm)]
  exact div_self ((map_ne_zero _).mpr b.ne_zero)

/-- Simultaneous finite table for genuinely normalized column scales. The place-norm
records in each chart can be any positive seminorm evaluations off their kernels:
only the comparison for the two labels is used here. The unknown frame shift can
vary across frames and places. No compactness of the individual matrices is required. -/
theorem exists_column_menu (S : Finset (FinitePlace K)) :
    ∃ S' : Finset (FinitePlace K), S ⊆ S' ∧
    (∀ {ι : Type*} [Finite ι] (q : ι → K), q ≠ 0 → ∃ a : Kˣ, PrimitiveAway S' ((a : K) • q)) ∧
    ∃ r : PlaceLogSpace S' → Kˣ, (∀ a, MeasurableSet (r ⁻¹' {a})) ∧ (∀ x, r x ∈ SUnits S') ∧
    ∃ T : Finset Kˣ, ∀ {ι : Type*} (M : (ι → K) → (ι → K))
      (_ : ∀ p ∉ S', ∃ c : ℝ, ∀ v, placeSup p (M v) = c * placeSup p v)
      {v w : ι → K} {a b : Kˣ}, PrimitiveAway S' v → PrimitiveAway S' w →
      PrimitiveAway S' ((a : K) • M v) → PrimitiveAway S' ((b : K) • M w) →
      ∀ x₁ x₂ y₁ y₂ d : PlaceLogSpace S', y₁ = d + x₁ + logVector S' a →
      y₂ = d + x₂ + logVector S' b →
      (a * r x₁ / r y₁) / (b * r x₂ / r y₂) ∈ T := by
  classical
  obtain ⟨S', hsub, hp⟩ := exists_primitive_reps K S
  obtain ⟨r, hr, hrU, T, hT⟩ := SUnit_finite_menu S'
  refine ⟨S', hsub, fun q => hp q, r, hr, hrU, T, ?_⟩
  intro ι M hM v w a b hv hw hv' hw' x₁ x₂ y₁ y₂ d h1 h2
  have hab := ratio_mem_SUnits S' M hM hv hw hv' hw'
  have hl : logVector S' (a / b) = logVector S' a - logVector S' b := by
    ext p
    simp only [logVector, Units.val_div_eq_div_val, map_div₀, Pi.sub_apply]
    rw [Real.log_div ((map_ne_zero _).mpr a.ne_zero) ((map_ne_zero _).mpr b.ne_zero)]
  have hh := hT x₁ x₂ y₁ y₂ (a / b) hab (by rw [h1,h2,hl]; abel)
  convert hh using 1
  simp [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm]

#print axioms SUnit_finite_menu
#print axioms exists_column_menu
end NumberField
end E101Gauge24
