import Mathlib

/-! Finite periodic approximations for stationary local weak limits of marked rank diagrams.
The marking alphabet may be any compact metrizable space (e.g. a countable product).
A finite torus acting by permutations makes the empirical law exactly stationary. -/

namespace Erdos101.StationaryLimit27

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal BoundedContinuousFunction

noncomputable section

variable {S Ω : Type*} [Fintype S] [Nonempty S] [MeasurableSpace Ω]

/-- Sample the finite collection of markings uniformly, with multiplicities. -/
def law (enc : S → Ω) : ProbabilityMeasure Ω :=
  ⟨((PMF.uniformOfFintype S).map enc).toMeasure, inferInstance⟩

lemma uniform_equiv (e : S ≃ S) : (PMF.uniformOfFintype S).map e = PMF.uniformOfFintype S := by
  classical
  ext a
  simp only [PMF.map_apply, PMF.uniformOfFintype_apply]
  change (∑' s, (if a = e s then (Fintype.card S : ℝ≥0∞)⁻¹ else 0)) = _
  rw [e.tsum_eq (fun s => if a = s then (Fintype.card S : ℝ≥0∞)⁻¹ else 0)]
  simp

/-- The mass is precisely the finite fraction of roots satisfying a measurable test. -/
lemma law_apply (enc : S → Ω) (P : Set Ω) (hP : MeasurableSet P) :
    (law enc : Measure Ω) P = (Nat.card {s : S // enc s ∈ P} : ℝ≥0∞) / Fintype.card S := by
  classical
  let _ : MeasurableSpace S := ⊤
  have he : Measurable enc := fun _ _ => trivial
  change ((PMF.uniformOfFintype S).map enc).toMeasure P = _
  rw [PMF.toMeasure_map_apply _ _ _ he hP]
  rw [PMF.toMeasure_uniformOfFintype_apply (enc ⁻¹' P) (he hP), Nat.card_eq_fintype_card]
  rfl

lemma law_lintegral (enc : S → Ω) {f : Ω → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂(law enc : Measure Ω) = (∑ s, f (enc s)) / Fintype.card S := by
  classical
  let _ : MeasurableSpace S := ⊤
  have he : Measurable enc := fun _ _ => trivial
  change ∫⁻ x, f x ∂((PMF.uniformOfFintype S).map enc).toMeasure = _
  rw [← PMF.toMeasure_map _ _ he, lintegral_map hf he, lintegral_fintype]
  simp [div_eq_mul_inv, Finset.sum_mul]

lemma law_invariant (enc : S → Ω) {T : Ω → Ω} (hT : Measurable T)
    (e : S ≃ S) (h : ∀ s, enc (e s) = T (enc s)) :
    MeasurePreserving T (law enc : Measure Ω) (law enc : Measure Ω) := by
  refine ⟨hT, ?_⟩
  change (((PMF.uniformOfFintype S).map enc).toMeasure).map T = _
  rw [PMF.toMeasure_map _ _ hT, PMF.map_comp]
  have he : T ∘ enc = enc ∘ e := funext fun _ => (h _).symm
  rw [he, ← PMF.map_comp, uniform_equiv]
  rfl

section Compact
variable [TopologicalSpace Ω] [T2Space Ω] [CompactSpace Ω] [BorelSpace Ω]
variable [HasOuterApproxClosed Ω]

/-- This filter is the same for every space and every added mark. -/
abbrev U := Ultrafilter.of (atTop : Filter ℕ)

def limitLaw (p : ℕ → ProbabilityMeasure Ω) : ProbabilityMeasure Ω := (U.map p).lim

omit [HasOuterApproxClosed Ω] in
lemma converges (p : ℕ → ProbabilityMeasure Ω) : Tendsto p (U : Filter ℕ) (𝓝 (limitLaw p)) := by
  exact (U.map p).le_nhds_lim

lemma limitLaw_invariant (p : ℕ → ProbabilityMeasure Ω) {T : Ω → Ω} (hT : Continuous T)
    (h : ∀ n, MeasurePreserving T (p n : Measure Ω) (p n : Measure Ω)) :
    MeasurePreserving T (limitLaw p : Measure Ω) (limitLaw p : Measure Ω) := by
  have hlim := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ (converges p) hT
  have eqn (n : ℕ) : (p n).map hT.measurable.aemeasurable = p n :=
    ProbabilityMeasure.toMeasure_injective (h n).map_eq
  simp_rw [eqn] at hlim
  have eqμ := tendsto_nhds_unique hlim (converges p)
  exact ⟨hT.measurable, congrArg ProbabilityMeasure.toMeasure eqμ⟩

lemma limitLaw_open (p : ℕ → ProbabilityMeasure Ω) {G : Set Ω} (hG : IsOpen G)
    {b : ℝ≥0∞} (h : ∀ᶠ n in atTop, (p n : Measure Ω) G ≤ b) :
    (limitLaw p : Measure Ω) G ≤ b := by
  exact (ProbabilityMeasure.le_liminf_measure_open_of_tendsto (converges p) hG).trans
    (liminf_le_of_frequently_le ((h.filter_mono (Ultrafilter.of_le _)).frequently))

lemma limitLaw_closed (p : ℕ → ProbabilityMeasure Ω) {F : Set Ω} (hF : IsClosed F)
    {b : ℝ≥0∞} (h : ∀ᶠ n in atTop, b ≤ (p n : Measure Ω) F) :
    b ≤ (limitLaw p : Measure Ω) F := by
  apply le_trans _ (ProbabilityMeasure.limsup_measure_closed_le_of_tendsto (converges p) hF)
  exact le_limsup_of_frequently_le ((h.filter_mono (Ultrafilter.of_le _)).frequently)

/-- Inconsistent finite witnesses are open cylinders. Vanishing prelimit errors allow all
of countably many local constraints to hold simultaneously almost surely. -/
lemma ae_no_forbidden (p : ℕ → ProbabilityMeasure Ω) {C : Type*} [Countable C]
    (bad : C → Set Ω) (hopen : ∀ c, IsOpen (bad c))
    (h : ∀ c, Tendsto (fun n => (p n : Measure Ω) (bad c)) atTop (𝓝 0)) :
    ∀ᵐ ω ∂(limitLaw p : Measure Ω), ∀ c, ω ∉ bad c := by
  apply ae_all_iff.mpr
  intro c
  have h' := (h c).mono_left (Ultrafilter.of_le (atTop : Filter ℕ))
  have hz := ProbabilityMeasure.le_liminf_measure_open_of_tendsto (converges p) (hopen c)
  rw [h'.liminf_eq] at hz
  rw [ae_iff]
  simpa using bot_unique hz

omit [HasOuterApproxClosed Ω] in
/-- Unbounded lengths may be marked by their compact-valued bounded continuous truncations. -/
lemma limitLaw_lintegral (p : ℕ → ProbabilityMeasure Ω) (f : ℕ → Ω →ᵇ ℝ≥0) {C : ℝ≥0∞}
    (hmono : Monotone (fun k x => (f k x : ℝ≥0∞)))
    (h : ∀ k, ∀ᶠ n in atTop, ∫⁻ x, (f k x : ℝ≥0∞) ∂(p n : Measure Ω) ≤ C) :
    ∫⁻ x, ⨆ k, (f k x : ℝ≥0∞) ∂(limitLaw p : Measure Ω) ≤ C := by
  rw [lintegral_iSup (f := fun k x => (f k x : ℝ≥0∞)) (fun k => ENNReal.continuous_coe.measurable.comp (f k).continuous.measurable) hmono]
  apply iSup_le
  intro k
  exact le_of_tendsto ((ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto.mp (converges p)) (f k))
    ((h k).filter_mono (Ultrafilter.of_le _))

omit [HasOuterApproxClosed Ω] in
/-- One unbounded clock, by testing its continuous truncations. -/
theorem clock_bound (p : ℕ → ProbabilityMeasure Ω) {d : Ω → ℝ≥0∞} (hd : Continuous d)
    {C : ℝ≥0∞} (h : ∀ᶠ n in atTop, ∫⁻ x, d x ∂(p n : Measure Ω) ≤ C) :
    ∫⁻ x, d x ∂(limitLaw p : Measure Ω) ≤ C := by
  let b (k : ℕ) (x : Ω) := min (d x) (k : ℝ≥0∞)
  have hb (k : ℕ) (x : Ω) : b k x ≠ ∞ := ne_top_of_le_ne_top (ENNReal.natCast_ne_top k) (min_le_right _ _)
  let f (k : ℕ) : Ω →ᵇ ℝ≥0 := BoundedContinuousFunction.mkOfCompact
    ⟨fun x => (b k x).toNNReal, ENNReal.continuousOn_toNNReal.comp_continuous (hd.min continuous_const) (hb k)⟩
  have he (k : ℕ) (x : Ω) : (f k x : ℝ≥0∞) = b k x := ENNReal.coe_toNNReal (hb k x)
  have hmono : Monotone (fun k x => (f k x : ℝ≥0∞)) := by
    intro i j hij x
    change (f i x : ℝ≥0∞) ≤ (f j x : ℝ≥0∞)
    rw [he, he]
    exact min_le_min_left _ (Nat.cast_le.mpr hij)
  have hsup (x : Ω) : ⨆ k, (f k x : ℝ≥0∞) = d x := by
    simp_rw [he]
    change ⨆ k : ℕ, (d x ⊓ (k : ℝ≥0∞)) = d x
    rw [← inf_iSup_eq, ENNReal.iSup_natCast, inf_top_eq]
  have hμ := limitLaw_lintegral p f hmono (fun k => h.mono fun n hn =>
    (lintegral_mono (show (fun x => (f k x : ℝ≥0∞)) ≤ d from fun x => (he k x).le.trans (min_le_left _ _))).trans hn)
  simpa only [hsup] using hμ

omit [HasOuterApproxClosed Ω] in
/-- The same ultrafilter works for every further enrichment of the marked diagram. -/
lemma limitLaw_factor {V : Type*} [MeasurableSpace V] [TopologicalSpace V] [T2Space V] [CompactSpace V]
    [BorelSpace V] [HasOuterApproxClosed V] (p : ℕ → ProbabilityMeasure Ω) {f : Ω → V} (hf : Continuous f) :
    (limitLaw p).map hf.measurable.aemeasurable = limitLaw (fun n => (p n).map hf.measurable.aemeasurable) := by
  exact tendsto_nhds_unique (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ (converges p) hf)
    (converges _)

end Compact

section Torus

abbrev Rank := ℤ × ℤ
abbrev Torus (n : ℕ) := ZMod (n+1) × ZMod (n+1)

def quotient (n : ℕ) (x : Rank) : Torus n := (x.1, x.2)
@[simp] lemma quotient_add (n : ℕ) (x y : Rank) : quotient n (x+y) = quotient n x + quotient n y := by
  ext <;> simp [quotient]

variable {A : Type*}
def shift (g : Rank) (w : Rank → A) (x : Rank) : A := w (g+x)
lemma shift_cont [TopologicalSpace A] (g : Rank) : Continuous (shift (A := A) g) :=
  continuous_pi fun x => continuous_apply (g+x)

def periodic {n : ℕ} (w : Torus n → A) (z : Torus n) (x : Rank) : A := w (z + quotient n x)

variable [MeasurableSpace A]

def torusLaw {n : ℕ} (w : Torus n → A) := law (periodic w)

lemma torusLaw_invariant {n : ℕ} (w : Torus n → A) (g : Rank) :
    MeasurePreserving (shift g) (torusLaw w : Measure (Rank → A)) (torusLaw w : Measure (Rank → A)) := by
  apply law_invariant (periodic w) (measurable_pi_lambda _ fun x => measurable_pi_apply (g+x)) (Equiv.addLeft (quotient n g))
  intro s
  ext x
  change w (quotient n g + s + quotient n x) = w (s + quotient n (g + x))
  rw [quotient_add, add_comm (quotient n g) s, add_assoc]

/-- Loss of a fixed boundary collar in a square torus. -/
def collar1 (n r : ℕ) : Finset (ZMod (n+1)) :=
  (Finset.univ.filter fun z => z.val < r) ∪ (Finset.univ.filter fun z => n-z.val < r)

def collar (n r : ℕ) : Finset (Torus n) :=
  (collar1 n r ×ˢ Finset.univ) ∪ (Finset.univ ×ˢ collar1 n r)

lemma collar1_card (n r : ℕ) : (collar1 n r).card ≤ r+r := by
  apply (Finset.card_union_le _ _).trans
  apply Nat.add_le_add
  · rw [← Finset.card_range r]
    apply Finset.card_le_card_of_injOn ZMod.val
    · intro a ha
      exact Finset.mem_range.mpr (by simpa using (Finset.mem_filter.mp ha).2)
    · exact (ZMod.val_injective _).injOn
  · rw [← Finset.card_range r]
    apply Finset.card_le_card_of_injOn (fun z : ZMod (n+1) => n - z.val)
    · intro a ha
      exact Finset.mem_range.mpr (by simpa using (Finset.mem_filter.mp ha).2)
    · intro a ha b hb h
      apply ZMod.val_injective (n+1)
      have := ZMod.val_lt a
      have := ZMod.val_lt b
      change n-a.val = n-b.val at h
      omega

lemma collar_card (n r : ℕ) : (collar n r).card ≤ 4*r*(n+1) := by
  apply (Finset.card_union_le _ _).trans
  simp only [Finset.card_product, Finset.card_univ, ZMod.card]
  nlinarith only [Nat.mul_le_mul_right (n+1) (collar1_card n r)]

lemma law_le_collar {n r : ℕ} (w : Torus n → A) {G : Set (Rank → A)} (hG : MeasurableSet G)
    (h : ∀ z, periodic w z ∈ G → z ∈ collar n r) :
    (torusLaw w : Measure (Rank → A)) G ≤ ((4*r : ℕ) : ℝ≥0∞) / (↑(n+1 : ℕ) : ℝ≥0∞) := by
  classical
  rw [torusLaw, law_apply _ _ hG]
  have hc : Nat.card {z : Torus n // periodic w z ∈ G} ≤ 4*r*(n+1) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    exact (Finset.card_le_card (fun z hz => h z (Finset.mem_filter.mp hz).2)).trans (collar_card n r)
  have ht : Fintype.card (Torus n) = (n+1)*(n+1) := by simp [Torus, ZMod.card]
  rw [ht]
  apply (ENNReal.div_le_div_right (Nat.cast_le.mpr hc) _).trans
  push_cast
  exact le_of_eq (ENNReal.mul_div_mul_right _ _ (by positivity) (by finiteness))

lemma tends_zero_of_boundary (side : ℕ → ℕ) (hs : Tendsto side atTop atTop)
    (w : (j : ℕ) → Torus (side j) → A) {G : Set (Rank → A)} (hmeas : MeasurableSet G) (r : ℕ)
    (hbad : ∀ᶠ j in atTop, ∀ z, periodic (w j) z ∈ G → z ∈ collar (side j) r) :
    Tendsto (fun j => (torusLaw (w j) : Measure (Rank → A)) G) atTop (𝓝 0) := by
  have hs' : Tendsto (fun j => side j + 1) atTop atTop := by
    exact tendsto_atTop_mono (fun j => Nat.le_succ _) hs
  have hc' : (↑(4*r : ℕ) : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
  have ht := ENNReal.Tendsto.div (tendsto_const_nhds (x := (↑(4*r : ℕ) : ℝ≥0∞))) (Or.inr ENNReal.top_ne_zero)
    (ENNReal.tendsto_nat_nhds_top.comp hs') (Or.inr hc')
  simp only [ENNReal.div_top] at ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht (Eventually.of_forall fun j => bot_le)
  exact hbad.mono fun j hj => law_le_collar _ hmeas hj

section Result
variable [TopologicalSpace A] [T2Space A] [CompactSpace A] [SecondCountableTopology A] [BorelSpace A]
variable [HasOuterApproxClosed (Rank → A)]

/-- Almost every limiting configuration admits, on EVERY open neighborhood, safe underlying
finite patterns of arbitrarily large index. The roots can be required to avoid any fixed
collar, so periodic splices are never used as evidence for finite realizability. -/
theorem ae_local_realizable (side : ℕ → ℕ) (hs : Tendsto side atTop atTop)
    (w : (j : ℕ) → Torus (side j) → A) :
    ∀ᵐ ω ∂(limitLaw (fun j => torusLaw (w j)) : Measure (Rank → A)),
      ∀ (r N : ℕ) (V : Set (Rank → A)), V ∈ 𝓝 ω →
        ∃ (j : ℕ), N ≤ j ∧ ∃ z, z ∉ collar (side j) r ∧ periodic (w j) z ∈ V := by
  let cores (a : ℕ × ℕ) : Set (Rank → A) := {ω | ∃ j, a.2 ≤ j ∧ ∃ z, z ∉ collar (side j) a.1 ∧ periodic (w j) z = ω}
  let bad (a : ℕ × ℕ) := (closure (cores a))ᶜ
  have hbad (a) : IsOpen (bad a) := isClosed_closure.isOpen_compl
  have h := ae_no_forbidden (fun j => torusLaw (w j)) bad hbad (fun a => by
    apply tends_zero_of_boundary side hs w (hbad a).measurableSet a.1
    filter_upwards [eventually_ge_atTop a.2] with j hj z hz
    by_contra hn
    exact hz (subset_closure (show periodic (w j) z ∈ cores a from ⟨j, hj, z, hn, rfl⟩)))
  filter_upwards [h] with ω hω r N V hV
  have hc : ω ∈ closure (cores (r,N)) := by simpa [bad] using hω (r,N)
  obtain ⟨x, hxV, j, hj, z, hz, hzx⟩ := (mem_closure_iff_nhds.mp hc) V hV
  exact ⟨j, hj, z, hz, hzx ▸ hxV⟩

/-- Window sizes may follow any diverging sequence. Local bad events supported in fixed
collars disappear, and any positive density of a closed root property survives. -/
theorem periodic_limit {I : Type*} [Countable I] (side : ℕ → ℕ) (hs : Tendsto side atTop atTop)
    (w : (j : ℕ) → Torus (side j) → A)
    (bad : I → Set (Rank → A)) (hop : ∀ i, IsOpen (bad i)) (rad : I → ℕ)
    (hbad : ∀ i, ∀ᶠ j in atTop, ∀ z, periodic (w j) z ∈ bad i → z ∈ collar (side j) (rad i))
    (hot : Set (Rank → A)) (hc : IsClosed hot) (δ : ℝ≥0∞)
    (hd : ∀ᶠ j in atTop, δ ≤ (torusLaw (w j) : Measure (Rank → A)) hot) :
    let μ := limitLaw fun j => torusLaw (w j)
    (∀ g, MeasurePreserving (shift g) (μ : Measure (Rank → A)) (μ : Measure (Rank → A))) ∧
      (∀ᵐ ω ∂(μ : Measure (Rank → A)), ∀ i, ω ∉ bad i) ∧ δ ≤ (μ : Measure (Rank → A)) hot := by
  dsimp only
  refine ⟨fun g => limitLaw_invariant _ (shift_cont g) (fun j => torusLaw_invariant (w j) g),
    ae_no_forbidden _ bad hop ?_, limitLaw_closed _ hc hd⟩
  intro i
  exact tends_zero_of_boundary side hs w (hop i).measurableSet (rad i) (hbad i)

end Result
end Torus
end
end Erdos101.StationaryLimit27
#print axioms Erdos101.StationaryLimit27.periodic_limit
#print axioms Erdos101.StationaryLimit27.ae_local_realizable
#print axioms Erdos101.StationaryLimit27.clock_bound
#print axioms Erdos101.StationaryLimit27.limitLaw_factor
#print axioms Erdos101.StationaryLimit27.law_lintegral
