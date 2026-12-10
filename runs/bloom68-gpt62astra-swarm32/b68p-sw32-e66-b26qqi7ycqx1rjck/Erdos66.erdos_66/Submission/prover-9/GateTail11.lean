import FormalConjecturesUtil

open Filter Finset MeasureTheory ProbabilityTheory
open scoped Topology

namespace Erdos66.GateTail

variable {Ω K V D : Type*}

/-- Some `m` members of `N` are active. -/
def overEvent (A : K → Set Ω) (N : Finset K) (m : ℕ) : Set Ω :=
  ⋃ t ∈ N.powersetCard m, ⋂ i ∈ t, A i

open scoped Classical in
lemma mem_over_iff (A : K → Set Ω) (N : Finset K) (m : ℕ) (ω : Ω) :
    ω ∈ overEvent A N m ↔ m ≤ (N.filter (fun i ↦ ω ∈ A i)).card := by
  classical
  simp only [overEvent, Set.mem_iUnion, exists_prop, Set.mem_iInter, mem_powersetCard]
  constructor
  · rintro ⟨t, ⟨hN, rfl⟩, hA⟩
    exact card_le_card fun i hi ↦ mem_filter.mpr ⟨hN hi, hA i hi⟩
  · intro hc
    obtain ⟨t, ht, hcard⟩ := exists_subset_card_eq hc
    exact ⟨t, ⟨ht.trans (filter_subset _ _), hcard⟩, fun i hi ↦ (mem_filter.mp (ht hi)).2⟩

/-- Failure of the gate in one finite coarse graph. -/
def fail (A : K → Set Ω) (s : Finset V) (N : V → Finset K) (m : ℕ) : Set Ω :=
  ⋃ v ∈ s, overEvent A (N v) m

open scoped Classical in
lemma not_mem_fail_iff (A : K → Set Ω) (s : Finset V) (N : V → Finset K) (m : ℕ) (ω : Ω) :
    ω ∉ fail A s N m ↔ ∀ v ∈ s, ((N v).filter (fun i ↦ ω ∈ A i)).card < m := by
  classical
  simp [fail, mem_over_iff]

section Estimates
variable [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

omit [IsFiniteMeasure μ] in
theorem measureReal_over_le {A : K → Set Ω} {N : Finset K} {m : ℕ} {p : ℝ} (hp : 0 ≤ p)
    (h : ∀ t ∈ N.powersetCard m, μ.real (⋂ i ∈ t, A i) ≤ p ^ m) :
    μ.real (overEvent A N m) ≤ ((N.card : ℝ) * p)^m := by
  classical
  calc
    _ ≤ ∑ t ∈ N.powersetCard m, μ.real (⋂ i ∈ t, A i) := measureReal_biUnion_finset_le ..
    _ ≤ ∑ _t ∈ N.powersetCard m, p^m := sum_le_sum h
    _ = (N.card.choose m : ℝ) * p^m := by simp
    _ ≤ ((N.card : ℝ) * p)^m := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.choose_le_pow N.card m) (pow_nonneg hp _)

theorem indep_over_le {A : K → Set Ω} (hi : iIndepSet A μ) {N : Finset K} (m : ℕ) {p : ℝ}
    (hp : 0 ≤ p) (hA : ∀ i ∈ N, μ.real (A i) ≤ p) :
    μ.real (overEvent A N m) ≤ ((N.card : ℝ)*p)^m := by
  apply measureReal_over_le hp
  intro t ht
  obtain ⟨hNt, hc⟩ := mem_powersetCard.mp ht
  rw [measureReal_def, hi.meas_biInter, ENNReal.toReal_prod]
  simpa [hc, measureReal_def] using (prod_le_prod (s := t) (f := fun i ↦ μ.real (A i)) (g := fun _ ↦ p)
    (fun _ _ ↦ measureReal_nonneg) fun i hi ↦ hA _ (hNt hi))

theorem indep_fail_le {A : K → Set Ω} (hi : iIndepSet A μ) (s : Finset V) (N : V → Finset K)
    (m : ℕ) {p d : ℝ} (hp : 0 ≤ p) (hd : ∀ v ∈ s, ((N v).card : ℝ) ≤ d)
    (hA : ∀ v ∈ s, ∀ i ∈ N v, μ.real (A i) ≤ p) :
    μ.real (fail A s N m) ≤ s.card * (d*p)^m := by
  classical
  refine (measureReal_biUnion_finset_le (μ := μ) s _).trans ((sum_le_sum (g := fun _ : V ↦ (d*p)^m) ?_).trans_eq ?_)
  · intro v hv
    exact (indep_over_le hi m hp (hA v hv)).trans
      (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right (hd v hv) hp) _)
  · simp

theorem indep_coarse_union_le {A : K → Set Ω} (hi : iIndepSet A μ) (C : Finset D)
    (s : D → Finset V) (N : D → V → Finset K) (m : ℕ) {p d vMax : ℝ} (hp : 0 ≤ p)
    (hd : 0 ≤ d) (hv : ∀ j ∈ C, ((s j).card : ℝ) ≤ vMax)
    (hD : ∀ j ∈ C, ∀ v ∈ s j, ((N j v).card : ℝ) ≤ d)
    (hA : ∀ j ∈ C, ∀ v ∈ s j, ∀ i ∈ N j v, μ.real (A i) ≤ p) :
    μ.real (⋃ j ∈ C, fail A (s j) (N j) m) ≤ C.card * (vMax * (d*p)^m) := by
  classical
  refine (measureReal_biUnion_finset_le (μ := μ) C _).trans ((sum_le_sum (g := fun _ : D ↦ vMax * (d*p)^m) ?_).trans_eq ?_)
  · intro j hj
    exact (indep_fail_le hi (s j) (N j) m hp (hD j hj) (hA j hj)).trans
      (mul_le_mul_of_nonneg_right (hv j hj) (by positivity))
  · simp
end Estimates

section PiActivations
variable {X : K → Type*} [∀ i, MeasurableSpace (X i)]

theorem indep_coords (p : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (p i)]
    {B : ∀ i, Set (X i)} (hB : ∀ i, MeasurableSet (B i)) :
    iIndepSet (fun i ↦ (Function.eval i) ⁻¹' B i) (Measure.infinitePi p) := by
  refine (iIndepSet_iff_meas_biInter (fun i ↦ (hB i).preimage (measurable_pi_apply i))).mpr ?_
  have h := iIndepFun_infinitePi (P := p) (X := fun i (x : X i) ↦ x) (fun _ ↦ measurable_id)
  intro s
  exact h.measure_inter_preimage_eq_mul s (fun i _ ↦ hB i)

lemma measureReal_coord (p : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (p i)]
    (i : K) {b : Set (X i)} (hb : MeasurableSet b) :
    (Measure.infinitePi p).real (Function.eval i ⁻¹' b) = (p i).real b := by
  rw [measureReal_def, (measurePreserving_eval_infinitePi p i).measure_preimage hb.nullMeasurableSet]
  rfl
end PiActivations

end Erdos66.GateTail
