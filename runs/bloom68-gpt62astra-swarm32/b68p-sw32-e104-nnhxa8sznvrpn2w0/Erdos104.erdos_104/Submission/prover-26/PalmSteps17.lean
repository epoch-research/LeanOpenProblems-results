import Submission.PalmTransport17

/-!
# Interpolating stationary slot jumps into Palm steps

A positive-length deterministic lattice path for each edge tile gives a new
stationary matching. Its roles are the old marked roles and one *distinct*
role for every interior time of every edge type. The root is at the current
path position, not permanently at the source mark. No assumption is made
about intersections, retracing or coincident positions of different paths.
`Subdivision.intensity_eq_jump_cost` counts these steps with multiplicity.
`manhattan` is the horizontal-then-vertical unit-step instance.
-/

open MeasureTheory Filter Set
open scoped ENNReal

namespace Erdos104.Stationary.Palm

variable {Ω L I : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- A tile with `inner i` interior times has `inner i + 1` steps. Values of
`pos` beyond this endpoint are immaterial. -/
structure Subdivision (R : Tiles Ω L I) where
  inner : I → ℕ
  pos : I → ℕ → Grid
  first : ∀ i, pos i 0 = 0
  last : ∀ i, pos i (inner i + 1) = R.disp i

/-- Discrete Palm roles: `inl l` is a mark; `inr ⟨i,k⟩` is time `k+1` of edge `i`. -/
def StepRole (L : Type*) {I : Type*} (m : I → ℕ) := L ⊕ ((i : I) × Fin (m i))

instance {m : I → ℕ} : MeasurableSpace (StepRole L m) := ⊤
instance {m : I → ℕ} : MeasurableSingletonClass (StepRole L m) := ⟨fun _ => trivial⟩
instance {m : I → ℕ} [Countable I] [Countable L] : Countable (StepRole L m) :=
  inferInstanceAs (Countable (L ⊕ ((i : I) × Fin (m i))))

namespace Subdivision
variable {R : Tiles Ω L I} (P : Subdivision R)

/-- The configuration rooted at path position `v` is live there precisely if
the original tile event occurs after re-rooting by `-v`. -/
def occurs (a : Action μ) (A : L → Set Ω) : StepRole L P.inner → Set Ω
  | Sum.inl l => A l
  | Sum.inr ⟨i,k⟩ => a.atSite (-(P.pos i (k.val + 1))) ⁻¹' R.event i

theorem measurable_occurs (a : Action μ) {A : L → Set Ω} (hA : ∀ l, MeasurableSet (A l))
    (hB : ∀ i, MeasurableSet (R.event i)) : ∀ j, MeasurableSet (P.occurs a A j)
  | Sum.inl l => hA l
  | Sum.inr ⟨i,_⟩ => (a.preserving _).measurable (hB i)

abbrev Index := (i : I) × Fin (P.inner i + 1)

/-- The actual single-step tiles. The last step lands on a mark, not on a
second copy of that mark. -/
def steps (a : Action μ) : Tiles Ω (StepRole L P.inner) P.Index where
  src := fun ⟨i,k⟩ => Fin.cases (Sum.inl (R.src i)) (fun t => Sum.inr ⟨i,t⟩) k
  dst := fun ⟨i,k⟩ => Fin.lastCases (Sum.inl (R.dst i)) (fun t => Sum.inr ⟨i,t⟩) k
  disp := fun ⟨i,k⟩ => P.pos i (k.val + 1) - P.pos i k.val
  event := fun ⟨i,k⟩ => a.atSite (-(P.pos i k.val)) ⁻¹' R.event i

theorem measurable_steps (a : Action μ) (hB : ∀ i, MeasurableSet (R.event i)) (j : P.Index) :
    MeasurableSet ((P.steps a).event j) := (a.preserving _).measurable (hB j.1)

private theorem incoming_iff (a : Action μ) (i : I) (k : Fin (P.inner i + 1)) (x : Ω) :
    a.atSite (-((P.steps a).disp ⟨i,k⟩)) x ∈ (P.steps a).event ⟨i,k⟩ ↔
      a.atSite (-(P.pos i (k.val + 1))) x ∈ R.event i := by
  change a.atSite (-P.pos i k.val) (a.atSite (-(P.pos i (k.val + 1) - P.pos i k.val)) x) ∈ R.event i ↔ _
  rw [← a.at_add]
  abel_nf

private def fromSource (m : I → ℕ) : (I ⊕ ((i : I) × Fin (m i))) ≃ ((i : I) × Fin (m i + 1)) where
  toFun := Sum.elim (fun i => ⟨i,0⟩) (fun ⟨i,k⟩ => ⟨i,k.succ⟩)
  invFun := fun ⟨i,k⟩ => Fin.cases (Sum.inl i) (fun t => Sum.inr ⟨i,t⟩) k
  left_inv := by rintro (i|⟨i,k⟩) <;> simp
  right_inv := by rintro ⟨i,k⟩; induction k using Fin.cases <;> simp

private def fromTarget (m : I → ℕ) : (I ⊕ ((i : I) × Fin (m i))) ≃ ((i : I) × Fin (m i + 1)) where
  toFun := Sum.elim (fun i => ⟨i, Fin.last _⟩) (fun ⟨i,k⟩ => ⟨i,k.castSucc⟩)
  invFun := fun ⟨i,k⟩ => Fin.lastCases (Sum.inl i) (fun t => Sum.inr ⟨i,t⟩) k
  left_inv := by rintro (i|⟨i,k⟩) <;> simp
  right_inv := by rintro ⟨i,k⟩; induction k using Fin.lastCases <;> simp

private theorem reindex {I J : Type*} {live : Prop} {p : I → Prop} {q : J → Prop}
    (H : PartitionAt live p) (e : I ≃ J) (h : ∀ i, q (e i) ↔ p i) : PartitionAt live q := by
  constructor
  · intro j hj
    obtain ⟨i,rfl⟩ := e.surjective j
    exact H.sound i ((h i).1 hj)
  · intro hl
    obtain ⟨i,hi,hu⟩ := H.unique hl
    refine ⟨e i,(h i).2 hi,?_⟩
    intro j hj
    obtain ⟨i',rfl⟩ := e.surjective j
    exact congrArg e (hu _ ((h _).1 hj))

private theorem extend {M : Type*} {live : L → Prop} {B : I → Prop} {s : I → L}
    (H : ∀ l, PartitionAt (live l) (fun i => s i = l ∧ B i)) (C : M → Prop) (t : L ⊕ M) :
    PartitionAt (Sum.elim live C t) (fun j => Sum.map s id j = t ∧ Sum.elim B C j) := by
  cases t with
  | inl l =>
    constructor
    · rintro (i|m) ⟨h,h'⟩
      · exact (H l).sound i ⟨Sum.inl.inj h,h'⟩
      · cases h
    · intro hl
      obtain ⟨i,hi,hu⟩ := (H l).unique hl
      refine ⟨Sum.inl i,⟨congrArg Sum.inl hi.1,hi.2⟩,?_⟩
      rintro (j|m) ⟨h,h'⟩
      · exact congrArg Sum.inl (hu _ ⟨Sum.inl.inj h,h'⟩)
      · cases h
  | inr m =>
    constructor
    · rintro (i|n) ⟨h,h'⟩
      · cases h
      · exact (Sum.inr.inj h : n = m) ▸ h'
    · intro hm
      refine ⟨Sum.inr m,⟨rfl,hm⟩,?_⟩
      rintro (i|n) ⟨h,_⟩
      · cases h
      · exact congrArg Sum.inr (Sum.inr.inj h : n = m)

/-- Refining a bijective mark-to-mark matching into steps preserves both local
partitions, including at the endpoints. This is pointwise, before integration. -/
theorem matches_steps (a : Action μ) {A : L → Set Ω} {x : Ω} (h : R.Matches a A x) :
    (P.steps a).Matches a (P.occurs a A) x := by
  let C (q : (i : I) × Fin (P.inner i)) := x ∈ P.occurs a A (Sum.inr q)
  have ht (t : StepRole L P.inner) : Sum.elim (fun l => x ∈ A l) C t = (x ∈ P.occurs a A t) := by
    rcases t with l | ⟨i,k⟩ <;> rfl
  constructor
  · intro t
    have H := extend h.outgoing C t
    rw [ht] at H
    apply reindex H (fromSource P.inner)
    rintro (i|⟨i,k⟩)
    · simp [fromSource, steps, P.first, a.at_zero, StepRole, Fin.cases_zero]
    · simp [fromSource, steps, C, occurs, StepRole, Fin.cases_succ]
  · intro t
    have H := extend h.incoming C t
    rw [ht] at H
    apply reindex H (fromTarget P.inner)
    rintro (i|⟨i,k⟩)
    · rw [show fromTarget P.inner (Sum.inl i) = ⟨i,Fin.last _⟩ from rfl, incoming_iff]
      simp [steps, P.last, StepRole, Fin.lastCases_last]
    · rw [show fromTarget P.inner (Sum.inr ⟨i,k⟩) = ⟨i,k.castSucc⟩ from rfl, incoming_iff]
      simp [steps, C, occurs, StepRole, Fin.lastCases_castSucc]

/-- Re-rooted step permutation, not merely the return map at marks. -/
theorem transport [Countable I] [Countable L] [SFinite μ] (a : Action μ) (A : L → Set Ω)
    (hB : ∀ i, MeasurableSet (R.event i)) (h : ∀ᵐ x ∂μ, R.Matches a A x) :
    ∃ T : (Ω × StepRole L P.inner) ≃ᵐ _, (P.steps a).Transport a (P.occurs a A) T :=
  exists_transport a (P.occurs a A) (P.steps a) (P.measurable_steps a hB) (h.mono fun _ => P.matches_steps a)

/-- Exact length-bias formula: overlaps count once for each visiting time, and
stationarity moves each step's mass back to its jump origin. -/
theorem intensity_eq_jump_cost [Countable I] [Countable L] [SFinite μ] (a : Action μ) {A : L → Set Ω}
    (hA : ∀ l, MeasurableSet (A l)) (hB : ∀ i, MeasurableSet (R.event i))
    (h : ∀ᵐ x ∂μ, R.Matches a A x) :
    intensity μ (P.occurs a A) = ∑' i, ((P.inner i + 1 : ℕ) : ℝ≥0∞) * μ (R.event i) := by
  rw [intensity_eq_sum_tiles (P.measurable_occurs a hA hB) (P.steps a).src (P.steps a).event
    (P.measurable_steps a hB) (h.mono fun _ hx => (P.matches_steps a hx).outgoing)]
  have mass (j : P.Index) : μ ((P.steps a).event j) = μ (R.event j.1) :=
    (a.preserving _).measure_preimage (hB _).nullMeasurableSet
  simp_rw [mass]
  rw [ENNReal.tsum_sigma (fun i (_ : Fin (P.inner i + 1)) => μ (R.event i))]
  simp [tsum_fintype, nsmul_eq_mul]

/-- Positive mark intensity persists under subdivision, even for unbounded jump lengths. -/
theorem intensity_le [MeasurableSpace L] [Countable I] [Countable L] [MeasurableSingletonClass L]
    [SFinite μ] (a : Action μ) {A : L → Set Ω} (hA : ∀ l, MeasurableSet (A l))
    (hB : ∀ i, MeasurableSet (R.event i)) (h : ∀ᵐ x ∂μ, R.Matches a A x) :
    intensity μ A ≤ intensity μ (P.occurs a A) := by
  rw [P.intensity_eq_jump_cost a hA hB h,
    intensity_eq_sum_tiles hA R.src R.event hB (h.mono fun _ => Tiles.Matches.outgoing)]
  exact ENNReal.tsum_le_tsum fun i => le_mul_of_one_le_left' (by simp)

end Subdivision

/-- Integer Manhattan jump length. -/
def taxiLength (d : Grid) : ℕ := d.1.natAbs + d.2.natAbs

theorem taxiLength_pos {d : Grid} (hd : d ≠ 0) : 0 < taxiLength d := by
  apply Nat.pos_of_ne_zero
  simpa [taxiLength, Prod.ext_iff] using hd

/-- From time zero to `taxiLength d`, first traverse the signed horizontal
component, then the signed vertical component. -/
def taxiPos (d : Grid) (k : ℕ) : Grid :=
  (d.1.sign * (min k d.1.natAbs : ℕ), d.2.sign * (k - d.1.natAbs : ℕ))

@[simp] theorem taxiPos_zero (d : Grid) : taxiPos d 0 = 0 := by simp [taxiPos]
@[simp] theorem taxiPos_end (d : Grid) : taxiPos d (taxiLength d) = d := by
  simp [taxiLength, taxiPos, Int.sign_mul_abs]

/-- Every counted step really is a signed lattice unit step. -/
theorem taxiPos_unit (d : Grid) {k : ℕ} (hk : k < taxiLength d) :
    taxiLength (taxiPos d (k+1) - taxiPos d k) = 1 := by
  by_cases hx : k < d.1.natAbs
  · have hne : d.1 ≠ 0 := fun h => by simp [h] at hx
    have hs : k+1 ≤ d.1.natAbs := by omega
    have he : taxiPos d (k+1) - taxiPos d k = (d.1.sign, 0) := by
      ext <;> simp [taxiPos, min_eq_left hx.le, min_eq_left hs, Nat.sub_eq_zero_of_le hx.le,
        Nat.sub_eq_zero_of_le hs, mul_add]
    simp [he, taxiLength, Int.natAbs_sign, hne]
  · have hx' := Nat.le_of_not_gt hx
    have hx'' : d.1.natAbs ≤ k+1 := by omega
    have hy : d.2 ≠ 0 := by
      intro hz
      simp [taxiLength, hz] at hk
      omega
    have hs : k+1 - d.1.natAbs = k - d.1.natAbs + 1 := by omega
    have he : taxiPos d (k+1) - taxiPos d k = (0, d.2.sign) := by
      ext <;> simp [taxiPos, min_eq_right hx', min_eq_right hx'', hs, mul_add]
    simp [he, taxiLength, Int.natAbs_sign, hy]

/-- No zero-displacement edges are counted as spurious unit steps. For an
edge dictionary containing zero, index the nonzero tiles by a subtype. -/
def manhattan {R : Tiles Ω L I} (hn : ∀ i, R.disp i ≠ 0) : Subdivision R where
  inner := fun i => taxiLength (R.disp i) - 1
  pos := fun i => taxiPos (R.disp i)
  first := fun i => taxiPos_zero _
  last := fun i => by rw [Nat.sub_add_cancel (taxiLength_pos (hn i)), taxiPos_end]

theorem manhattan_unit {R : Tiles Ω L I} (hn : ∀ i, R.disp i ≠ 0) (a : Action μ)
    (j : (manhattan hn).Index) : taxiLength (((manhattan hn).steps a).disp j) = 1 := by
  apply taxiPos_unit
  simpa [manhattan, Nat.sub_add_cancel (taxiLength_pos (hn j.1))] using j.2.isLt

theorem manhattan_intensity [Countable I] [Countable L] [SFinite μ] {R : Tiles Ω L I}
    (hn : ∀ i, R.disp i ≠ 0) (a : Action μ) {A : L → Set Ω} (hA : ∀ l, MeasurableSet (A l))
    (hB : ∀ i, MeasurableSet (R.event i)) (h : ∀ᵐ x ∂μ, R.Matches a A x) :
    intensity μ ((manhattan hn).occurs a A) = ∑' i, (taxiLength (R.disp i) : ℝ≥0∞) * μ (R.event i) := by
  rw [(manhattan hn).intensity_eq_jump_cost a hA hB h]
  exact tsum_congr fun i => by rw [manhattan, Nat.sub_add_cancel (taxiLength_pos (hn i))]

end Erdos104.Stationary.Palm
