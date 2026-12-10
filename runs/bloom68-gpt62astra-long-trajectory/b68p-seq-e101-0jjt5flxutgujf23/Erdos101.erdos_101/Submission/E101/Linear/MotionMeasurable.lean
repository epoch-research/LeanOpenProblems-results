import Submission.E101.Linear.MotionBasic

/-!
# Borel tests for the parent motion space

The base only carries a σ-algebra. Row indices and slot indices are countable;
real coefficients and even the finite support of each row may vary. There is
no existential projection over an uncountable space of coefficients. For each
finite row witness, eliminate one nonzero pivot at a time. Pivot *positions*
range over the countable slot set; only real arithmetic and zero tests remain.
-/

namespace E101.Motion

open Module Submodule LinearMap Set

noncomputable section

variable {Ω J X T : Type*} [MeasurableSpace Ω]

/-- Coordinatewise measurability; in particular no fixed finite support is required. -/
abbrev MeasurableSparse (b : Ω → Sparse X) := ∀ i, Measurable fun ω => b ω i

abbrev MeasurableRows (R : Ω → System J X) := ∀ j, MeasurableSparse fun ω => R ω j

private def pivot (i : X) (p : Sparse X) : Sparse X →ₗ[ℝ] Sparse X :=
  LinearMap.id - (Finsupp.lapply i).smulRight ((p i)⁻¹ • p)

private theorem pivot_ker (i : X) (p : Sparse X) (hp : p i ≠ 0) :
    ker (pivot i p) = span ℝ {p} := by
  apply le_antisymm
  · intro x hx
    change x - x i • ((p i)⁻¹ • p) = 0 at hx
    exact mem_span_singleton.mpr ⟨x i * (p i)⁻¹, (smul_smul ..).symm.trans (sub_eq_zero.mp hx).symm⟩
  · rw [span_singleton_le_iff_mem]
    change p - p i • ((p i)⁻¹ • p) = 0
    rw [smul_smul, mul_inv_cancel₀ hp, one_smul, sub_self]

private theorem pivot_test (i : X) (p b : Sparse X) (S : Set (Sparse X)) (hp : p i ≠ 0) :
    pivot i p b ∈ span ℝ (pivot i p '' S) ↔ b ∈ span ℝ (insert p S) := by
  rw [← Submodule.map_span, ← Submodule.mem_comap, comap_map_eq, pivot_ker i p hp, span_insert, sup_comm]

private theorem measurable_pivot (i : X) {p b : Ω → Sparse X}
    (hp : MeasurableSparse p) (hb : MeasurableSparse b) :
    MeasurableSparse fun ω => pivot i (p ω) (b ω) := fun k =>
  (hb k).sub ((hb i).mul ((hp i).inv.mul (hp k)))

private theorem measurable_zero [Countable X] {b : Ω → Sparse X} (hb : MeasurableSparse b) :
    Measurable fun ω => b ω = 0 := by
  have test (x : Sparse X) : x = 0 ↔ ∀ i, x i = 0 := ⟨fun h => h ▸ fun _ => rfl, fun h => Finsupp.ext h⟩
  simp_rw [test]
  exact .forall fun i => (hb i).eq_const 0

/-- Finite elimination (including zero, repeated, or redundant rows). -/
theorem measurable_mem_finite_span [Countable X] (s : Finset J) (R : Ω → System J X)
    (b : Ω → Sparse X) (hR : MeasurableRows R) (hb : MeasurableSparse b) :
    Measurable fun ω => b ω ∈ span ℝ (R ω '' (s : Set J)) := by
  classical
  induction s using Finset.induction_on generalizing R b with
  | empty => simpa using measurable_zero hb
  | insert j s _ ih =>
    let P (i : X) (ω : Ω) := pivot i (R ω j)
    have test (ω) : b ω ∈ span ℝ (R ω '' (↑(insert j s) : Set J)) ↔
        (R ω j = 0 ∧ b ω ∈ span ℝ (R ω '' (s : Set J))) ∨
        ∃ i, R ω j i ≠ 0 ∧ P i ω (b ω) ∈ span ℝ ((P i ω ∘ R ω) '' (s : Set J)) := by
      rw [Finset.coe_insert, image_insert_eq]
      constructor
      · intro h
        by_cases h0 : R ω j = 0
        · exact .inl ⟨h0, by simpa [h0] using h⟩
        · obtain ⟨i, hi⟩ : ∃ i, R ω j i ≠ 0 := by
            by_contra! hn; exact h0 (Finsupp.ext hn)
          exact .inr ⟨i, hi, by rw [Set.image_comp]; exact (pivot_test _ _ _ _ hi).mpr h⟩
      · rintro (⟨h0,h⟩ | ⟨i,hi,h⟩)
        · simpa [h0] using h
        · rw [Set.image_comp] at h; exact (pivot_test _ _ _ _ hi).mp h
    simp_rw [test]
    exact ((measurable_zero (hR j)).and (ih R b hR hb)).or (.exists fun i =>
      ((hR j i).eq_const 0).not.and (ih (fun ω => P i ω ∘ R ω) _
        (fun k => measurable_pivot i (hR j) (hR k)) (measurable_pivot i (hR j) hb)))

/-- Countably many choices of finite sets of row *indices* suffice. -/
theorem mem_rowSpan_iff_finite (R : System J X) (b : Sparse X) : b ∈ rowSpan R ↔
    ∃ s : Finset J, b ∈ span ℝ (R '' (s : Set J)) := by
  constructor
  · rw [mem_rowSpan_iff]
    rintro ⟨d, rfl⟩
    exact ⟨d.support, (Finsupp.mem_span_image_iff_linearCombination ℝ).mpr ⟨d, Finsupp.mem_supported_support .., rfl⟩⟩
  · rintro ⟨s, hs⟩; exact span_mono (image_subset_range ..) hs

/-- Measurable on the base itself (not just universally measurable). -/
theorem measurable_mem_rowSpan [Countable J] [Countable X] (R : Ω → System J X)
    (b : Ω → Sparse X) (hR : MeasurableRows R) (hb : MeasurableSparse b) :
    Measurable fun ω => b ω ∈ rowSpan (R ω) := by
  simp_rw [mem_rowSpan_iff_finite]
  exact .exists fun s => measurable_mem_finite_span s R b hR hb

/-- Membership in a coordinate span *after* imposing the parent equations. -/
theorem mkQ_mem_span_iff (R : System J X) (a : T → Sparse X) (s : Set T) (b : Sparse X) :
    (rowSpan R).mkQ b ∈ span ℝ (((rowSpan R).mkQ ∘ a) '' s) ↔
      b ∈ rowSpan (Sum.elim R fun i : s => a i) := by
  rw [Set.image_comp, ← Submodule.map_span, ← Submodule.mem_comap, comap_map_mkQ,
    rowSpan, rowSpan, Set.Sum.elim_range, span_union, Set.image_eq_range]

/-- The additional evaluations can vary measurably too. -/
theorem measurable_mkQ_mem_span [Countable J] [Countable X] [Countable T]
    (R : Ω → System J X) (a : Ω → T → Sparse X) (s : Set T) (b : Ω → Sparse X)
    (hR : MeasurableRows R) (ha : MeasurableRows a) (hb : MeasurableSparse b) :
    Measurable fun ω => (rowSpan (R ω)).mkQ (b ω) ∈ span ℝ (((rowSpan (R ω)).mkQ ∘ a ω) '' s) := by
  simp_rw [mkQ_mem_span_iff]
  exact measurable_mem_rowSpan _ _ (fun j => Sum.rec (motive := fun j =>
    MeasurableSparse (fun ω => Sum.elim (R ω) (fun i : s => a ω i) j)) hR (fun i => ha i) j) hb

/-- Each independent-evaluation test needed for a chart is measurable. -/
theorem measurable_linearIndepOn [Countable J] [Countable X] [Countable T]
    (R : Ω → System J X) (a : Ω → T → Sparse X) (s : Set T)
    (hR : MeasurableRows R) (ha : MeasurableRows a) :
    Measurable fun ω => LinearIndepOn ℝ ((rowSpan (R ω)).mkQ ∘ a ω) s := by
  simp_rw [linearIndepOn_iff_notMem_span]
  exact .forall fun i => measurable_const.imp
    (measurable_mkQ_mem_span R a _ (fun ω => a ω i) hR ha (ha i)).not

/-- A rank stratum can be tested with bases selected *among* the specified readings. -/
private theorem span_rank_test {V : Type*} [AddCommGroup V] [Module ℝ V] [Finite T]
    (v : T → V) (n : ℕ) : finrank ℝ (span ℝ (Set.range v)) = n ↔
    ∃ f : Fin n → T, LinearIndependent ℝ (v ∘ f) ∧ ∀ j, v j ∈ span ℝ (v '' Set.range f) := by
  classical
  constructor
  · rintro rfl
    have := Module.Finite.span_of_finite ℝ (Set.finite_range v)
    obtain ⟨g, hg, hsp, hli⟩ := exists_fun_fin_finrank_span_eq ℝ (Set.range v)
    choose f hf using hg
    have he : v ∘ f = g := funext hf
    exact ⟨f, he ▸ hli, fun j => by
      rw [← Set.range_comp, he, hsp]; exact subset_span (Set.mem_range_self j)⟩
  · rintro ⟨f, hli, hall⟩
    have he : span ℝ (v '' Set.range f) = span ℝ (Set.range v) :=
      le_antisymm (span_mono (image_subset_range ..)) (span_le.mpr (Set.forall_mem_range.mpr hall))
    rw [← he, ← Set.range_comp, finrank_span_eq_card hli, Fintype.card_fin]

/-- The dimension of the simultaneous readings of **full** parent motions is a
measurable natural number. In particular all thresholds are measurable base events. -/
theorem measurable_readRank [Countable J] [Countable X] [Finite T]
    (R : Ω → System J X) (a : Ω → T → Sparse X) (hR : MeasurableRows R) (ha : MeasurableRows a) :
    Measurable fun ω => readRank (R ω) (a ω) := by
  classical
  apply measurable_to_countable'; intro n
  change MeasurableSet {ω | readRank (R ω) (a ω) = n}
  simp_rw [readRank_eq, span_rank_test]
  apply Measurable.setOf
  refine .exists fun f => Measurable.and ?_ (.forall fun i =>
    measurable_mkQ_mem_span R a _ (fun ω => a ω i) hR ha (ha i))
  simpa only [linearIndepOn_univ_iff, Function.comp_def] using
    measurable_linearIndepOn R (fun ω j => a ω (f j)) Set.univ hR (fun j => ha (f j))

theorem measurable_restrictionRank [Countable J] [Countable X] [Finite T]
    (R : Ω → System J X) (hR : MeasurableRows R) (slots : T → X) :
    Measurable fun ω => restrictionRank (R ω) slots :=
  measurable_readRank R _ hR fun _ _ => measurable_const

/-- The equations themselves also define a measurable graph, evaluated against
any coordinatewise measurable candidate profile. -/
theorem measurable_pairing [Countable X] (w : Ω → X → ℝ) (b : Ω → Sparse X)
    (hw : ∀ i, Measurable fun ω => w ω i) (hb : MeasurableSparse b) :
    Measurable fun ω => pairing (w ω) (b ω) := by
  classical
  have he (ω) : pairing (w ω) (b ω) = ∑' i, b ω i * w ω i := by
    rw [tsum_eq_sum (s := (b ω).support) (fun i hi => by simp [Finsupp.notMem_support_iff.mp hi])]
    rfl
  simp_rw [he]
  exact .tsum fun i => (hb i).mul (hw i)

theorem measurable_mem_full [Countable J] [Countable X] (R : Ω → System J X) (w : Ω → X → ℝ)
    (hR : MeasurableRows R) (hw : ∀ i, Measurable fun ω => w ω i) :
    Measurable fun ω => w ω ∈ full (R ω) := by
  simp_rw [mem_full_iff]
  exact .forall fun j => (measurable_pairing w _ hw (hR j)).eq_const 0

end

end E101.Motion
