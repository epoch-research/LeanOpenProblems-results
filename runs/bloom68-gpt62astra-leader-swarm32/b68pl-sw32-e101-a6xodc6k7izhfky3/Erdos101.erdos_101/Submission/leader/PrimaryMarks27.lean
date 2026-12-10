import Submission.StationaryLimit27

/-! An invariant complete primary polynomial sign type on the stationary ordinal diagram.
All originally queried coordinates at relative sites refer to a *single* actual array. -/

namespace Erdos101.PrimaryMarks27
open Filter MeasureTheory Set Topology MvPolynomial
open StationaryLimit27
open scoped ENNReal
noncomputable section

abbrev Poly (K : Type*) := MvPolynomial (Rank × K) ℚ
abbrev Key (K : Type*) := Rank × Poly K
abbrev Mark (A K : Type*) := A × (Poly K → Fin 3)
abbrev Space (A K : Type*) := Rank → Mark A K

variable {A K : Type*}
local instance poly_count [Countable K] : Countable (Poly K) :=
  (AddMonoidAlgebra.coeff_injective (R:=ℚ) (M:=(Rank × K) →₀ ℕ)).countable

/-- 0 = zero, 1 = negative, 2 = positive. -/
def encodeSign (x : ℝ) : Fin 3 := if x = 0 then 0 else if x < 0 then 1 else 2
@[simp] lemma encodeSign_zero {x : ℝ} : encodeSign x = 0 ↔ x = 0 := by
  unfold encodeSign; split_ifs <;> simp_all
lemma encodeSign_neg {x : ℝ} : encodeSign x = 1 ↔ x < 0 := by
  unfold encodeSign; split_ifs <;> simp_all
lemma encodeSign_pos {x : ℝ} : encodeSign x = 2 ↔ 0 < x := by
  unfold encodeSign; split_ifs <;> simp_all <;> grind

def rooted {n : ℕ} (raw : Torus n → K → ℝ) (z : Torus n) (x : Rank × K) : ℝ :=
  raw (z + quotient n x.1) x.2

def enrich {n : ℕ} (aux : Torus n → A) (raw : Torus n → K → ℝ) (z : Torus n) : Mark A K :=
  (aux z, fun p => encodeSign (aeval (rooted raw z) p))

def move (g : Rank) (x : Rank × K) : Rank × K := (g + x.1, x.2)

def test (key : Key K) (ω : Space A K) : Fin 3 := (ω key.1).2 key.2

lemma test_cont [TopologicalSpace A] (key : Key K) : Continuous (test (A:=A) key) :=
  (continuous_apply key.2).comp (continuous_snd.comp (continuous_apply key.1))

lemma eval_periodic {n : ℕ} (aux : Torus n → A) (raw : Torus n → K → ℝ) (z : Torus n)
    (key : Key K) : test key (periodic (enrich aux raw) z) =
        encodeSign (aeval (rooted raw z) (rename (move key.1) key.2)) := by
  simp only [test, periodic, enrich, aeval_rename]
  congr 2
  ext1 x
  simp [rooted, move, add_assoc]

section Model
variable [TopologicalSpace A] [T2Space A] [SecondCountableTopology A] [MeasurableSpace A] [CompactSpace A] [BorelSpace A] [Countable K]
variable (side : ℕ → ℕ) (aux : (j : ℕ) → Torus (side j) → A) (raw : (j : ℕ) → Torus (side j) → K → ℝ)

def model : ProbabilityMeasure (Space A K) := limitLaw fun j => torusLaw (enrich (aux j) (raw j))

def dropSigns (ω : Space A K) : Rank → A := fun g => (ω g).1
omit [T2Space A] [SecondCountableTopology A] [MeasurableSpace A] [CompactSpace A] [BorelSpace A] [Countable K] in
lemma dropSigns_cont : Continuous (dropSigns (A:=A) (K:=K)) :=
  continuous_pi fun g => continuous_fst.comp (continuous_apply g)

/-- Forgetting the enrichment gives exactly the base limit (not a special sublaw). -/
theorem model_factor : (model side aux raw).map dropSigns_cont.measurable.aemeasurable = limitLaw (fun j => torusLaw (aux j)) := by
  rw [model, limitLaw_factor _ dropSigns_cont]
  congr 1
  funext j
  apply ProbabilityMeasure.toMeasure_injective
  change Measure.map dropSigns _ = _
  unfold torusLaw law
  rw [ProbabilityMeasure.coe_mk, PMF.toMeasure_map _ _ dropSigns_cont.measurable, PMF.map_comp]
  rfl

theorem model_preserves (g : Rank) : MeasurePreserving (shift g)
    (model side aux raw : Measure (Space A K)) (model side aux raw : Measure (Space A K)) :=
  limitLaw_invariant _ (shift_cont g) (fun _j => torusLaw_invariant _ g)

/-- Joint fitting of ALL finite queries, with any open auxiliary-shape evidence, at one
true sample. `V` may prescribe a finite-clock neighborhood of whole successor arcs. -/
theorem common_root (hs : Tendsto side atTop atTop) :
    ∀ᵐ ω ∂(model side aux raw : Measure (Space A K)), ∀ (keys : Finset (Key K)),
     ∀ (r N : ℕ) (V : Set (Space A K)), V ∈ 𝓝 ω →
      ∃ j ≥ N, ∃ z : Torus (side j), z ∉ collar (side j) r ∧
        periodic (enrich (aux j) (raw j)) z ∈ V ∧
        ∀ q ∈ keys, encodeSign (aeval (rooted (raw j) z) (rename (move q.1) q.2)) = test q ω := by
  filter_upwards [ae_local_realizable side hs (fun j => enrich (aux j) (raw j))] with ω hω keys r N V hV
  let nbhd : Set (Space A K) := ⋂ q ∈ (keys : Set (Key K)), (test q) ⁻¹' {test q ω}
  have hb : nbhd ∈ 𝓝 ω := by
    apply (biInter_mem keys.finite_toSet).mpr
    intro q hq
    exact ((isOpen_discrete _).preimage (test_cont q)).mem_nhds rfl
  obtain ⟨j, hj, z, hz, hzV, hzn⟩ := hω r N (V ∩ nbhd) (inter_mem hV hb)
  refine ⟨j, hj, z, hz, hzV, fun q hq => ?_⟩
  rw [← eval_periodic (aux j) (raw j)]
  exact mem_iInter₂.mp hzn q hq

/-- The rooted polynomial type is genuinely finite-realizable over `ℝ`, and independent of
the choice of rank chart origin via a concrete reindexing of variables. -/
theorem model_primary (hs : Tendsto side atTop atTop) :
    ∀ᵐ ω ∂(model side aux raw : Measure (Space A K)),
    (∀ g (p : Poly K), test (g,p) ω = test (0,rename (move g) p) ω) ∧
    (∀ P : Finset (Poly K), ∃ a : Rank × K → ℝ, ∀ p ∈ P, encodeSign (aeval a p) = test (0,p) ω) := by
  classical
  filter_upwards [common_root side aux raw hs] with ω hω
  have h0 (x : Rank × K) : move (0:Rank) x = x := by simp [move]
  have hr0 (p : Poly K) : rename (move (0:Rank)) p = p := by
    rw [show (move (K:=K) (0:Rank)) = id from funext h0, rename_id_apply]
  constructor
  · intro g p
    let S : Finset (Key K) := {(g,p), (0,rename (move g) p)}
    obtain ⟨j, -, z, -, -, h⟩ := hω S 0 0 _ univ_mem
    have hx := h (g,p) (by simp [S])
    have hy := h (0,rename (move g) p) (by simp [S])
    simpa only [hr0] using hx.symm.trans (by simpa only [hr0] using hy)
  · intro P
    obtain ⟨j, -, z, -, -, h⟩ := hω (P.image (Prod.mk (0 : Rank))) 0 0 _ univ_mem
    refine ⟨rooted (raw j) z, fun p hp => ?_⟩
    simpa only [hr0] using h (0,p) (Finset.mem_image_of_mem _ hp)

end Model
end
end Erdos101.PrimaryMarks27
