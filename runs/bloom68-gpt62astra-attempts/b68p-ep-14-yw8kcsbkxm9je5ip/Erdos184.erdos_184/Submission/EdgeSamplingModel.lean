import Submission.LocalDefs
import Submission.Sampling
import Submission.SparseCost
import Mathlib.Probability.Distributions.Uniform

/-! # The independent edge-label experiment

Each edge of `E` receives a uniform label from `Fin (3*t)`. The first three labels,
with their original values in `Fin 3`, specify the three disjoint reservoirs.
-/

namespace EG184.Local.EdgeSampling

open MeasureTheory ProbabilityTheory Sampling SparseCost

noncomputable section

abbrev Label (t : ℕ) := Fin (3*t)
abbrev Draw (t : ℕ) (E : Edges) := E → Label t

abbrev labelMeasure (t : ℕ) [NeZero t] : Measure (Label t) :=
  (PMF.uniformOfFintype (Label t)).toMeasure

abbrev law (t : ℕ) [NeZero t] (E : Edges) : Measure (Draw t E) :=
  Measure.pi fun _ : E => labelMeasure t

def key (t : ℕ) [NeZero t] : Hue ↪ Label t :=
  Fin.castLEEmb (by have := NeZero.pos t; omega)

def active (t : ℕ) [NeZero t] : Finset (Label t) := Finset.univ.map (key t)

lemma key_mass (t : ℕ) [NeZero t] (l : Hue) :
    (labelMeasure t).real {key t l} = (3*(t : ℝ))⁻¹ := by
  rw [measureReal_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  simp [Label]

lemma active_mass (t : ℕ) [NeZero t] :
    (labelMeasure t).real (active t : Set (Label t)) = (t : ℝ)⁻¹ := by
  classical
  have hc : Fintype.card (active t : Set (Label t)) = 3 := by
    change Fintype.card (active t) = 3
    rw [Fintype.card_coe, active, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  rw [measureReal_def, PMF.toMeasure_uniformOfFintype_apply _ (active t).measurableSet, hc]
  simp [Label, ENNReal.toReal_div]
  ring

/-- Read a set of labels back as an ordinary edge set. -/
def select {t : ℕ} {E : Edges} (ω : Draw t E) (U : Set (Label t)) : Edges := by
  classical exact (Finset.univ.filter fun e : E => ω e ∈ U).map (Function.Embedding.subtype _)

lemma select_sub {t : ℕ} {E : Edges} (ω : Draw t E) (U : Set (Label t)) : select ω U ⊆ E := by
  intro e he
  obtain ⟨v, _, rfl⟩ := Finset.mem_map.mp he
  exact v.property

@[simp] lemma mem_select {t : ℕ} {E : Edges} (ω : Draw t E) (U : Set (Label t))
    {e : Edge} (he : e ∈ E) : e ∈ select ω U ↔ ω ⟨e, he⟩ ∈ U := by
  classical
  constructor
  · intro h
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp h
    exact (Finset.mem_filter.mp hv).2
  · intro h
    exact Finset.mem_map.mpr ⟨⟨e,he⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, rfl⟩

def part {t : ℕ} [NeZero t] {E : Edges} (ω : Draw t E) (l : Hue) := select ω {key t l}

/-- An edge belongs to channel `l` exactly when its drawn label has value `l.val`. -/
lemma mem_part_iff_val {t : ℕ} [NeZero t] {E : Edges} (ω : Draw t E) (l : Hue) (e : E) :
    (e : Edge) ∈ part ω l ↔ (ω e).val = l.val := by
  rw [part, mem_select ω _ e.property]
  exact Fin.ext_iff

theorem part_disjoint {t : ℕ} [NeZero t] {E : Edges} (ω : Draw t E) {l k : Hue} (hlk : l ≠ k) :
    Disjoint (part ω l) (part ω k) := by
  refine Finset.disjoint_left.mpr fun e hl hk => ?_
  have he := select_sub ω _ hl
  exact hlk ((key t).injective (((mem_select ω _ he).mp hl).symm.trans ((mem_select ω _ he).mp hk)))

theorem union_part {t : ℕ} [NeZero t] {E : Edges} (ω : Draw t E) :
    Finset.univ.biUnion (part ω) = select ω (active t) := by
  ext e
  by_cases he : e ∈ E
  · simp [part, mem_select ω _ he, active, eq_comm]
  · constructor
    · intro h
      obtain ⟨l, _, hl⟩ := Finset.mem_biUnion.mp h
      exact (he (select_sub ω _ hl)).elim
    · intro h
      exact (he (select_sub ω _ h)).elim

/-- The union keeps each host edge with probability exactly `1/t`. -/
theorem prob_mem_union {t : ℕ} [NeZero t] {E : Edges} (e : E) :
    (law t E).real {ω | (e : Edge) ∈ Finset.univ.biUnion (part ω)} = 1/(t : ℝ) := by
  simp_rw [union_part, mem_select _ _ e.property]
  simpa only [blockEvent_singleton, Finset.prod_singleton, active_mass, one_div] using
    prob_blockEvent (fun _ : E => labelMeasure t) {e} (fun _ => (active t : Set (Label t)))

/-- Coordinates that inspect edges of `P`. Taking a subtype, rather than choosing
an index for every potential edge, works even for edges outside the host. -/
def coords (E P : Edges) : Finset E := P.subtype (· ∈ E)

lemma coords_card_le (E P : Edges) : (coords E P).card ≤ P.card := by
  rw [coords, Finset.card_subtype]; exact Finset.card_filter_le ..

lemma coords_disjoint (E : Edges) {P Q : Edges} (h : Disjoint P Q) :
    Disjoint (coords E P) (coords E Q) := Finset.disjoint_left.mpr fun _ hp hq =>
  Finset.disjoint_left.mp h (Finset.mem_subtype.mp hp) (Finset.mem_subtype.mp hq)

/-- Exact count identity for the induced sampled graph. -/
lemma induced_card {t : ℕ} {E : Edges} (ω : Draw t E) (U : Set (Label t)) (B : Finset ℕ) :
    (inducedEdges B (select ω U)).card =
      count (coords E B.sym2) (fun e => {x : Draw t E | x e ∈ U}) ω := by
  classical
  unfold count
  rw [← Finset.card_map (Function.Embedding.subtype (· ∈ E))]
  congr 1
  ext e
  constructor
  · intro h
    obtain ⟨h₁,h₂⟩ := Finset.mem_inter.mp h
    have he := select_sub ω _ h₁
    exact Finset.mem_map.mpr ⟨⟨e, he⟩, Finset.mem_filter.mpr
      ⟨Finset.mem_subtype.mpr h₂, (mem_select ω U he).mp h₁⟩, rfl⟩
  · intro h
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp h
    obtain ⟨hvB, hvU⟩ := Finset.mem_filter.mp hv
    exact Finset.mem_inter.mpr ⟨(mem_select ω U v.property).mpr hvU, Finset.mem_subtype.mp hvB⟩

/-- The binomial upper tail for any one vertex set; loops, if present in the host,
are harmless for the coarse `|B|²` bound. -/
lemma induced_upper_tail {t : ℕ} [NeZero t] (E : Edges) (B : Finset ℕ) (k : ℕ) (hk : 0 < k) :
    (law t E).real {ω | k ≤ (inducedEdges B (select ω (active t))).card} ≤
      (Real.exp 1 * (B.card : ℝ)^2 * (t : ℝ)⁻¹ / k)^k := by
  classical
  let T := coords E B.sym2
  have hsize : T.card ≤ B.card^2 := calc
    _ ≤ B.sym2.card := coords_card_le ..
    _ ≤ B.card^2 := by
      rw [Finset.sym2_eq_image, sq, ← Finset.card_product]
      exact Finset.card_image_le
  simp_rw [induced_card]
  refine (prob_pi_count_ge_le_choose (fun _ : E => labelMeasure t) T
    (fun _ => (active t : Set (Label t))) k (fun _ _ => (active t).measurableSet)
    (fun _ _ => (active_mass t).le)).trans ?_
  refine (choose_mul_pow_le T.card k hk (inv_nonneg.mpr (Nat.cast_nonneg t))).trans ?_
  gcongr
  exact_mod_cast hsize

end
end EG184.Local.EdgeSampling
