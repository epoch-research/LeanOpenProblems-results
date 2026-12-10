import Submission.Reduction

/-!
# Independent covering criteria for affine avoidance

Parameters are ordered `(translation, scale)`: the parameter `p` sends `x` to
`p.2 * x + p.1`.  All covering statements below are sufficient criteria;
no existence of the small hitting sets is assumed without an explicit hypothesis.
-/

open Set MeasureTheory
open scoped ENNReal NNReal

namespace Erdos120Covering

open Erdos120Reduction

/-- Every parameter in `P` sends at least one point of `A` into `G`.
The translation is the first coordinate and the scale is the second. -/
def Hits (A G : Set ℝ) (P : Set (ℝ × ℝ)) : Prop :=
  ∀ p ∈ P, ∃ x ∈ A, p.2 * x + p.1 ∈ G

/-- Enlarge the pattern or the target, or restrict the parameter set. -/
theorem Hits.mono {A B G H : Set ℝ} {P Q : Set (ℝ × ℝ)}
    (h : Hits A G P) (hAB : A ⊆ B) (hGH : G ⊆ H) (hQP : Q ⊆ P) :
    Hits B H Q := by
  intro p hp
  obtain ⟨x, hx, hxG⟩ := h p (hQP hp)
  exact ⟨x, hAB hx, hGH hxG⟩

theorem Hits.mono_pattern {A B G : Set ℝ} {P : Set (ℝ × ℝ)}
    (h : Hits A G P) (hAB : A ⊆ B) : Hits B G P :=
  h.mono hAB Subset.rfl Subset.rfl

theorem Hits.mono_target {A G H : Set ℝ} {P : Set (ℝ × ℝ)}
    (h : Hits A G P) (hGH : G ⊆ H) : Hits A H P :=
  h.mono Subset.rfl hGH Subset.rfl

theorem Hits.mono_parameters {A G : Set ℝ} {P Q : Set (ℝ × ℝ)}
    (h : Hits A G P) (hQP : Q ⊆ P) : Hits A G Q :=
  h.mono Subset.rfl Subset.rfl hQP

/-- The change of parameters induced by replacing `x` by `c * x + d`.
No nonzero assumption on `c` is needed for this identity. -/
theorem hits_affine_pattern_iff {A G : Set ℝ} {P : Set (ℝ × ℝ)} (c d : ℝ) :
    Hits ((fun x => c * x + d) '' A) G P ↔
      Hits A G ((fun p : ℝ × ℝ => (p.2 * d + p.1, p.2 * c)) '' P) := by
  constructor
  · intro h q hq
    obtain ⟨p, hp, rfl⟩ := hq
    obtain ⟨y, ⟨x, hx, rfl⟩, hy⟩ := h p hp
    refine ⟨x, hx, ?_⟩
    change (p.2 * c) * x + (p.2 * d + p.1) ∈ G
    convert hy using 1
    ring
  · intro h p hp
    obtain ⟨x, hx, hxG⟩ := h _ ⟨p, hp, rfl⟩
    refine ⟨c * x + d, ⟨x, hx, rfl⟩, ?_⟩
    change (p.2 * c) * x + (p.2 * d + p.1) ∈ G at hxG
    convert hxG using 1
    ring

/-- An open hitting set for a compact parameter set needs only a finite subpattern.
The proof uses the finite open subcover indexed by the points of `A`. -/
theorem finite_pattern_of_compact {A G : Set ℝ} {P : Set (ℝ × ℝ)}
    (hP : IsCompact P) (hG : IsOpen G) (h : Hits A G P) :
    ∃ F : Finset ℝ, (↑F : Set ℝ) ⊆ A ∧ Hits (↑F : Set ℝ) G P := by
  classical
  let U : A → Set (ℝ × ℝ) := fun x => {p | p.2 * (x : ℝ) + p.1 ∈ G}
  have hU : ∀ x, IsOpen (U x) := by
    intro x
    exact hG.preimage (by fun_prop)
  have hcover : P ⊆ ⋃ x : A, U x := by
    intro p hp
    obtain ⟨x, hx, hxG⟩ := h p hp
    exact mem_iUnion.mpr ⟨⟨x, hx⟩, hxG⟩
  obtain ⟨s, hs⟩ := hP.elim_finite_subcover U hU hcover
  refine ⟨s.image Subtype.val, ?_, ?_⟩
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    exact y.property
  · intro p hp
    obtain ⟨x, hx, hxG⟩ := mem_iUnion₂.mp (hs hp)
    exact ⟨x, Finset.mem_image.mpr ⟨x, hx, rfl⟩, hxG⟩

/-- The explicit positive-measure witness for a countable measurable hitting cover.
Only the total `ENNReal` measure budget is required. -/
theorem gluing_witness_Icc {A : Set ℝ} (G : ℕ → Set ℝ)
    (hG : ∀ n, MeasurableSet (G n))
    (hvol : (∑' n, volume (G n)) < 1)
    (hcover : ∀ a b : ℝ, a ≠ 0 → ∃ n x, x ∈ A ∧ a * x + b ∈ G n) :
    MeasurableSet (Icc (0 : ℝ) 1 \ ⋃ n, G n) ∧
      0 < volume (Icc (0 : ℝ) 1 \ ⋃ n, G n) ∧
      ∀ a b : ℝ, a ≠ 0 →
        ¬ (fun x => a * x + b) '' A ⊆ Icc (0 : ℝ) 1 \ ⋃ n, G n := by
  have hU : MeasurableSet (⋃ n, G n) := MeasurableSet.iUnion hG
  have hUvol : volume (⋃ n, G n) < volume (Icc (0 : ℝ) 1) := by
    calc
      volume (⋃ n, G n) ≤ ∑' n, volume (G n) := measure_iUnion_le G
      _ < 1 := hvol
      _ = volume (Icc (0 : ℝ) 1) := by simp
  refine ⟨measurableSet_Icc.diff hU,
    (tsub_pos_iff_lt.mpr hUvol).trans_le le_measure_sdiff, ?_⟩
  intro a b ha hsub
  obtain ⟨n, x, hx, hxG⟩ := hcover a b ha
  exact (hsub ⟨x, hx, rfl⟩).2 (mem_iUnion.mpr ⟨n, hxG⟩)

/-- A countable measurable hitting cover of total measure less than one suffices
for avoidability. -/
theorem avoidable_of_measurable_cover {A : Set ℝ} (G : ℕ → Set ℝ)
    (hG : ∀ n, MeasurableSet (G n))
    (hvol : (∑' n, volume (G n)) < 1)
    (hcover : ∀ a b : ℝ, a ≠ 0 → ∃ n x, x ∈ A ∧ a * x + b ∈ G n) :
    Avoidable A :=
  ⟨Icc (0 : ℝ) 1 \ ⋃ n, G n, gluing_witness_Icc G hG hvol hcover⟩

/-- Compact parameter boxes, bounded away from zero scale. -/
def parameterBox (n : ℕ) : Set (ℝ × ℝ) :=
  {p | |p.1| ≤ (n : ℝ) + 1 ∧ ((n : ℝ) + 1)⁻¹ ≤ |p.2| ∧
    |p.2| ≤ (n : ℝ) + 1}

/-- Every parameter in a box has nonzero scale. -/
theorem parameterBox_scale_ne_zero {n : ℕ} {p : ℝ × ℝ}
    (hp : p ∈ parameterBox n) : p.2 ≠ 0 := by
  have hpos : 0 < ((n : ℝ) + 1)⁻¹ := inv_pos.mpr (by positivity)
  exact abs_pos.mp (hpos.trans_le hp.2.1)

/-- The boxes are compact, including both positive and negative scales. -/
theorem isCompact_parameterBox (n : ℕ) : IsCompact (parameterBox n) := by
  have hclosed : IsClosed (parameterBox n) :=
    (isClosed_le (continuous_abs.comp continuous_fst) continuous_const).inter
      ((isClosed_le continuous_const (continuous_abs.comp continuous_snd)).inter
        (isClosed_le (continuous_abs.comp continuous_snd) continuous_const))
  apply (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hclosed
    (s := Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1) ×ˢ
      Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1))
  intro p hp
  exact ⟨abs_le.mp hp.1, abs_le.mp hp.2.2⟩

/-- Archimedean exhaustion: every translation and every nonzero scale lie in a box. -/
theorem exists_mem_parameterBox (b a : ℝ) (ha : a ≠ 0) :
    ∃ n : ℕ, (b, a) ∈ parameterBox n := by
  obtain ⟨n, hn⟩ := exists_nat_gt (max (max |b| |a|) |a|⁻¹)
  have hb : |b| < (n : ℝ) :=
    (le_max_left |b| |a|).trans_lt ((le_max_left _ _).trans_lt hn)
  have ha' : |a| < (n : ℝ) :=
    (le_max_right |b| |a|).trans_lt ((le_max_left _ _).trans_lt hn)
  have hinv : |a|⁻¹ < (n : ℝ) := (le_max_right _ _).trans_lt hn
  refine ⟨n, ?_, ?_, ?_⟩
  · change |b| ≤ (n : ℝ) + 1
    linarith
  · change ((n : ℝ) + 1)⁻¹ ≤ |a|
    exact (inv_le_comm₀ (by positivity) (abs_pos.mpr ha)).mpr (by linarith)
  · change |a| ≤ (n : ℝ) + 1
    linarith

/-- The union of the boxes is exactly the space of nonconstant affine parameters. -/
theorem iUnion_parameterBox :
    (⋃ n, parameterBox n) = {p : ℝ × ℝ | p.2 ≠ 0} := by
  ext p
  constructor
  · intro hp
    obtain ⟨n, hn⟩ := mem_iUnion.mp hp
    exact parameterBox_scale_ne_zero hn
  · intro hp
    obtain ⟨n, hn⟩ := exists_mem_parameterBox p.1 p.2 hp
    exact mem_iUnion.mpr ⟨n, hn⟩

/-- Open hitting sets on the parameter boxes have finite subpatterns. -/
theorem finite_pattern_of_parameterBox {A G : Set ℝ} (n : ℕ)
    (hG : IsOpen G) (h : Hits A G (parameterBox n)) :
    ∃ F : Finset ℝ, (↑F : Set ℝ) ⊆ A ∧ Hits (↑F : Set ℝ) G (parameterBox n) :=
  finite_pattern_of_compact (isCompact_parameterBox n) hG h

/-- It suffices to hit the `n`th parameter box with the `n`th measurable set,
provided the total measure is less than one. -/
theorem avoidable_of_hits_parameterBoxes {A : Set ℝ} (G : ℕ → Set ℝ)
    (hG : ∀ n, MeasurableSet (G n))
    (hvol : (∑' n, volume (G n)) < 1)
    (hHits : ∀ n, Hits A (G n) (parameterBox n)) : Avoidable A := by
  apply avoidable_of_measurable_cover G hG hvol
  intro a b ha
  obtain ⟨n, hn⟩ := exists_mem_parameterBox b a ha
  obtain ⟨x, hx, hxG⟩ := hHits n (b, a) hn
  exact ⟨n, x, hx, hxG⟩

/- Local-to-global small hitting sets. -/

/-- The fixed local rectangle: translation in `[-1, 1]` and scale in `[1, 2]`. -/
def localParameterBox : Set (ℝ × ℝ) :=
  Icc (-1 : ℝ) 1 ×ˢ Icc (1 : ℝ) 2

/-- Affine normalization of the target is covariant with normalization of the parameters.
This algebraic identity does not require `c ≠ 0`. -/
theorem hits_normalized_preimage_iff {A G : Set ℝ} {P : Set (ℝ × ℝ)} (c d : ℝ) :
    Hits A ((fun y => (y - d) / c) ⁻¹' G) P ↔
      Hits A G ((fun p : ℝ × ℝ => ((p.1 - d) / c, p.2 / c)) '' P) := by
  have heq (p : ℝ × ℝ) (x : ℝ) :
      (p.2 * x + p.1 - d) / c = (p.2 / c) * x + (p.1 - d) / c := by ring
  constructor
  · intro h q hq
    obtain ⟨p, hp, rfl⟩ := hq
    obtain ⟨x, hx, hxG⟩ := h p hp
    exact ⟨x, hx, by simpa only [mem_preimage, heq] using hxG⟩
  · intro h p hp
    obtain ⟨x, hx, hxG⟩ := h _ ⟨p, hp, rfl⟩
    exact ⟨x, hx, by simpa only [mem_preimage, heq] using hxG⟩

/-- Exact Lebesgue measure scaling for the inverse-normalized target.
For `c ≠ 0`, this target is the affine image `c * G + d`. -/
theorem volume_normalized_preimage (G : Set ℝ) (c d : ℝ) (hc : c ≠ 0) :
    volume ((fun y => (y - d) / c) ⁻¹' G) = ENNReal.ofReal |c| * volume G := by
  have hset : (fun y => (y - d) / c) ⁻¹' G =
      (fun y => y + (-d)) ⁻¹' ((fun z => z * c⁻¹) ⁻¹' G) := by
    ext y
    simp only [mem_preimage, sub_eq_add_neg, div_eq_mul_inv]
  rw [hset, measure_preimage_add_right,
    Real.volume_preimage_mul_right (inv_ne_zero hc), inv_inv]

/-- Arbitrarily small measurable hitting sets on the fixed local rectangle give
arbitrarily small measurable hitting sets on any compact set of nonzero parameters.
A finite open subcover chooses the affine normalizations, and a weighted measure
budget pays for all their dilations, including negative dilations. -/
theorem small_hits_of_compact_of_local {A : Set ℝ}
    (hlocal : ∀ ε : ℝ, 0 < ε → ∃ G : Set ℝ,
      MeasurableSet G ∧ volume G < ENNReal.ofReal ε ∧ Hits A G localParameterBox)
    {P : Set (ℝ × ℝ)} (hP : IsCompact P)
    (hscale : ∀ p ∈ P, p.2 ≠ 0) (ε : ℝ≥0∞) (hε : ε ≠ 0) :
    ∃ G : Set ℝ, MeasurableSet G ∧ volume G < ε ∧ Hits A G P := by
  classical
  let c : P → ℝ := fun p => p.val.2 / (3 / 2)
  have hc : ∀ p, c p ≠ 0 := fun p => div_ne_zero (hscale p p.property) (by norm_num)
  let U : P → Set (ℝ × ℝ) := fun p =>
    (fun q => ((q.1 - p.val.1) / c p, q.2 / c p)) ⁻¹'
      (Ioo (-1 : ℝ) 1 ×ˢ Ioo (1 : ℝ) 2)
  have hU : ∀ p, IsOpen (U p) := by
    intro p
    exact (isOpen_Ioo.prod isOpen_Ioo).preimage (by fun_prop)
  have hcover : P ⊆ ⋃ p : P, U p := by
    intro p hp
    refine mem_iUnion.mpr ⟨⟨p, hp⟩, ?_⟩
    have hratio : p.2 / c ⟨p, hp⟩ = 3 / 2 := by
      dsimp [c]
      field_simp [hscale p hp]
    change (p.1 - p.1) / c ⟨p, hp⟩ ∈ Ioo (-1 : ℝ) 1 ∧
      p.2 / c ⟨p, hp⟩ ∈ Ioo (1 : ℝ) 2
    rw [hratio]
    norm_num
  obtain ⟨s, hs⟩ := hP.elim_finite_subcover U hU hcover
  obtain ⟨δ, hδ, hsum⟩ := ENNReal.exists_pos_tsum_mul_lt_of_countable hε
    (fun i : s => ENNReal.ofReal |c i.val|) (fun _ => ENNReal.ofReal_ne_top)
  have hsmall (i : s) := hlocal (δ i) (by exact_mod_cast hδ i)
  choose H hH hHvol hHhits using hsmall
  let V : s → Set ℝ := fun i => (fun y => (y - i.val.val.1) / c i.val) ⁻¹' H i
  have hV (i : s) : MeasurableSet (V i) := (hH i).preimage (by fun_prop)
  have hVvol (i : s) : volume (V i) ≤ ENNReal.ofReal |c i.val| * δ i := by
    dsimp only [V]
    rw [volume_normalized_preimage (H i) (c i.val) i.val.val.1 (hc i.val)]
    exact mul_le_mul_right (by simpa using (hHvol i).le) _
  refine ⟨⋃ i, V i, MeasurableSet.iUnion hV,
    ((measure_iUnion_le V).trans (ENNReal.tsum_le_tsum hVvol)).trans_lt hsum, ?_⟩
  intro p hp
  obtain ⟨q, hqs, hpU⟩ := mem_iUnion₂.mp (hs hp)
  let i : s := ⟨q, hqs⟩
  have hnormalized : ((p.1 - q.val.1) / c q, p.2 / c q) ∈ localParameterBox :=
    ⟨⟨hpU.1.1.le, hpU.1.2.le⟩, ⟨hpU.2.1.le, hpU.2.2.le⟩⟩
  obtain ⟨x, hx, hxH⟩ := hHhits i _ hnormalized
  refine ⟨x, hx, mem_iUnion.mpr ⟨i, ?_⟩⟩
  change (p.2 * x + p.1 - q.val.1) / c q ∈ H i
  have heq : (p.2 * x + p.1 - q.val.1) / c q =
      (p.2 / c q) * x + (p.1 - q.val.1) / c q := by ring
  rw [heq]
  exact hxH

/-- Arbitrarily small measurable hitting sets for each box suffice for avoidability.
The positive summable budgets are supplied by a general countable-budget lemma,
not by an assumption on a particular sequence of powers. -/
theorem avoidable_of_small_hits_parameterBoxes {A : Set ℝ}
    (hsmall : ∀ n : ℕ, ∀ ε : ℝ≥0∞, ε ≠ 0 → ∃ G : Set ℝ,
      MeasurableSet G ∧ volume G < ε ∧ Hits A G (parameterBox n)) : Avoidable A := by
  obtain ⟨δ, hδ, hsum⟩ := ENNReal.exists_pos_sum_of_countable'
    (one_ne_zero : (1 : ℝ≥0∞) ≠ 0) ℕ
  choose G hG hGvol hGhits using fun n => hsmall n (δ n) (hδ n).ne'
  exact avoidable_of_hits_parameterBoxes G hG
    ((ENNReal.tsum_le_tsum fun n => (hGvol n).le).trans_lt hsum) hGhits

/-- Local-to-global criterion: arbitrarily small measurable hitting sets on
`[-1, 1] × [1, 2]` suffice to avoid all nonconstant affine copies of `A`.
Compact affine normalization and the Archimedean parameter-box exhaustion account
for every translation, every positive scale, and every negative scale. -/
theorem avoidable_of_small_hits_local {A : Set ℝ}
    (hlocal : ∀ ε : ℝ, 0 < ε → ∃ G : Set ℝ,
      MeasurableSet G ∧ volume G < ENNReal.ofReal ε ∧ Hits A G localParameterBox) :
    Avoidable A := by
  apply avoidable_of_small_hits_parameterBoxes
  intro n ε hε
  exact small_hits_of_compact_of_local hlocal (isCompact_parameterBox n)
    (fun _ hp => parameterBox_scale_ne_zero hp) ε hε

end Erdos120Covering
