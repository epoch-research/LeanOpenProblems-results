import Submission.Proof.BoundaryCriterionDepFanoWeakPairDepExtractionDepLatinRepairAveraging

/-!
# Quantitative normalization of a partial Latin square

The output contains only left permutations and coordinate relabelings. In
particular neither right bijectivity nor a completed Latin square is an input
or a conclusion of this normalization.
-/
noncomputable section
namespace LatinRepair
open LatinRepairCore
attribute [local instance] Classical.propDecidable
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
variable {X : Type*} [Fintype X] [Nonempty X]

/-- Pair-commutativity budget after choosing an original base column. -/
def latinGamma (eps delta : ℝ) : ℝ :=
  (3 * delta + 16 * eps) / (1 - delta - 5 * eps)

/-- Upstream output, before any group repair. The relabelings preserve every
original entry, and the weights are exactly its original row-hole fractions. -/
structure Normalization (L : PartialLatin X) (eps delta : ℝ) where
  rowLabel : Equiv.Perm X
  symbolLabel : Equiv.Perm X
  T : X → Equiv.Perm X
  e : X
  w : X → ℝ
  agrees : ∀ r c, L.dom r c → T (rowLabel r) c = symbolLabel (L.val r c)
  weight_eq : ∀ r, w (rowLabel r) = L.rowHole r
  weight_nonneg : ∀ x, 0 ≤ w x
  weight_le_one : ∀ x, w x ≤ 1
  identity_row : T e = 1
  identity_weight : w e ≤ delta + 5 * eps
  separation : ∀ x y, x ≠ y → 1 - w x - w y ≤ ham (T x) (T y)
  mean_weight : avg w ≤ eps
  comm_pairs : commMass T ≤ latinGamma eps delta
  comm_rows : commMean T ≤ 3 * delta + 14 * eps
  mean_square : avg (fun x => ham (T x * T x) 1) ≤ delta + 5 * eps

namespace Normalization
variable {L : PartialLatin X} {eps delta : ℝ} (N : Normalization L eps delta)

/-- Associativity follows only from the three-comparison argument and the two
commutation bounds, not from any right-translation hypothesis. -/
theorem mean_assoc : avg (fun x => defect N.T (N.T x)) ≤ latinEta eps delta := by
  have h := mean_assoc_le N.T
  have hp := N.comm_pairs
  have hr := N.comm_rows
  have heq : 2 * latinGamma eps delta + (3 * delta + 14 * eps) = latinEta eps delta := by
    unfold latinGamma latinEta
    ring
  rw [← heq]
  linarith

end Normalization

namespace PartialLatin
variable (L : PartialLatin X)

/-- Complete row-completion, averaging, and normalization theorem. Its smallness
requirement is merely the positive denominator `delta + 5 eps < 1`. -/
theorem normalization_exists {eps delta : ℝ} (heps : 0 ≤ eps) (hdelta : 0 ≤ delta)
    (hH : (L.H : ℝ) ≤ eps * (Fintype.card X : ℝ) ^ 2)
    (hB : (L.B : ℝ) ≤ delta * (Fintype.card X : ℝ) ^ 3)
    (ht : delta + 5 * eps < 1) : Nonempty (Normalization L eps delta) := by
  obtain ⟨C⟩ := L.rowCompletion_exists
  obtain ⟨r₀, hbase⟩ := C.exists_baseRow hH hB
  have hsq := C.base_square_le hbase
  have hw₀ := C.base_weight_le hbase
  have hcomm := C.commMean_relative_le hH hB hbase
  have hkappa : 0 ≤ 3 * delta + 14 * eps := by positivity
  obtain ⟨z, hz, hcolumn⟩ := C.exists_baseColumn r₀ heps hkappa ht (L.holeMass_le hH) hw₀ hcomm
  obtain ⟨α, hα⟩ := C.exists_rowLabel r₀ z
  have hα₀ : α r₀ = z := by simpa only [C.relative_self, Equiv.Perm.one_apply] using hα r₀ hz
  have hαz : α.symm z = r₀ := by rw [← hα₀, Equiv.symm_apply_apply]
  let T : X → Equiv.Perm X := fun x => C.relative r₀ (α.symm x)
  let w : X → ℝ := fun x => L.rowHole (α.symm x)
  have hgamma : (3 * delta + 14 * eps + 2 * eps) / (1 - (delta + 5 * eps)) =
      latinGamma eps delta := by
    unfold latinGamma
    congr 1 <;> ring
  rw [hgamma] at hcolumn
  refine ⟨{
    rowLabel := α
    symbolLabel := (C.π r₀)⁻¹
    T := T
    e := z
    w := w
    agrees := ?_
    weight_eq := ?_
    weight_nonneg := ?_
    weight_le_one := ?_
    identity_row := ?_
    identity_weight := ?_
    separation := ?_
    mean_weight := ?_
    comm_pairs := ?_
    comm_rows := ?_
    mean_square := ?_
  }⟩
  · intro r c hrc
    simp only [T, Equiv.symm_apply_apply, RowCompletion.relative, Equiv.Perm.mul_apply,
      C.agrees r c hrc]
  · intro r
    simp only [w, Equiv.symm_apply_apply]
  · intro x
    exact L.rowHole_nonneg (α.symm x)
  · intro x
    exact L.rowHole_le_one (α.symm x)
  · simp only [T, hαz, C.relative_self]
  · simpa only [w, hαz] using hw₀
  · intro x y hxy
    have hh := C.weighted_separation (α.symm x) (α.symm y) (α.symm.injective.ne hxy)
    simpa only [T, w, RowCompletion.relative, ham_mul_left] using hh
  · change avg (fun x => L.rowHole (α.symm x)) ≤ eps
    rw [avg_perm, L.mean_rowHole]
    exact L.holeMass_le hH
  · exact (commMass_relabel_le (C.relative r₀) α z (fun r => L.dom r z) hα).trans hcolumn
  · change commMean (fun x => C.relative r₀ (α.symm x)) ≤ _
    rw [commMean_reindex]
    exact hcomm
  · change avg (fun x => ham (C.relative r₀ (α.symm x) * C.relative r₀ (α.symm x)) 1) ≤ _
    rw [avg_perm α.symm (fun r => ham (C.relative r₀ r * C.relative r₀ r) 1)]
    exact hsq

end PartialLatin
end LatinRepair
