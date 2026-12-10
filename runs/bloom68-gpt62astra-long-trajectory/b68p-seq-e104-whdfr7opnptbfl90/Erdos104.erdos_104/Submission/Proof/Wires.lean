import Submission.Proof.Square
import Submission.Proof.Ranks

/-! # Finite indexing of the sweep wires

Index the cap and dummy labels used by `Square.sum_sweep_ties_le`, not their
height functions: even wires of equal height keep separate indices.
-/

namespace Audit104.Wires

open scoped EuclideanGeometry Classical
open Finset Arcs

private def labels (P : Finset ℝ²) : Finset ((ℝ² × Bool) ⊕ Fin P.card) :=
  (P ×ˢ univ).disjSum univ

private noncomputable def labelIndex (P : Finset ℝ²) : labels P ≃ Fin (3 * P.card) :=
  Finset.equivFinOfCardEq (by simp [labels]; omega)

private noncomputable def labelWire (P : Finset ℝ²) (lo : ℝ) : (ℝ² × Bool) ⊕ Fin P.card → Wire :=
  Sum.elim Square.capWire (fun j ↦ .hor (Ranks.gridLevel lo (lo + 1) P.card j.val))

/-- Two flat-extended circle caps per input point and one dummy per grid index. -/
noncomputable def wire (P : Finset ℝ²) (lo : ℝ) : Fin (3 * P.card) → Wire :=
  fun i ↦ labelWire P lo ((labelIndex P).symm i).val

/-- The pin supporting a cap, or zero for a horizontal dummy. -/
noncomputable def pin (P : Finset ℝ²) : Fin (3 * P.card) → ℝ² :=
  fun i ↦ Sum.elim Prod.fst (fun _ ↦ 0) ((labelIndex P).symm i).val

private theorem exists_cap {h p : ℝ²} (hd : dist h p = 1) :
    ∃ up : Bool, (Wire.cap p up).val (h 0) = h 1 := by
  have he := (Square.dist_eq_one_iff h p).mp hd
  have hy : 1 - (h 0 - p 0) ^ 2 = (h 1 - p 1) ^ 2 := by linarith only [he]
  rcases le_total (p 1) (h 1) with hle | hle
  · refine ⟨true, ?_⟩
    simp [Wire.val, arcY, hy, Real.sqrt_sq_eq_abs, abs_of_nonneg (sub_nonneg.mpr hle)]
  · refine ⟨false, ?_⟩
    simp [Wire.val, arcY, hy, Real.sqrt_sq_eq_abs, abs_of_nonpos (sub_nonpos.mpr hle)]

theorem cover_pin {P : Finset ℝ²} (lo : ℝ) {h p : ℝ²} (hp : p ∈ Square.pins P h) :
    ∃ i : Fin (3 * P.card), pin P i = p ∧ (wire P lo i).val (h 0) = h 1 := by
  obtain ⟨hpP, hd⟩ := Square.mem_pins.mp hp
  obtain ⟨up, he⟩ := exists_cap hd
  let a : labels P := ⟨Sum.inl (p, up), by simp [labels, hpP]⟩
  refine ⟨labelIndex P a, ?_, ?_⟩
  · simp [pin, a]
  · simpa [wire, labelWire, Square.capWire, a] using he

theorem dummy {P : Finset ℝ²} (lo : ℝ) (j : Fin P.card) :
    ∃ i : Fin (3 * P.card), wire P lo i = .hor (Ranks.gridLevel lo (lo + 1) P.card j.val) := by
  let a : labels P := ⟨Sum.inr j, by simp [labels]⟩
  exact ⟨labelIndex P a, by simp [wire, labelWire, a]⟩

/-- Transport the tie filter along the index equivalence, preserving multiplicities. -/
private theorem card_ties (P : Finset ℝ²) (lo : ℝ) (h : ℝ²) :
    (univ.filter fun i ↦ (wire P lo i).val (h 0) = h 1).card =
      (Square.ties (labels P) (labelWire P lo) h).card := by
  calc
    _ = ((labels P).attach.filter fun a ↦ (labelWire P lo a.val).val (h 0) = h 1).card := by
      apply card_equiv (labelIndex P).symm
      intro i
      rw [mem_filter_univ, mem_filter, and_iff_right (mem_attach _ _), wire]
    _ = _ := by
      rw [filter_attach (fun a ↦ (labelWire P lo a).val (h 0) = h 1)]
      simp [Square.ties]

theorem sum_ties {P H : Finset ℝ²} (hr : Square.RichCenters P H) (lo : ℝ) :
    ∑ h ∈ H, ((Finset.univ : Finset (Fin (3 * P.card))).filter fun i ↦
      (wire P lo i).val (h 0) = h 1).card ≤ 10 * P.card ^ 2 := by
  calc
    _ = ∑ h ∈ H, (Square.ties (labels P) (labelWire P lo) h).card :=
      sum_congr rfl fun h _ ↦ card_ties P lo h
    _ ≤ 8 * P.card ^ 2 + 2 * P.card * (univ : Finset (Fin P.card)).card :=
      Square.sum_sweep_ties_le hr univ fun j : Fin P.card ↦ Ranks.gridLevel lo (lo + 1) P.card j.val
    _ = 10 * P.card ^ 2 := by rw [card_univ, Fintype.card_fin]; ring

end Audit104.Wires
