import Submission.R970.CellProfile4MarkedInputs
import Submission.R970.SlabDefs12

/-! Physical last-axis adapter for the original f326 log dyad. The dictionary
constructor is a parameter only to keep the producer-side import small. -/

namespace MarkedBox12.Shape

/-- Index of the physical `r` cell: after all `s` short cells, before either guard. -/
abbrev rowKey15 {s : ℕ} {η lo hi : ℝ} {a j c : List ℕ} (sh : Shape s η lo hi a j c) : ℕ :=
  j[s]'(by rw [sh.size]; omega)

end MarkedBox12.Shape

namespace Erdos970.MeshDict15
open MarkedBox12 Forced12 Filter Real

abbrev Maker15 := ℝ → Finset ℕ → (ℕ → ℤ) → ℝ → Finset ℚ

/-- Contract proved by `eventually_dict`; the threshold precedes the cells and the labels. -/
abbrev Source15 (mk : Maker15) (Cg C : ℝ) : Prop :=
  ∀ᶠ H : ℝ in atTop, ∀ (cell : ℕ → Finset ℕ) (phase : ℕ → ℤ),
    (∀ j p, p ∈ cell j → p.Prime) → ∃ D : Finset ℚ,
      (D.card : ℝ) ≤ (log H)^(Cg+4*C+6) ∧
      (∀ b ∈ D, (b.num.natAbs : ℝ) ≤ H^3 ∧ (b.den : ℝ) ≤ H^3) ∧
      ∀ {j : ℕ} {Y rho : ℝ}, (log H)^(3/100 : ℝ) ≤ Y → Y ≤ (log H)^(8/100 : ℝ) →
        47/100*Y ≤ (j : ℝ)*(log H)^(-Cg) → (j : ℝ)*(log H)^(-Cg) ≤ 51/100*Y →
        exp ((87/100)*((j : ℝ)*(log H)^(-Cg))) ≤ ((cell j).card : ℝ) → (log H)^(-C) ≤ rho →
        mk (H^3) (cell j) phase (rho^2/8) ⊆ D

/-- One `D` even before `s`, `Q`, the configuration and the shape are chosen. -/
abbrev Slab15 (mk : Maker15) (Cg C : ℝ) : Prop :=
  ∀ᶠ H : ℕ in atTop, ∀ phase : ℕ → ℤ, ∃ D : Finset ℚ,
    (D.card : ℝ) ≤ (log H)^(Cg+4*C+6) ∧
    (∀ b ∈ D, (b.num.natAbs : ℝ) ≤ (H : ℝ)^3 ∧ (b.den : ℝ) ≤ (H : ℝ)^3) ∧
    ∀ {s : ℕ} {Q : ℝ} {B : Config}, Slab12.Dims B s H Cg Q →
    ∀ {a j c : List ℕ} (sh : Shape B.s B.η B.lo B.hi a j c) {rho : ℝ}, (log H)^(-C) ≤ rho →
      mk ((H : ℝ)^3) (cell B.η sh.rowKey15) phase (rho^2/8) ⊆ D

/-- Exact f574 hull and Good at the SAME last key and the SAME witness Y. -/
theorem rowInputs12 {s H : ℕ} {Cg Q : ℝ} {B : Config} (dim : Slab12.Dims B s H Cg Q)
    (hL : 1 ≤ log (H : ℝ)) {a j c : List ℕ} (sh : Shape B.s B.η B.lo B.hi a j c) :
    let k := sh.rowKey15
    ∃ Y : ℝ, (log H)^(3/100 : ℝ) ≤ Y ∧ Y ≤ (log H)^(8/100 : ℝ) ∧
      47/100*Y ≤ (k : ℝ)*(log H)^(-Cg) ∧ (k : ℝ)*(log H)^(-Cg) ≤ 51/100*Y ∧
      exp ((87/100)*((k : ℝ)*(log H)^(-Cg))) ≤ ((cell ((log H)^(-Cg)) k).card : ℝ) := by
  let k := sh.rowKey15
  obtain ⟨Y,hl,hu,_,good,_,row⟩ := sh.profileHulls4 B.hη
  have hg : Good B.η k := good B.s (by rw [sh.size]; omega)
  have hb : 47/100*Y ≤ left B.η k := row.1
  have ht : left B.η k ≤ 51/100*Y := (le_add_of_nonneg_right B.hη.le).trans row.2
  rw [dim.lower] at hl
  rw [dim.upper] at hu
  refine ⟨Y, (rpow_le_rpow_of_exponent_le hL (by norm_num : (3:ℝ)/100 ≤ 4/100)).trans hl,
    hu.trans (rpow_le_rpow_of_exponent_le hL (by norm_num : (7:ℝ)/100 ≤ 8/100)), ?_, ?_, ?_⟩
  · simpa only [left, dim.mesh_eq, mesh] using hb
  · simpa only [left, dim.mesh_eq, mesh] using ht
  · simpa only [Good, left, dim.mesh_eq, mesh] using hg

/-- Transport the literal real-height source to all physical f326 shapes at once. -/
theorem slab_of_source15 (mk : Maker15) (Cg C : ℝ) (src : Source15 mk Cg C) :
    Slab15 mk Cg C := by
  have hlim : Tendsto (fun H : ℕ => log (H : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [src.natCast_atTop, hlim.eventually_ge_atTop 1] with H useD hL phase
  let η := (log (H : ℝ))^(-Cg)
  have hη : 0 < η := rpow_pos_of_pos (zero_lt_one.trans_le hL) _
  obtain ⟨D, hc, hh, inc⟩ := useD (cell η) phase (fun _ _ hp => ((mem_cell hη).mp hp).1)
  refine ⟨D, hc, hh, ?_⟩
  intro s Q B dim a j c sh rho hrho
  obtain ⟨Y, hyl, hyu, hl, hu, hg⟩ := rowInputs12 dim hL sh
  have step := inc (j := sh.rowKey15) (Y := Y) (rho := rho) hyl hyu hl hu hg hrho
  have he : B.η = η := dim.mesh_eq
  simpa only [he] using step

end Erdos970.MeshDict15
