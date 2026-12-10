import Submission.E101.Geometry.RestartHarvest
import Submission.E101.Geometry.Shield

/-! # From one paid crop to a window in physical mesh units -/
namespace E101.Restart
noncomputable section
open Finset RankTree RankHarvest
open RankLocal (Chart)
open scoped Classical

variable {W R : Type*} [Fintype W] {D : FourDiagram W R} {A Z : Finset R} {gap : ℝ}

/-- All slots, including the unused-in-the-chart fourth role, are retained.
Translate both physical coordinates by `-o`, then multiply by `m`. -/
abbrev frame (D : FourDiagram W R) (Z : Finset R) (o : ℝ × ℝ) (m : ℝ) (hm : 0 < m) :=
  (D.rankCrop Z).recenterScale o m hm

/-- Exactly the input intervals, not new bins obtained after scaling. -/
def framePorts (P : Ports D A gap) (sub : Z ⊆ A) (o : ℝ × ℝ) {m : ℝ} (hm : 0 < m) :
    Ports (frame D Z o m hm) univ gap where
  lo := P.lo
  hi := P.hi
  bounds := P.bounds
  gaps := P.gaps
  hits r _ j := P.hits r.val (sub r.property) j

/-- In particular no speed bound on the full source alphabet is needed. -/
theorem witness_speed (P : Ports D A gap) (sub : Z ⊆ A) (w : D.witnessWires Z) : |D.vel w.val| ≤ 1 := by
  obtain ⟨r, hr, j, hj⟩ := FourDiagram.mem_witnessWires.mp w.property
  rw [← hj]
  have hit := P.hits r (sub hr) j
  exact abs_le.mpr ⟨(P.bounds j).1.trans hit.1, hit.2.trans (P.bounds j).2.2⟩

/-- Physical length of one unit after the change of frame, measured in the
old drawing. The new side is `L = Q.side`, **not** the old arity. -/
def meshUnit (G : Chart) (Q : Node) := diam G Q / Q.side

theorem meshUnit_pos {G : Chart} {Q : Node} (hd : 0 < diam G Q) : 0 < meshUnit G Q :=
  div_pos hd (Nat.cast_pos.mpr Q.side_pos)

/-- `f` is the now fixed exponent of a bottom leaf. Dividing the harvested
count by `2^(2*f)` is essential for a density in units of `L²`. -/
def meshBounds (f : ℕ) (ρ : Rates) (U : ℝ) (hc : 0 < ρ.c) (hf : 0 < ρ.f) : Shield.Bounds where
  side := 1
  speed := 1
  spacing := 1
  wires := 64*U
  density := density ρ 1 / ((2:ℝ)^f)^2
  side_nonneg := zero_le_one
  speed_nonneg := zero_le_one
  spacing_pos := zero_lt_one
  density_pos := div_pos (density_pos hc hf zero_le_one) (by positivity)

/-- Make the visible window for shielding on its *actual* alphabet. The
spacing supplied by the patch in these units is at least `2^f ≥ 1`. -/
theorem visible_of_patch {f : ℕ} {ρ : Rates} {G : Chart} {Q : Node} {U : ℝ}
    (P : Ports D A gap) (sub : Z ⊆ A) (patch : Patch f G Q ρ 1 D.pos Z)
    (paid : ((D.witnessWires Z).card : ℝ) ≤ 64*U*Q.side) (hc : 0 < ρ.c) (hf : 0 < ρ.f) :
    ∃ o, (frame D Z o (meshUnit G Q)⁻¹ (inv_pos.mpr (meshUnit_pos patch.diam_pos))).VisibleWindow
      (meshBounds f ρ U hc hf) univ 0 Q.side := by
  let L : ℝ := Q.side
  let u := meshUnit G Q
  have hL : 0 < L := Nat.cast_pos.mpr Q.side_pos
  have hu : 0 < u := meshUnit_pos patch.diam_pos
  have boxScale : u*(L/2) = diam G Q/2 := by
    change (diam G Q/L)*(L/2) = _; rw [← mul_div_assoc, div_mul_cancel₀ _ hL.ne']
  have sepScale : u*1 ≤ 1 * scale f G Q := by
    rw [mul_one, one_mul]; change diam G Q / L ≤ ((2:ℝ)^f/L) * diam G Q
    calc
      _ = (1/L)*diam G Q := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)) hL.le) patch.diam_pos.le
  obtain ⟨o, disk⟩ := patch.disk
  have box : ∀ p ∈ (univ : Finset Z), (D.rankCrop Z).pos p ∈ Metric.closedBall o (u*(L/2)) :=
    fun p _ => boxScale ▸ disk p p.property
  have sep : ((univ : Finset Z) : Set Z).Pairwise fun p q => u*1 ≤ dist ((D.rankCrop Z).pos p) ((D.rankCrop Z).pos q) :=
    fun p _ q _ ne => sepScale.trans (patch.separated p.property q.property (fun he => ne (Subtype.ext he)))
  obtain ⟨box', sep'⟩ := (D.rankCrop Z).normalize_window univ o hu box sep
  refine ⟨o, by exact_mod_cast Q.side_pos, ?_, sep', witness_speed P sub, ?_, ?_⟩
  · simpa only [meshBounds, one_mul] using box'
  · simpa only [Fintype.card_coe, meshBounds] using paid
  · rw [card_univ, Fintype.card_coe]
    change density ρ 1 / ((2:ℝ)^f)^2 * L^2 ≤ _
    calc
      _ = density ρ 1 * (L/(2:ℝ)^f)^2 := by rw [div_pow]; ring
      _ ≤ _ := patch.count

end
end E101.Restart
