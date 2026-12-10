import Submission.E101.Geometry.ShieldPacking

/-!
# Changing physical units without changing the names or the speeds

A common translation and positive homothety, including the induced change
of *all* intercepts. No assumption about the old or new time span is needed.
-/
namespace E101.FourDiagram
noncomputable section
open Finset
variable {W R : Type*} [Fintype W] (D : FourDiagram W R)

/-- Translate `o` to zero and multiply both physical coordinates by `m`. -/
def recenterScale (o : ℝ × ℝ) (m : ℝ) (hm : 0 < m) : FourDiagram W R where
  vel := D.vel
  off i := m * (D.vel i * o.1 + D.off i - o.2)
  pos p := m • (D.pos p - o)
  slot := D.slot
  pos_inj := (smul_right_injective (ℝ × ℝ) hm.ne').comp (sub_left_injective.comp D.pos_inj)
  vel_inj := D.vel_inj
  on_wire p j := by
    change D.vel _ * (m*((D.pos p).1-o.1)) + _ = m*((D.pos p).2-o.2)
    linear_combination m * D.on_wire p j
  cap t y := by
    apply le_trans _ (D.cap (t/m + o.1) (y/m + o.2))
    apply card_le_card
    intro i hi
    obtain ⟨hu, hit⟩ := mem_filter.mp hi
    refine mem_filter.mpr ⟨hu, ?_⟩
    field_simp [hm.ne']; linear_combination hit

@[simp] theorem recenterScale_residual (o : ℝ × ℝ) {m : ℝ} (hm : 0 < m) (p : R) (i : W) :
    (D.recenterScale o m hm).residual p i = m * D.residual p i := by
  change m*((D.pos p).2-o.2) - D.vel i * (m*((D.pos p).1-o.1)) - _ = _
  dsimp [recenterScale, residual]; ring

@[simp] theorem recenterScale_dist (o : ℝ × ℝ) {m : ℝ} (hm : 0 < m) (p q : R) :
    dist ((D.recenterScale o m hm).pos p) ((D.recenterScale o m hm).pos q) = m * dist (D.pos p) (D.pos q) := by
  change dist (m • (D.pos p - o)) (m • (D.pos q - o)) = _
  rw [dist_smul₀, Real.norm_of_nonneg hm.le, dist_sub_right]

/-- In units of `u`, a square of half-side `u*r` becomes a square of
half-side `r` about zero, and spacing `u*κ` becomes spacing `κ`. In
particular `r = C*L/2` gives a crop of diameter at most `C*L`. -/
theorem normalize_window (A : Finset R) (o : ℝ × ℝ) {u r κ : ℝ} (hu : 0 < u)
    (box : ∀ p ∈ A, D.pos p ∈ Metric.closedBall o (u*r))
    (sep : (A : Set R).Pairwise fun p q => u*κ ≤ dist (D.pos p) (D.pos q)) :
    let D' := D.recenterScale o u⁻¹ (inv_pos.mpr hu)
    (∀ p ∈ A, D'.pos p ∈ Metric.closedBall 0 r) ∧
      (A : Set R).Pairwise (fun p q => κ ≤ dist (D'.pos p) (D'.pos q)) := by
  constructor
  · intro p hp
    change u⁻¹ • (D.pos p - o) ∈ Metric.closedBall 0 r
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu.le), inv_mul_le_iff₀ hu, ← dist_eq_norm]
    exact box p hp
  · intro p hp q hq ne
    rw [recenterScale_dist, le_inv_mul_iff₀ hu]
    exact sep hp hq ne

end
end E101.FourDiagram
