import Submission.E101.Geometry.ShieldRescale
import Submission.E101.Geometry.ShieldThinning

/-!
# A shielded finite crop of actual fourfolds

`FourDiagram.exists_shielded_crop` starts in physical mesh units. In a
square of side `C*L`, use the per-wire strip count, discard high-load rows,
and choose **one** live wire mask. Keep its successful rows and delete
unused wires. For any fixed positive vertical clearance `η` the loss is
`2^(M+1)` with `M` depending only on the input constants and `η`, not on
`L`, the chart origin, or either name type. No finiteness of the ambient
row type is required.
-/
namespace E101
noncomputable section
open Finset
open scoped Classical

namespace Shield
/-- Fixed constants only; the size `L`, square center, and diagram are not parameters of the loss. -/
structure Bounds where
  side : ℝ       -- C: square side at most C*L
  speed : ℝ      -- V: absolute speed bound
  spacing : ℝ    -- κ: sup-metric spacing
  wires : ℝ      -- B: wire count at most B*L
  density : ℝ    -- a: row count at least a*L²
  side_nonneg : 0 ≤ side
  speed_nonneg : 0 ≤ speed
  spacing_pos : 0 < spacing
  density_pos : 0 < density

namespace Bounds
variable (P : Bounds)

def listBound (η : ℝ) := cutoff P.density P.wires (stripCoeff P.side P.speed P.spacing η)
def loss (η : ℝ) : ℕ := 2^(P.listBound η + 1)
def keptDensity (η : ℝ) := P.density / P.loss η

theorem loss_pos (η : ℝ) : 0 < P.loss η := by unfold loss; positivity

theorem keptDensity_pos (η : ℝ) : 0 < P.keptDensity η :=
  div_pos P.density_pos (Nat.cast_pos.mpr (P.loss_pos η))

/-- In the cropped diagram only the lower density coefficient is weakened. -/
def thinned (η : ℝ) : Bounds := { P with density := P.keptDensity η, density_pos := P.keptDensity_pos η }

end Bounds
end Shield

namespace FourDiagram
variable {W R : Type*} [Fintype W] (D : FourDiagram W R)

/-- The physical and counting hypotheses before thinning, on the same `A`. -/
structure VisibleWindow (P : Shield.Bounds) (A : Finset R) (o : ℝ × ℝ) (L : ℝ) : Prop where
  one_le : 1 ≤ L
  box : ∀ p ∈ A, D.pos p ∈ Metric.closedBall o (P.side*L/2)
  separated : (A : Set R).Pairwise fun p q => P.spacing ≤ dist (D.pos p) (D.pos q)
  speed : ∀ i, |D.vel i| ≤ P.speed
  wires : (Fintype.card W : ℝ) ≤ P.wires*L
  rows : P.density*L^2 ≤ A.card

/-- The final alphabet consists of actual witnesses. Every other live name is
*strictly* outside the closed vertical strip at each selected row. -/
structure Shielded (η : ℝ) (b : Finset W) (s : Finset R) : Prop where
  live : ∀ p ∈ s, ∀ j, D.slot p j ∈ b
  used : ∀ i ∈ b, ∃ p ∈ s, ∃ j, D.slot p j = i
  guard : ∀ p ∈ s, ∀ i ∈ b, (∀ j, D.slot p j ≠ i) → η < |D.residual p i|

variable {D} {A s : Finset R} {b : Finset W} {o : ℝ × ℝ} {L η : ℝ} {P : Shield.Bounds}

namespace Shielded
variable (h : D.Shielded η b s)
include h

/-- Positions and ordered slot embeddings are restrictions of the source;
`on_wire`, `pos_inj`, `vel_inj` and the full four-cap are retained. -/
def diagram : FourDiagram b s := D.crop b s h.live

/-- The shield on the actual cropped diagram, tested only against its own names. -/
theorem diagram_guard (p : s) (i : b) (other : ∀ j, h.diagram.slot p j ≠ i) :
    η < |h.diagram.residual p i| :=
  h.guard p p.property i i.property (fun j e => other j (Subtype.ext e))

/-- Exactly the four distinct original slots, even for the *closed* strip. -/
theorem diagram_nearNames (hη : 0 ≤ η) (p : s) :
    h.diagram.nearNames η p = univ.map (h.diagram.slot p) := by
  ext i
  constructor
  · intro hi
    by_contra hn
    exact (not_lt_of_ge (h.diagram.mem_nearNames.mp hi))
      (h.diagram_guard p i fun j e => hn (mem_map.mpr ⟨j, mem_univ _, e⟩))
  · intro hi
    obtain ⟨j, _, rfl⟩ := mem_map.mp hi
    simpa only [mem_nearNames, residual_slot, abs_zero] using hη

/-- Thus the lower bound on row count also bounds the square of the *new* arity from below. -/
theorem rows_le_pairs : s.card ≤ b.card^2 := by
  simpa [pow_two] using Fintype.card_le_of_injective _ (h.diagram.pair_inj 0 1 (by decide))

/-- A quadratic row lower bound gives a linear lower bound on the retained alphabet. -/
theorem arity_lower {c : ℝ} (hc : 0 ≤ c) (hL : 0 ≤ L) (rows : c*L^2 ≤ s.card) :
    Real.sqrt c * L ≤ b.card := calc
  _ = Real.sqrt (c*L^2) := by rw [Real.sqrt_mul hc, Real.sqrt_sq hL]
  _ ≤ Real.sqrt ((b.card : ℝ)^2) := Real.sqrt_le_sqrt (rows.trans (by exact_mod_cast h.rows_le_pairs))
  _ = _ := Real.sqrt_sq (Nat.cast_nonneg _)

/-- Read the physical and population bounds on the new diagram's own types;
no new choice of site, square, or velocity frame. -/
theorem visibleWindow (H : D.VisibleWindow P A o L) (sub : s ⊆ A)
    (count : P.keptDensity η * L^2 ≤ s.card) : h.diagram.VisibleWindow (P.thinned η) univ o L := by
  refine ⟨H.one_le, fun p _ => H.box p (sub p.property), ?_, fun i => H.speed i, ?_, ?_⟩
  · intro p _ q _ ne
    exact H.separated (sub p.property) (sub q.property) (fun e => ne (Subtype.ext e))
  · simpa [Shield.Bounds.thinned] using (Nat.cast_le.mpr b.card_le_univ).trans H.wires
  · simpa [Shield.Bounds.thinned] using count

/-- A geometric consequence if desired: no other retained line even meets
the closed sup ball of radius `η/(V+1)` about the designated site. -/
theorem notMem_closedBall {V : ℝ} {p : R} (hp : p ∈ s) {i : W} (hi : i ∈ b)
    (other : ∀ j, D.slot p j ≠ i) (speed : |D.vel i| ≤ V) (t : ℝ) :
    (t, D.vel i * t + D.off i) ∉ Metric.closedBall (D.pos p) (η/(V+1)) := by
  let r := η/(V+1)
  have hV := (abs_nonneg _).trans speed
  have balance : r*(V+1) = η := div_mul_cancel₀ _ (by linarith)
  intro hit
  have bd : max |t-(D.pos p).1| |D.vel i*t+D.off i-(D.pos p).2| ≤ r := hit
  apply (not_le_of_gt (h.guard p hp i hi other))
  calc
    |D.residual p i| = |((D.pos p).2-(D.vel i*t+D.off i)) + D.vel i*(t-(D.pos p).1)| := by
      congr 1; unfold residual; ring
    _ ≤ _ := abs_add_le ..
    _ ≤ r + V*r := by
      rw [abs_sub_comm (D.pos p).2, abs_mul]
      exact add_le_add ((le_max_right ..).trans bd)
        (mul_le_mul speed ((le_max_left ..).trans bd) (abs_nonneg _) hV)
    _ = η := by linarith only [balance]

/-- The same crop after changing units; the clearance changes by exactly the positive dilation. -/
theorem recenterScale (o : ℝ × ℝ) {m : ℝ} (hm : 0 < m) :
    (D.recenterScale o m hm).Shielded (m*η) b s := by
  refine ⟨h.live, h.used, fun p hp i hi other => ?_⟩
  rw [recenterScale_residual, abs_mul, abs_of_pos hm]
  exact mul_lt_mul_of_pos_left (h.guard p hp i hi other) hm

end Shielded

/-- Sup diameter of the physical site set in the window (also applies after `Shielded.visibleWindow`). -/
theorem VisibleWindow.diam_le (H : D.VisibleWindow P A o L) : Metric.diam (D.pos '' (A : Set R)) ≤ P.side*L := by
  have sub : D.pos '' (A : Set R) ⊆ Metric.closedBall o (P.side*L/2) := Set.image_subset_iff.mpr H.box
  have hr : 0 ≤ P.side*L/2 := div_nonneg (mul_nonneg P.side_nonneg (zero_le_one.trans H.one_le)) (by norm_num)
  exact (Metric.diam_le_of_subset_closedBall hr sub).trans_eq (by ring)

/-- Markov on the *actual* lists. No list-size or total-conflict hypothesis. -/
theorem VisibleWindow.half_light (H : D.VisibleWindow P A o L) (hη : 0 ≤ η) :
    A.card ≤ 2 * (A.filter fun p => (D.nearNames η p).card ≤ P.listBound η).card := by
  have hK : 0 ≤ Shield.stripCoeff P.side P.speed P.spacing η := by
    dsimp [Shield.stripCoeff]
    have := P.side_nonneg; have := P.speed_nonneg; have := P.spacing_pos
    positivity
  apply Shield.half_light A (D.nearNames η) P.density_pos hK (zero_le_one.trans H.one_le) H.wires H.rows
  intro i
  simpa only [mem_nearNames] using
    D.strip_count A o P.side_nonneg P.spacing_pos hη H.one_le H.box H.separated i (H.speed i)

/-- Keep at least `1/P.loss η` of the input rows, with all their witnesses,
in the original chart. The population is at least `P.keptDensity η * L²`
and the wire bound is still `P.wires * L`. Take e.g. `η = P.spacing/4`.
Use `shield.diagram` for `FourDiagram.crop`; `shield.rows_le_pairs` gives
the reverse arity bound on precisely these labels. -/
theorem exists_shielded_crop (D : FourDiagram W R) (H : D.VisibleWindow P A o L) (hη : 0 < η) :
    ∃ (b : Finset W) (s : Finset R), s ⊆ A ∧ D.Shielded η b s ∧
      (b.card : ℝ) ≤ P.wires*L ∧ A.card ≤ P.loss η * s.card ∧ P.keptDensity η * L^2 ≤ s.card := by
  let N := D.nearNames η
  let I (p : R) := univ.map (D.slot p)
  let G := A.filter fun p => (N p).card ≤ P.listBound η
  have inside (p : R) (_ : p ∈ G) : I p ⊆ N p := by
    intro i hi
    obtain ⟨j, _, rfl⟩ := mem_map.mp hi
    exact D.mem_nearNames.mpr (by simpa only [residual_slot, abs_zero] using hη.le)
  have light (p : R) (hp : p ∈ G) : (N p).card ≤ P.listBound η := (mem_filter.mp hp).2
  obtain ⟨mask, count⟩ := Shield.exists_live_mask G N I inside light
  let s := G.filter fun p => mask ∩ N p = I p
  let b := s.biUnion I
  have agree (p : R) (hp : p ∈ s) : mask ∩ N p = I p := (mem_filter.mp hp).2
  have live : b ⊆ mask := biUnion_subset.mpr fun p hp => agree p hp ▸ inter_subset_left
  have sh : D.Shielded η b s := by
    constructor
    · intro p hp j
      exact mem_biUnion.mpr ⟨p, hp, mem_map.mpr ⟨j, mem_univ _, rfl⟩⟩
    · intro i hi
      obtain ⟨p, hp, j, _, hj⟩ := by simpa only [b, mem_biUnion, I, mem_map] using hi
      exact ⟨p, hp, j, hj⟩
    · intro p hp i hi other
      by_contra! close
      have hit : i ∈ I p := agree p hp ▸ mem_inter.mpr ⟨live hi, D.mem_nearNames.mpr close⟩
      obtain ⟨j, _, e⟩ := mem_map.mp hit
      exact other j e
  have mass : A.card ≤ P.loss η * s.card := calc
    _ ≤ 2 * G.card := H.half_light hη.le
    _ ≤ 2 * (2^(P.listBound η) * s.card) := Nat.mul_le_mul_left _ count
    _ = _ := by rw [Shield.Bounds.loss, pow_succ]; ring
  refine ⟨b, s, (filter_subset ..).trans (filter_subset ..), sh, (Nat.cast_le.mpr b.card_le_univ).trans H.wires, mass, ?_⟩
  rw [Shield.Bounds.keptDensity, div_mul_eq_mul_div, div_le_iff₀ (Nat.cast_pos.mpr (P.loss_pos η))]
  exact H.rows.trans (by exact_mod_cast mass.trans_eq (Nat.mul_comm ..))

end FourDiagram
end
end E101
