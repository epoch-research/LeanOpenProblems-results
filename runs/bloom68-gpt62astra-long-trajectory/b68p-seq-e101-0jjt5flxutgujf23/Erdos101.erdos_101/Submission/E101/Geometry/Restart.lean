import Submission.E101.Geometry.RestartShield

/-!
# Finite geometric restart from ordered ports

`finite_restart_of_diagrams` starts with arbitrary finite wire alphabets,
selected row finsets, an unbounded set of arities, and fixed `δ,gap > 0`.
The restarted drawing is `frame (D i) T o m hm`: a single translation and
positive homothety on a restriction to **original rows and their four
witnesses**. Its square has side `L`, spacing is at least one and vertical
clearance is strictly greater than one. Every retained line is used.

The output coefficient `c > 0` is chosen **before** the lower bound on `L`.
The theorem does not prescribe `L`, or claim density in the *input* arity
after cropping. `Restarted.density_in_arity` gives density in the new arity.
-/
namespace E101.Restart
noncomputable section
open Finset RankTree

/-- Intrinsic statement on the finite *new* drawing; no unused ambient names. -/
structure Restarted {W R : Type*} [Fintype W] [Fintype R] (E : FourDiagram W R)
    (gap c B : ℝ) (L : ℕ) : Prop where
  one_le : 1 ≤ L
  box : ∀ p, E.pos p ∈ Metric.closedBall 0 ((L:ℝ)/2)
  separated : Pairwise fun p q => 1 ≤ dist (E.pos p) (E.pos q)
  speed : ∀ w, |E.vel w| ≤ 1
  wires : (Fintype.card W : ℝ) ≤ B*L
  rows : c*(L:ℝ)^2 ≤ Fintype.card R
  shield : E.Shielded 1 univ univ
  ports : Nonempty (Ports E univ gap)

namespace Restarted
variable {W R : Type*} [Fintype W] [Fintype R] {E : FourDiagram W R} {gap c B : ℝ} {L : ℕ}

/-- In particular the arities of the output drawings are unbounded. -/
theorem arity_lower (h : Restarted E gap c B L) (hc : 0 ≤ c) : Real.sqrt c * L ≤ Fintype.card W := by
  simpa only [card_univ] using h.shield.arity_lower hc (Nat.cast_nonneg L) (by simpa only [card_univ] using h.rows)

/-- The restart can be fed to an arity-normalized density hypothesis. -/
theorem density_in_arity (h : Restarted E gap c B L) (hc : 0 ≤ c) (hB : 0 < B) :
    c/B^2 * (Fintype.card W : ℝ)^2 ≤ Fintype.card R := calc
  _ ≤ c/B^2 * (B*L)^2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) h.wires _) (div_nonneg hc (sq_nonneg _))
  _ = c*(L:ℝ)^2 := by field_simp
  _ ≤ _ := h.rows

/-- Geometric (closed sup ball) interpretation of the strict vertical guard. -/
theorem avoids_ball (h : Restarted E gap c B L) (p : R) (w : W) (other : ∀ j, E.slot p j ≠ w) (t : ℝ) :
    (t, E.vel w * t + E.off w) ∉ Metric.closedBall (E.pos p) (1/2) := by
  simpa only [one_add_one_eq_two] using h.shield.notMem_closedBall (mem_univ p) (mem_univ w) other (h.speed w) t

end Restarted

variable {gap δ : ℝ}

/-- A positive-sized input needs no independent nonempty-row assumption. -/
def Source.table (S : Source gap δ) (hg : 0 < gap) (hδ : 0 < δ) (hn : 0 < S.numW) : Table S.D S.rows gap := by
  have many : (0:ℝ) < S.rows.card := (mul_pos hδ (pow_pos (Nat.cast_pos.mpr hn) 2)).trans_le S.dense
  exact tableOfPorts S.ports hg (card_pos.mp (Nat.cast_pos.mp many))

private theorem restarted_of_window {W R : Type*} [Fintype W] [Fintype R] {E : FourDiagram W R}
    {f : ℕ} {ρ : Rates} {U : ℝ} {hc : 0 < ρ.c} {hf : 0 < ρ.f} {L : ℕ}
    (H : E.VisibleWindow ((meshBounds f ρ U hc hf).thinned 1) univ 0 L)
    (sh : E.Shielded 1 univ univ) (ports : Ports E univ gap) :
    Restarted E gap ((meshBounds f ρ U hc hf).keptDensity 1) (64*U) L := by
  refine ⟨by exact_mod_cast H.one_le, fun p => ?_, fun p q ne => ?_, H.speed, H.wires, ?_, sh, ⟨ports⟩⟩
  · simpa only [Shield.Bounds.thinned, meshBounds, one_mul] using H.box p (mem_univ p)
  · exact @H.separated p (mem_univ _) q (mem_univ _) ne
  · simpa only [card_univ, Shield.Bounds.thinned] using H.rows

/-- Bundled interface. There is no lower bound on the growth rate of `numW`
and not even a monotonicity hypothesis. The old and new sizes are both at least
the requested threshold. -/
theorem finite_restart (hg : 0 < gap) (hδ : 0 < δ) (S : ℕ → Source gap δ)
    (unbounded : ∀ n : ℕ, ∃ t, n ≤ (S t).numW) :
    ∃ c > 0, ∀ K : ℕ, ∃ L ≥ K, ∃ t, K ≤ (S t).numW ∧
      ∃ Z ⊆ (S t).rows, ∃ (o : ℝ × ℝ) (m : ℝ) (hm : 0 < m),
        Restarted (frame (S t).D Z o m hm) gap c (64 * cap δ) L := by
  choose pick size using fun i : ℕ => unbounded (i+2)
  let seq i := S (pick i)
  have grow (i : ℕ) : i+2 ≤ (seq i).numW := size i
  let T (i : ℕ) := (seq i).table hg hδ (lt_of_lt_of_le (by omega : 0 < i+2) (grow i))
  obtain ⟨m, j, patches⟩ := exists_paid_patches seq T grow hδ
  obtain ⟨hc, hf⟩ := rates_pos (T 0).speed m
  let P := meshBounds (j+(m+2)) (rates m 1 gap) (cap δ) hc hf
  refine ⟨P.keptDensity 1, P.keptDensity_pos 1, fun K => ?_⟩
  obtain ⟨i, hi, l, hl, a, Z, sub, patch, paid⟩ := patches K
  let Q := Node.quarter l a
  have bill : (((seq i).D.witnessWires Z).card : ℝ) ≤ 64 * cap δ * Q.side := by
    simpa only [Q, Node.quarter, Node.side, Nat.cast_pow, Nat.cast_ofNat] using paid
  obtain ⟨o, window⟩ := visible_of_patch (seq i).ports sub patch bill hc hf
  obtain ⟨Y, subY, shield, visible⟩ := shield_subrows window zero_lt_one
  let u := meshUnit (T i).G Q
  have hm : 0 < u⁻¹ := inv_pos.mpr (meshUnit_pos patch.diam_pos)
  refine ⟨Q.side, hl.trans (show l < 2^l from Nat.lt_two_pow_self).le, pick i, hi.trans ((Nat.le_add_right i 2).trans (size i)),
    Y, subY.trans sub, o, u⁻¹, hm, ?_⟩
  exact restarted_of_window visible shield (framePorts (seq i).ports (subY.trans sub) o hm)

/-- Unbundled input signature: density is measured in *all* source wires,
ports only on `A i`; no chart, tariff, good window, or field is supplied. -/
theorem finite_restart_of_diagrams {W R : ℕ → Type*} [∀ i, Fintype (W i)]
    (D : ∀ i, FourDiagram (W i) (R i)) (A : ∀ i, Finset (R i))
    (hg : 0 < gap) (hδ : 0 < δ) (ports : ∀ i, Ports (D i) (A i) gap)
    (dense : ∀ i, δ * (Fintype.card (W i) : ℝ)^2 ≤ (A i).card)
    (unbounded : ∀ n : ℕ, ∃ i, n ≤ Fintype.card (W i)) :
    ∃ c > 0, ∀ K : ℕ, ∃ L ≥ K, ∃ i, K ≤ Fintype.card (W i) ∧
      ∃ Z ⊆ A i, ∃ (o : ℝ × ℝ) (m : ℝ) (hm : 0 < m),
        Restarted (frame (D i) Z o m hm) gap c (64 * cap δ) L := by
  let S (i : ℕ) : Source gap δ := { W := W i, R := R i, D := D i, rows := A i, ports := ports i, dense := dense i }
  exact finite_restart hg hδ S unbounded

end
end E101.Restart
