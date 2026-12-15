import Submission.FlagAlgebra

set_option Elab.async false

/-!
# The seven-point uncolored certificate target

This file defines the actual graph statistics, independently of the certificate
matrix data. All samples are independent and with replacement. The three
six-vertex patterns are transcribed as edge lists; induced isomorphism means
an actual permutation of all labeled positions, including non-edges.
-/

namespace FiniteFlagAlgebra.Flag7

open Finset
open scoped BigOperators

/-- The simple Boolean graph with exactly these undirected edges. -/
def edgeListGraph {n : ℕ} (es : List (Fin n × Fin n)) : Configuration (Fin n) Unit where
  edge i j := es.contains (i, j) || es.contains (j, i)
  color _ := ()

/-- The induced four-cycle. -/
def cycle4 : Configuration (Fin 4) Unit :=
  edgeListGraph [(0, 1), (1, 2), (2, 3), (3, 0)]

/-- The induced matching on four vertices. -/
def matching4 : Configuration (Fin 4) Unit := edgeListGraph [(0, 1), (2, 3)]

/-- The domino: two 4-cycles sharing one edge. -/
def domino : Configuration (Fin 6) Unit :=
  edgeListGraph [(0, 1), (0, 4), (1, 5), (2, 3), (2, 4), (3, 5), (4, 5)]

/-- A 4-cycle with leaves attached to adjacent cycle vertices. -/
def pendantCycle : Configuration (Fin 6) Unit :=
  edgeListGraph [(0, 4), (1, 5), (2, 3), (2, 4), (3, 5), (4, 5)]

/-- A 5-cycle together with one isolated vertex. -/
def cycle5Isolated : Configuration (Fin 6) Unit :=
  edgeListGraph [(1, 2), (1, 3), (2, 4), (3, 5), (4, 5)]

set_option maxRecDepth 100000 in
/-- These really are simple triangle-free labeled graphs. -/
theorem patterns_simple_triangleFree :
    cycle4.Simple ∧ cycle4.TriangleFree ∧ matching4.Simple ∧ matching4.TriangleFree ∧
    domino.Simple ∧ domino.TriangleFree ∧ pendantCycle.Simple ∧
    pendantCycle.TriangleFree ∧ cycle5Isolated.Simple ∧ cycle5Isolated.TriangleFree := by
  decide +kernel

/-- Induced graph isomorphism: *all* entries, not just edges, match.  This
works for sampled graphs with repeated vertices too. -/
def InducedIso {n : ℕ} (P D : Configuration (Fin n) Unit) : Prop :=
  ∃ σ : Equiv.Perm (Fin n), ∀ i j, D.edge i j = P.edge (σ i) (σ j)

instance {n : ℕ} (P D : Configuration (Fin n) Unit) : Decidable (InducedIso P D) := by
  unfold InducedIso
  infer_instance

/-- Indicator of a specified induced graph, with every labeling included. -/
def inducedIndicator {n : ℕ} (𝕜 : Type*) [Zero 𝕜] [One 𝕜]
    (P D : Configuration (Fin n) Unit) : 𝕜 :=
  if InducedIso P D then 1 else 0

/-- Edge indicator on two ordered positions. -/
def edgeIndicator (𝕜 : Type*) [Zero 𝕜] [One 𝕜]
    (D : Configuration (Fin 2) Unit) : 𝕜 := if D.edge 0 1 then 1 else 0

/-- Canonical inclusions of the first `r` positions in `r + s` positions. -/
def initialPositions {r s : ℕ} : Fin r → Fin (r + s) := fun i => finSumFinEquiv (Sum.inl i)

/-- Canonical split of seven positions into two disjoint pairs and three spares. -/
def pairPair : ((Fin 2 ⊕ Fin 2) ⊕ Fin 3) ≃ Fin 7 :=
  (Equiv.sumCongr finSumFinEquiv (Equiv.refl (Fin 3))).trans finSumFinEquiv

/-- The first and second disjoint pair of positions. -/
def pair1 : Fin 2 → Fin 7 := fun i => pairPair (Sum.inl (Sum.inl i))
def pair2 : Fin 2 → Fin 7 := fun i => pairPair (Sum.inl (Sum.inr i))

/-- Local unsymmetrized seven-point form of the requested inequality. -/
def rawTarget (𝕜 : Type*) [Field 𝕜] (D : Configuration (Fin 7) Unit) : 𝕜 :=
  inducedIndicator 𝕜 cycle4 (D.pull (initialPositions (r := 4) (s := 3))) +
  (1 / 2) * inducedIndicator 𝕜 matching4 (D.pull (initialPositions (r := 4) (s := 3))) +
  (19 / 80) *
    (inducedIndicator 𝕜 domino (D.pull (initialPositions (r := 6) (s := 1))) +
     inducedIndicator 𝕜 pendantCycle (D.pull (initialPositions (r := 6) (s := 1))) +
     inducedIndicator 𝕜 cycle5Isolated (D.pull (initialPositions (r := 6) (s := 1)))) -
  (3 / 2) * (edgeIndicator 𝕜 (D.pull pair1) * edgeIndicator 𝕜 (D.pull pair2)) +
  (6 / 25) * edgeIndicator 𝕜 (D.pull (initialPositions (r := 2) (s := 5)))

/-- Symmetrization makes the local coefficient independent of labels. -/
def target (𝕜 : Type*) [Field 𝕜] (D : Configuration (Fin 7) Unit) : 𝕜 :=
  symmetrize (rawTarget 𝕜) D

variable {V 𝕜 : Type*} [Fintype V]
variable [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]

/-- Ordinary weighted induced density, including repeated samples. -/
noncomputable def inducedDensity {n : ℕ} (wt : V → 𝕜) (H : Configuration V Unit)
    (P : Configuration (Fin n) Unit) : 𝕜 :=
  density wt H (inducedIndicator 𝕜 P)

/-- Edge density of a finite weighted graph. -/
noncomputable def rho (wt : V → 𝕜) (H : Configuration V Unit) : 𝕜 :=
  density wt H (edgeIndicator 𝕜)

noncomputable def C4 (wt : V → 𝕜) (H : Configuration V Unit) : 𝕜 := inducedDensity wt H cycle4
noncomputable def M4 (wt : V → 𝕜) (H : Configuration V Unit) : 𝕜 := inducedDensity wt H matching4
noncomputable def D1 (wt : V → 𝕜) (H : Configuration V Unit) : 𝕜 := inducedDensity wt H domino
noncomputable def D2 (wt : V → 𝕜) (H : Configuration V Unit) : 𝕜 := inducedDensity wt H pendantCycle
noncomputable def D3 (wt : V → 𝕜) (H : Configuration V Unit) : 𝕜 := inducedDensity wt H cycle5Isolated

/-- Dropping all unused positions is exact; roots and extensions may coincide
as vertices, because the sampling is with replacement. -/
theorem density_prefix (wt : V → 𝕜) (hunit : ∑ v, wt v = 1)
    (H : Configuration V Unit) {r s : ℕ} (f : Configuration (Fin r) Unit → 𝕜) :
    density wt H (fun D : Configuration (Fin (r + s)) Unit => f (D.pull initialPositions)) =
      density wt H f := by
  exact density_restrict wt hunit H finSumFinEquiv f

/-- Independent pairs give the square of the edge density, without any
injectivity or distinctness assumption on their sampled vertices. -/
theorem density_pair_product (wt : V → 𝕜) (hunit : ∑ v, wt v = 1)
    (H : Configuration V Unit) :
    density wt H (fun D : Configuration (Fin 7) Unit =>
      edgeIndicator 𝕜 (D.pull pair1) * edgeIndicator 𝕜 (D.pull pair2)) = (rho wt H)^2 := by
  have h := density_disjoint_product wt hunit H pairPair (edgeIndicator 𝕜) (edgeIndicator 𝕜)
  change density wt H (fun D : Configuration (Fin 7) Unit =>
    edgeIndicator 𝕜 (D.pull (fun i => pairPair (Sum.inl (Sum.inl i)))) *
    edgeIndicator 𝕜 (D.pull (fun i => pairPair (Sum.inl (Sum.inr i))))) = (rho wt H)^2
  simpa only [rho, pow_two] using h

/-- Exact translation of the seven-point target to the requested weighted
motif polynomial, valid for arbitrary finite weighted graphs. -/
theorem density_target (wt : V → 𝕜) (hunit : ∑ v, wt v = 1)
    (H : Configuration V Unit) :
    density wt H (target 𝕜) =
      C4 wt H + (1 / 2) * M4 wt H + (19 / 80) * (D1 wt H + D2 wt H + D3 wt H) -
      (3 / 2) * (rho wt H)^2 + (6 / 25) * rho wt H := by
  change density wt H (symmetrize (rawTarget 𝕜)) = _
  rw [density_symmetrize]
  have hc := density_prefix wt hunit H (r := 4) (s := 3) (inducedIndicator 𝕜 cycle4)
  have hm := density_prefix wt hunit H (r := 4) (s := 3) (inducedIndicator 𝕜 matching4)
  have hd1 := density_prefix wt hunit H (r := 6) (s := 1) (inducedIndicator 𝕜 domino)
  have hd2 := density_prefix wt hunit H (r := 6) (s := 1) (inducedIndicator 𝕜 pendantCycle)
  have hd3 := density_prefix wt hunit H (r := 6) (s := 1) (inducedIndicator 𝕜 cycle5Isolated)
  have he := density_prefix wt hunit H (r := 2) (s := 5) (edgeIndicator 𝕜)
  have hp := density_pair_product wt hunit H
  simp only [density, rawTarget, average_add, average_sub, average_const_mul]
  unfold density at hc hm hd1 hd2 hd3 he hp
  rw [hc, hm, hd1, hd2, hd3, hp, he]
  rfl

/-- The concrete seven-point target casts exactly from rational coefficients. -/
theorem target_rat_cast (D : Configuration (Fin 7) Unit) :
    target 𝕜 D = ((target ℚ D : ℚ) : 𝕜) := by
  have hind {n : ℕ} (P E : Configuration (Fin n) Unit) :
      inducedIndicator 𝕜 P E = ((inducedIndicator ℚ P E : ℚ) : 𝕜) := by
    unfold inducedIndicator
    split_ifs <;> simp
  have hedge (E : Configuration (Fin 2) Unit) :
      edgeIndicator 𝕜 E = ((edgeIndicator ℚ E : ℚ) : 𝕜) := by
    unfold edgeIndicator
    split_ifs <;> simp
  have hraw (E : Configuration (Fin 7) Unit) :
      rawTarget 𝕜 E = ((rawTarget ℚ E : ℚ) : 𝕜) := by
    simp only [rawTarget, hind, hedge, Rat.cast_add, Rat.cast_sub, Rat.cast_mul,
      Rat.cast_div, Rat.cast_ofNat, Rat.cast_one]
  unfold target
  rw [← symmetrize_rat_cast]
  exact congrArg (fun f => symmetrize f D) (funext hraw)

/-- The weighted density `rho` is the ordinary ordered weighted edge sum. -/
theorem rho_eq_ordered_sum (wt : V → 𝕜) (hunit : ∑ v, wt v = 1)
    (H : Configuration V Unit) :
    rho wt H = ∑ x : V, ∑ y : V, wt x * wt y * (if H.edge x y then 1 else 0) := by
  have h3 := density_prefix wt hunit H (r := 2) (s := 1) (edgeIndicator 𝕜)
  have hedge := MantelExample.density_edge3_field wt hunit H
  have heq : density wt H (fun D : Configuration (Fin 3) Unit =>
      edgeIndicator 𝕜 (D.pull (initialPositions (r := 2) (s := 1)))) =
      density wt H (fun D : Configuration (Fin 3) Unit =>
        MantelExample.edgeValueField D 0 1) := by
    apply congrArg (density wt H)
    funext D
    rfl
  rw [heq, hedge] at h3
  simpa only [rho, MantelExample.edgeDensityField, MantelExample.edgeValueField] using h3.symm

/-- On mathlib graphs this is the conventional sum over ordered adjacent
vertex pairs; the diagonal has zero contribution because graphs are simple. -/
theorem rho_simpleGraph (wt : V → 𝕜) (hunit : ∑ v, wt v = 1)
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    rho wt (Configuration.ofSimpleGraph G (fun _ => ())) =
      ∑ x : V, ∑ y : V, wt x * wt y * (if G.Adj x y then 1 else 0) := by
  simpa only [Configuration.ofSimpleGraph, decide_eq_true_eq] using
    rho_eq_ordered_sum wt hunit (Configuration.ofSimpleGraph G (fun _ => ()))

/-- Specialization to mathlib simple graphs. This is a translation theorem,
not the desired inequality; it needs no triangle-free hypothesis. -/
theorem density_target_simpleGraph (wt : V → 𝕜) (hunit : ∑ v, wt v = 1)
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    let H := Configuration.ofSimpleGraph G (fun _ => ())
    density wt H (target 𝕜) =
      C4 wt H + (1 / 2) * M4 wt H + (19 / 80) * (D1 wt H + D2 wt H + D3 wt H) -
      (3 / 2) * (rho wt H)^2 + (6 / 25) * rho wt H := by
  exact density_target wt hunit _

end FiniteFlagAlgebra.Flag7
