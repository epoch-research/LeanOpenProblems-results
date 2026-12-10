import Submission.Proof.Work.PolarClaims5
import Submission.Proof.Work.CanonicalCut
import Submission.Proof.Work.SignedCoords

/-! # Two-block coordinates for order-zero canonical carriers

`modelOfSplit` takes the signed coordinates of a nonzero generator of each canonical
line. The two blocks have equal squared length, test perpendicularity by their Gram
entries, and determine the line up to a common scalar. No choice of scale is required.
-/

noncomputable section
namespace Erdos1083.SplitLineModel

open Module Submodule QuadraticMap
open PolarClaims5 (Space Perp)
open QuadricCore (Carrier TotallyNull)

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Split coordinates on canonical lines. The coordinate functions are total, with no
conditions on their values at noncanonical subspaces. -/
structure Model (B : LinearMap.BilinForm ℝ V) (ι : Type*) [Fintype ι] where
  v : Space V → ι → ℝ
  w : Space V → ι → ℝ
  nullGram : ∀ U, Carrier B 0 U → dotProduct (v U) (v U) = dotProduct (w U) (w U)
  v_ne : ∀ U, Carrier B 0 U → v U ≠ 0
  w_ne : ∀ U, Carrier B 0 U → w U ≠ 0
  perp_iff : ∀ U T, Carrier B 0 U → Carrier B 0 T →
    (Perp B U T ↔ dotProduct (v U) (v T) = dotProduct (w U) (w T))
  eq_of_proportional : ∀ U T, Carrier B 0 U → Carrier B 0 T →
    (∃ c : ℝ, v T = c • v U ∧ w T = c • w U) → U = T

/-- Positive and negative blocks before identifying their index sets. -/
private structure Blocks (B : LinearMap.BilinForm ℝ V) (ι κ : Type*) [Fintype ι] [Fintype κ] where
  coord : V →ₗ[ℝ] (ι → ℝ) × (κ → ℝ)
  inj : Function.Injective coord
  pairing : ∀ x y, B x y = dotProduct (coord x).1 (coord y).1 - dotProduct (coord x).2 (coord y).2

open Classical in
private def rep (U : Space V) : V :=
  if h : U ≠ ⊥ then (exists_mem_ne_zero_of_ne_bot h).choose else 0

private lemma rep_spec {U : Space V} (h : U ≠ ⊥) : rep U ∈ U ∧ rep U ≠ 0 := by
  simpa only [rep, dif_pos h] using (exists_mem_ne_zero_of_ne_bot h).choose_spec

private lemma perp_iff_of_span {B : LinearMap.BilinForm ℝ V} {U T : Space V} {x y : V}
    (hx : U = ℝ ∙ x) (hy : T = ℝ ∙ y) : Perp B U T ↔ B x y = 0 := by
  rw [hx, hy, Perp, LinearMap.BilinForm.orthogonal_span_singleton_eq_toLin_ker,
    span_singleton_le_iff_mem, LinearMap.mem_ker, LinearMap.BilinForm.toLinHomAux₁]

private lemma blocks_ne {ι : Type*} [Fintype ι] {x y : ι → ℝ}
    (h : dotProduct x x = dotProduct y y) (hne : (x, y) ≠ 0) : x ≠ 0 ∧ y ≠ 0 := by
  constructor
  · intro hx
    exact hne (Prod.ext hx (by simpa [hx] using h.symm))
  · intro hy
    exact hne (Prod.ext (by simpa [hy] using h) hy)

variable [FiniteDimensional ℝ V]

/-- The quadric-section branch at order zero would have rank at least three in a plane. -/
private lemma null_line {B : LinearMap.BilinForm ℝ V} (hs : B.IsSymm) {U : Space V}
    (h : Carrier B 0 U) : TotallyNull B U ∧ finrank ℝ U = 1 := by
  rcases h with h | ⟨⟨g⟩, hd⟩
  · exact h
  · have := (g.finrank_range_ge (QuadricCore.restrict_symm B hs U)).trans (B.restrict U).finrank_range_le
    omega

private def modelOfBlocks {B : LinearMap.BilinForm ℝ V} {ι : Type*} [Fintype ι]
    (hs : B.IsSymm) (A : Blocks B ι ι) : Model B ι := by
  let v (U : Space V) := (A.coord (rep U)).1
  let w (U : Space V) := (A.coord (rep U)).2
  have span_rep (U : Space V) (h : Carrier B 0 U) : U = ℝ ∙ rep U :=
    eq_span_singleton_of_mem_of_finrank_eq_one (null_line hs h).2
      (rep_spec h.ne_bot).1 (rep_spec h.ne_bot).2
  have gram (U : Space V) (h : Carrier B 0 U) : dotProduct (v U) (v U) = dotProduct (w U) (w U) := by
    apply sub_eq_zero.mp
    rw [← A.pairing (rep U) (rep U)]
    exact (null_line hs h).1 _ (rep_spec h.ne_bot).1 _ (rep_spec h.ne_bot).1
  have ne (U : Space V) (h : Carrier B 0 U) : v U ≠ 0 ∧ w U ≠ 0 :=
    blocks_ne (gram U h) fun hz => (rep_spec h.ne_bot).2 (A.inj (hz.trans A.coord.map_zero.symm))
  refine ⟨v, w, gram, fun U h => (ne U h).1, fun U h => (ne U h).2, ?_, ?_⟩
  · intro U T hU hT
    rw [perp_iff_of_span (span_rep U hU) (span_rep T hT), A.pairing, sub_eq_zero]
  · rintro U T hU hT ⟨c, hv, hw⟩
    have ht : rep T = c • rep U := A.inj (by rw [map_smul]; exact Prod.ext hv hw)
    have htU : rep T ∈ U := ht ▸ U.smul_mem c (rep_spec hU.ne_bot).1
    exact (eq_span_singleton_of_mem_of_finrank_eq_one (null_line hs hU).2 htU
      (rep_spec hT.ne_bot).2).trans (span_rep T hT).symm

/-- An unnormalized split-line model for any real quadratic form of full split signature. -/
def modelOfSplit (Q : QuadraticForm ℝ V) {d : ℕ} (dim : finrank ℝ V = 2*d+2)
    (hp : sigPos Q = d+1) (hn : sigNeg Q = d+1) : Model (associated Q) (Fin (d+1)) := by
  have hdim := QuadraticForm.sigPos_add_sigNeg_add_radical (Q := Q)
  have hr : Q.radical = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
  have A : Blocks (associated Q) (Fin (sigPos Q)) (Fin (sigNeg Q)) :=
    ⟨SignedCoords.reduce Q, LinearMap.ker_eq_bot.mp ((SignedCoords.ker_reduce Q).trans hr),
      SignedCoords.associated_coordinates Q⟩
  rw [hp, hn] at A
  exact modelOfBlocks ⟨associated_isSymm ℝ Q⟩ A

end Erdos1083.SplitLineModel
