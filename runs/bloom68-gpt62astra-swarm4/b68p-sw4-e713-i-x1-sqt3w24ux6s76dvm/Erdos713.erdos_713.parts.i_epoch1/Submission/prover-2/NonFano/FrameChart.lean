import Submission.NonFano.NFGeometryDefs
import Submission.NonFano.NFChartLatin
import Submission.NonFano.RowReduction
import Submission.NonFano.Rounding

/-! # From a near-maximum frame count to a near-binary degree bound

The extraction works in an ordinary simple graph: uniqueness is used only
at the pairs certified by a good frame or by a witnessed chart entry. The
three pencils and all row completions use `Fin D`, including dummy slots.
-/

namespace NonFano.Geo
open Finset SimpleGraph
open scoped Classical

namespace FrameChart
variable {D : ℕ}

/-- Any triple test passed by every member of the dense set has at most
one part in `10^15` failures on the whole padded cube. -/
private lemma few_failures (S : Finset (Triple D)) (hd : (10^15-1)*D^3 ≤ 10^15*S.card)
    (P : Triple D → Prop) (hp : ∀ u ∈ S, P u) : 10^15 * failures P ≤ D^3 := by
  classical
  have hs : S ⊆ univ.filter P := fun u hu => mem_filter.mpr ⟨mem_univ _,hp u hu⟩
  have split : (univ.filter P).card + failures P = D^3 := calc
    _ = (univ : Finset (Triple D)).card := card_filter_add_card_filter_not P
    _ = _ := by simp [Triple]; ring
  have := card_le_card hs
  norm_num1 at hd ⊢
  omega

private lemma lift_cells (p : Fin D × Fin D → Prop) :
    failures (fun u : Triple D => p (u.1,u.2.2)) = D * failures p := by
  simp only [RowReduction.failures_sum, Fintype.sum_prod_type, sum_const, card_univ,
    Fintype.card_fin, smul_eq_mul, mul_sum]

/-- A hole at `(r,c)` fails the lifted cell test for every `s`; cancel this
factor of `D` to get the two-dimensional bound. -/
lemma chart_counts (hD : 0 < D) (T : Chart D) (S : Finset (Triple D))
    (hd : (10^15-1)*D^3 ≤ 10^15*S.card)
    (ok : ∀ u ∈ S, T.defined u.1 u.2.2 ∧ T.rect u.1 u.2.1 u.2.2) :
    10^15 * failures (fun p : Fin D × Fin D => T.defined p.1 p.2) ≤ D^2 ∧
    10^15 * failures (fun u : Triple D => T.rect u.1 u.2.1 u.2.2) ≤ D^3 := by
  refine ⟨?_, few_failures S hd _ (fun u hu => (ok u hu).2)⟩
  let p := fun b : Fin D × Fin D => T.defined b.1 b.2
  have hc := few_failures S hd (fun u => p (u.1,u.2.2)) (fun u hu => (ok u hu).1)
  rw [lift_cells] at hc
  refine Nat.le_of_mul_le_mul_left ?_ hD
  calc
    D * (10^15 * failures p) = 10^15 * (D * failures p) := by ring
    _ ≤ D^3 := hc
    _ = D * D^2 := by ring

end FrameChart

open FrameChart in
/-- Extraction before row reduction: a single chart has both of the required
integer failure bounds, with no change from `D` to a variable pencil size. -/
theorem frames_chart {n D : ℕ} (hD : 0 < D) (G : SimpleGraph (Fin n))
    (deg : ∀ x, G.degree x ≤ D) (hn : 0 < n)
    (peak : (10^15-1)*n*D^6 ≤ 10^15*frames G) :
    ∃ T : Chart D, 10^15 * failures (fun p : Fin D × Fin D => T.defined p.1 p.2) ≤ D^2 ∧
      10^15 * failures (fun u : Fin D × Fin D × Fin D => T.rect u.1 u.2.1 u.2.2) ≤ D^3 := by
  obtain ⟨E⟩ := exists_pencils hD deg
  obtain ⟨a,S,hd,hs⟩ := dense_anchor hD hn deg E peak
  refine ⟨chart E a, chart_counts hD _ S hd ?_⟩
  intro u hu
  obtain ⟨q,ha,ht⟩ := hs u hu
  rw [← ha, ← ht]
  exact frame_passes E q

/-- Near-saturation of the framed incidence count forces the degree bound
within the indicated factors of an actual power of two. -/
theorem frames_pow {n D : ℕ} (hD : 0 < D) (G : SimpleGraph (Fin n))
    (deg : ∀ x, G.degree x ≤ D) (hn : 0 < n)
    (peak : (10^15-1)*n*D^6 ≤ 10^15*frames G) :
    ∃ k : ℕ, 9*D ≤ 10*2^k ∧ 9*2^k ≤ 10*D := by
  obtain ⟨T,hcell,hrect⟩ := frames_chart hD G deg hn peak
  obtain ⟨A⟩ := chart_near D hD T hcell hrect
  exact nearSystem_pow hD A

end NonFano.Geo
