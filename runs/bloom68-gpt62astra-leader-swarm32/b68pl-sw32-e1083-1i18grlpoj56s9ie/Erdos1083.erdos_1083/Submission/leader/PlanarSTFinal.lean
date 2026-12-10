import Submission.PlanarST
import Submission.HamPartition
import Submission.BorsukUlam

/-! # Unconditional planar Szemerédi–Trotter and rich-line estimates -/
namespace Erdos1083.PlanarST
open Finset MvPolynomial Erdos1083.Partition

/-- The bivariate strict-sign polynomial partition from Borsuk–Ulam. -/
theorem partition2D : Partition2D := by
  classical
  intro P r
  have hd : DenseProjection (Set.univ : Set Point) (id : Fin 2 → Fin 2) := by
    intro p h; apply MvPolynomial.funext; intro z; simpa using h z (Set.mem_univ z)
  obtain ⟨p,hp,hD,hc⟩ := exists_polynomial_partition Tucker.cube_antipodal_zero (by decide : 0 < 2) _ _ hd P r
  refine ⟨p, fun i he => ?_, ?_, fun b => ?_⟩
  · obtain ⟨x,_,hx⟩ := hp i; simp [he] at hx
  ·
    calc (∑ i, (p i).totalDegree) ≤ 2*2^2*(2^r-1) := hD
         _ ≤ 8*2^r := by norm_num
  · refine (Nat.mul_le_mul_left _ (card_le_card ?_)).trans (hc b)
    intro x hx; obtain ⟨hx,hx',hs⟩ := mem_filter.mp hx
    apply mem_filter.mpr; refine ⟨hx,fun i => ?_⟩
    have h := congrFun hs i
    change decide (0 < eval x (p i)) = b i at h
    rcases hb : b i with _ | _
    · simp only [hb, Bool.false_eq_true, ↓reduceIte] at *
      have hn := hx' i; exact lt_of_le_of_ne (not_lt.mp (by simpa using h)) hn
    · simp [hb] at h; simpa using h

/-- Sharp point–line incidence estimate, for affine lines encoded by slope and intercept. -/
theorem pointLineBound (P : Finset Point) (L : Finset Line) :
    (incidence P L : ℝ) ≤ P.card + 49 * L.card + 49 * ((P.card : ℝ) * L.card)^((2 : ℝ)/3) :=
  pointLineBound_of_partition partition2D P L

/-- Sharp count of `t`-rich nonvertical affine lines for every `t ≥ 2`. -/
theorem richLines (P : Finset Point) (L : Finset Line) {t : ℕ}
    (ht : 2 ≤ t) (h : ∀ l ∈ L, t ≤ (incident P l).card) :
    (L.card : ℝ) ≤ 1000000 * (P.card : ℝ)^2 / (t : ℝ)^3 + 2 * P.card / t :=
  richLines_of_partition partition2D P L ht h

end Erdos1083.PlanarST
