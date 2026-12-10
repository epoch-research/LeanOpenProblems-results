import Submission.FanLift
import Submission.FanLiftFresh
import Submission.Pack713

/-! # Applying the fan lift to compressed graphs

`Diagram.lift_mask` works in any subgraph of the density-threshold quotient,
including one obtained by trimming. `Diagram.lift_packing` needs a degree
bound only at good vertices: the packing transports it to cluster members.
All closeness constants are independent of the fan parameter.
-/

namespace Erdos713.Fan

open Compress

variable {I W : Type*} [Fintype W] [DecidableEq W]

/-- Convert the real block density to the exact ordered count used by the
lift. No division by a cardinal (or nonemptiness hypothesis) is needed. -/
theorem mask_count_of_density (H : SimpleGraph W) [DecidableRel H.Adj] (C : I → Finset W)
    {i j : I} (hp : 1 - (1 / 100000000 : ℝ) ≤ p H C i j) :
    99999999 * ((C i).card * (C j).card) ≤ 100000000 * Eij H C i j := by
  have hh := mul_le_mul_of_nonneg_left hp
    (show 0 ≤ ((C i).card : ℝ) * (C j).card by positivity)
  rw [size_mul_p] at hh
  exact_mod_cast (show (99999999 : ℝ) * ((C i).card * ((C j).card : ℝ)) ≤
    100000000 * (Eij H C i j : ℝ) by linarith only [hh])

/-- Lift using the real parameters of a mask compression. `d` is a lower
bound for the host degrees in the nine selected point clusters. In particular,
one can take `d = d₀ / 2`; directed differences are bounded by `ndist`.
The index type itself need not even be finite. -/
theorem Diagram.lift_mask {Q : SimpleGraph I} (D : Diagram Q) (H : SimpleGraph W)
    [DecidableRel H.Adj] (C : I → Finset W) {r : ℕ} {eps d : ℝ} (hr : 100 ≤ r)
    (hQ : Q ≤ Compress.Q H C eps) (heps : eps ≤ 1 / 100000000)
    (hdis : Pairwise fun i j ↦ Disjoint (C i) (C j))
    (hlo : ∀ i, (9 / 10 : ℝ) * s r ≤ (C i).card)
    (hhi : ∀ i, ((C i).card : ℝ) ≤ (11 / 10 : ℝ) * s r)
    (hdeg : ∀ b ⦃x⦄, x ∈ C (D.lab (.inl b)) → d ≤ H.degree x)
    (hdiam : ∀ b ⦃x y⦄, x ∈ C (D.lab (.inl b)) → y ∈ C (D.lab (.inl b)) →
      1000000 * ndist H x y ≤ d)
    (hbig : 100 * ((Fintype.card (V r) : ℝ) + 100 * s r) ≤ d) : (G r).IsContained H := by
  apply D.lift H C (d := ⌊d⌋₊) hr hdis
  · intro i
    exact_mod_cast (show (9 : ℝ) * s r ≤ 10 * (C i).card by linarith only [hlo i])
  · intro i
    exact_mod_cast (show (10 : ℝ) * (C i).card ≤ 11 * s r by linarith only [hhi i])
  · intro i j hij
    exact mask_count_of_density H C ((sub_le_sub_left heps 1).trans (Q_adj.mp (hQ hij)).2)
  · exact fun b _ hx ↦ Nat.floor_le_of_le (hdeg b hx)
  · intro b x y hx hy
    apply Nat.le_floor
    have hxy : ((H.neighborFinset x \ H.neighborFinset y).card : ℝ) ≤ ndist H x y :=
      Nat.cast_le.mpr (Finset.card_le_card Finset.subset_union_left)
    push_cast
    linarith only [hxy, hdiam b hx hy]
  · exact Nat.le_floor (by exact_mod_cast hbig)

/-- If compression exports an actual diameter bound and degrees only at its
packing centers, no estimate on `rad` and no further goodness of the macro
labels is needed. The packing center belongs to its cluster, so comparing a
member with it gives a member degree of at least `d₀/3`. -/
theorem Diagram.lift_packing_of_diameter (H : SimpleGraph W) [DecidableRel H.Adj]
    {good : Finset W} {rad lo hi : ℝ} (P : Packing H good rad lo hi)
    {Q : SimpleGraph ↑P.centers} (D : Diagram Q) {r : ℕ} {eps d₀ : ℝ} (hr : 100 ≤ r)
    (hQ : Q ≤ Compress.Q H P.C eps) (heps : eps ≤ 1 / 100000000)
    (hlo : (9 / 10 : ℝ) * s r ≤ lo) (hhi : hi ≤ (11 / 10 : ℝ) * s r)
    (hdeg : ∀ i : ↑P.centers, d₀ / 2 ≤ H.degree (i : W))
    (hdiam : ∀ i ⦃x y⦄, x ∈ P.C i → y ∈ P.C i → 3000000 * ndist H x y ≤ d₀)
    (hbig : 300 * ((Fintype.card (V r) : ℝ) + 100 * s r) ≤ d₀) : (G r).IsContained H := by
  apply D.lift_mask H P.C (d := d₀ / 3) hr hQ heps P.disjoint
    (fun i ↦ hlo.trans (P.size_lo i)) (fun i ↦ (P.size_hi i).trans hhi)
  · intro b x hx
    let i := D.lab (.inl b)
    have hdx := (abs_le.mp (abs_degree_sub_le_ndist H (i : W) x)).2
    linarith only [hdeg i, hdx, hdiam i (P.center_mem i) hx, ndist_nonneg H (i : W) x]
  · intro b x y hx hy
    linarith only [hdiam _ hx hy]
  · linarith only [hbig]

/-- Specialization to the cluster packing and its mask quotient, or any
trimmed subgraph thereof. Degree `≥ d₀/2` at good representatives suffices;
`6*rad` controls the pair diameter and hence the degree loss from the
representative. We use `d = d₀/3` for the micro lift. -/
theorem Diagram.lift_packing (H : SimpleGraph W) [DecidableRel H.Adj]
    {good : Finset W} {rad lo hi : ℝ} (P : Packing H good rad lo hi)
    {Q : SimpleGraph ↑P.centers} (D : Diagram Q) {r : ℕ} {eps d₀ : ℝ} (hr : 100 ≤ r)
    (hQ : Q ≤ Compress.Q H P.C eps) (heps : eps ≤ 1 / 100000000)
    (hlo : (9 / 10 : ℝ) * s r ≤ lo) (hhi : hi ≤ (11 / 10 : ℝ) * s r)
    (hdeg : ∀ c ∈ good, d₀ / 2 ≤ H.degree c)
    (hrad : 18000000 * rad ≤ d₀)
    (hbig : 300 * ((Fintype.card (V r) : ℝ) + 100 * s r) ≤ d₀) : (G r).IsContained H := by
  apply D.lift_packing_of_diameter H P hr hQ heps hlo hhi
    (fun i ↦ hdeg i (P.centers_good i.property)) _ hbig
  intro i x y hx hy
  linarith only [P.diam_le i hx hy, hrad]

end Erdos713.Fan
