import Submission.Chain.TreeCountCore
import Submission.Chain.TreeCountGrow

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! # Counting labelled trees in bounded bipartite hosts

`tree_ext_bound`, `tree_support_bound` and `tree_row_bound` are the finite upper
bounds from cut exploration. For the matching lower order, retain a high-degree
core with many possible starting points of either color and grow injectively there.
All counts are of the original `rows`, with their prescribed orientation. -/
namespace SC
open Finset Filter
open scoped Classical
noncomputable section

namespace TreeCount

/-- If pruning has cost at most half the density budget, either color in the
surviving core has linearly many possible starting vertices. -/
lemma many_starts {H : Host} {T : Finset ℕ} {n d A K t : ℕ} (b : Bool)
    (hd : 0 < d) (hden : n * d ≤ A * H.edges.card) (hv : H.verts.card ≤ n)
    (hD : ∀ x, (H.nb x).card ≤ K * d) (hc : 2 * A * t ≤ d)
    (hm : H.edges.card ≤ (edgesIn H T).card + t * (H.verts.card - T.card)) :
    n ≤ 2 * A * (K + 1) * (T.filter fun x ↦ H.side x = b).card := by
  have he : H.edges.card ≤ (edgesIn H T).card + t * n := hm.trans (Nat.add_le_add_left
    (Nat.mul_le_mul_left _ ((Nat.sub_le ..).trans hv)) _)
  have htot := hden.trans (Nat.mul_le_mul_left A he)
  have hbudget := Nat.mul_le_mul_right n hc
  have hhalf : n * d ≤ 2 * A * (edgesIn H T).card := by nlinarith only [htot, hbudget]
  apply Nat.le_of_mul_le_mul_right (c := d) _ hd
  calc
    n * d ≤ 2 * A * (edgesIn H T).card := hhalf
    _ ≤ 2 * A * ((T.filter fun x ↦ H.side x = b).card * ((K+1) * d)) :=
      Nat.mul_le_mul_left _ (edges_le_side_mul H T b (fun x ↦
        (hD x).trans (Nat.mul_le_mul_right d (Nat.le_succ K))))
    _ = _ := by ring

/-- Quantitative finite version. Isolates are allowed, and the order bound on the
host need not be sharp. The factor is independent of `n`, `d` and the orientation. -/
theorem finite_abundant {P : Form} {H : Host} {n d A K : ℕ} (o : Bool) (ht : P.Tree)
    (hA : 0 < A) (hden : n * d ≤ A * H.edges.card) (hv : H.verts.card ≤ n)
    (hD : ∀ x, (H.nb x).card ≤ K * d) (hd : 4 * A * (P.verts.card + 1) ≤ d) :
    n * d ^ P.edges.card ≤ (2 * A * (K + 1) * (8 * A) ^ P.edges.card) * (rows P H o).card := by
  let L := 4 * A
  let q := d / L
  have hL : 0 < L := by dsimp [L]; omega
  have hq : P.verts.card + 1 ≤ q := (Nat.le_div_iff_mul_le hL).mpr (by
    simpa only [L, mul_comm (P.verts.card + 1)] using hd)
  have hqpos : 0 < q := by omega
  have hfloor : L * q ≤ d := Nat.mul_div_le ..
  have hdpos := (Nat.mul_pos hL hqpos).trans_le hfloor
  have hdq : d ≤ (8 * A) * q := calc
    d ≤ L * (q + 1) := (Nat.lt_mul_div_succ d hL).le
    _ ≤ L * (2 * q) := Nat.mul_le_mul_left L (by omega)
    _ = _ := by dsimp only [L]; ring
  obtain ⟨T, hT, hmin, hmass⟩ := exists_core H (2 * q)
  obtain ⟨r, hr⟩ := tree_nonempty ht
  let B := T.filter fun x ↦ H.side x = xor (P.side r) o
  have hcost : 2 * A * (2 * q) ≤ d := calc
    _ = L * q := by dsimp only [L]; ring
    _ ≤ d := hfloor
  have hn : n ≤ 2 * A * (K + 1) * B.card := many_starts _ hdpos hden hv hD hcost hmass
  have hrows : B.card * q ^ P.edges.card ≤ (rows P H o).card :=
    core_tree_count o ht hT (fun v hm ↦ le_trans (by omega) (hmin v hm)) hr
  calc
    n * d ^ P.edges.card ≤ (2 * A * (K + 1) * B.card) * ((8 * A) * q) ^ P.edges.card :=
      Nat.mul_le_mul hn (Nat.pow_le_pow_left hdq _)
    _ = (2 * A * (K + 1) * (8 * A) ^ P.edges.card) * (B.card * q ^ P.edges.card) := by
      rw [mul_pow]; ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ hrows

end TreeCount

/-- Typed tree abundance in an arbitrary ultrafilter world. Only the density,
order/degree bounds and divergence of the degree scale are used. -/
theorem tree_abundant {W : World} {G : Seq} {P : Form}
    (hG : W.Dense G) (hB : W.Bounded G) (hP : P.Tree) (o : Bool) :
    ∃ C : ℕ, 0 < C ∧ ∀ᶠ i in W.u.toFilter,
      W.n i * W.d i ^ P.edges.card ≤ C * (rows P (G i) o).card := by
  obtain ⟨c, hc⟩ := hG
  let A := c + 1
  have hA : 0 < A := Nat.succ_pos _
  refine ⟨2 * A * (W.K + 1) * (8 * A) ^ P.edges.card, by positivity, ?_⟩
  filter_upwards [hc, hB, W.d_top.eventually_ge_atTop (4 * A * (P.verts.card + 1))] with i he hb hd
  exact TreeCount.finite_abundant o hP hA (he.trans (Nat.mul_le_mul_right _ (Nat.le_succ c)))
    hb.1 hb.2 hd

end
end SC
