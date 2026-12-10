import Submission.InnerPrepare
import Submission.SlotRouting
import Submission.PathPartition
import Submission.Bipartite
import Submission.DenseFront
import Submission.Outer

/-! # A decomposition removing all edges incident to many vertices of a dense patch -/
open SimpleGraph
open scoped Classical
namespace Erdos184.DensePatch
open Erdos184 Erdos184.DenseScale

/-- Costs and congestion limits at the chosen polynomial scales. -/
private theorem backBounds (n r s p e : ℕ) (hr : 1000000 ≤ r)
    (lo : r ^ 1000 ≤ n) (hi : n ≤ r ^ 1001)
    (hcnt : s + 2 * p ≤ 12 * n + (r ^ 4) ^ 2 * r ^ 1070 / r ^ 90)
    (hE : e ≤ (r ^ 4) ^ 2 * (r ^ 90 + 1) * r ^ 800 * r ^ 90) :
    6 + 2 * r ^ 800 ≤ r ^ 960 ∧
    0 < r ^ 960 ∧
    (s + 2 * p) * ((4 * r ^ 4 + 3) * r ^ 4) ≤ n * r ^ 10 ∧
    2 * (n * r ^ 10) ≤ r ^ 960 * r ^ 55 ∧
    r ^ 55 + 2 * ((4 * r ^ 4 + 3) * r ^ 4 + 1) ≤ r ^ 65 ∧
    s + p + e + 2 * n ≤ 16 * n := by
  let _ := lowerOfLe lo
  let _ := upperOfLe hi
  have herr : (r ^ 4) ^ 2 * r ^ 1070 / r ^ 90 ≤ n := by scale_bound r
  have hc : s + 2 * p ≤ 13 * n := by omega
  have he : e ≤ n := hE.trans (by scale_bound r)
  refine ⟨by scale_bound r, by scale_bound r, ?_, by scale_bound r,
    by scale_bound r, by omega⟩
  refine (Nat.mul_le_mul_right _ hc).trans ?_
  scale_bound r

/-- Pair paths in the weak boundary, route connectors, and decompose the remaining bipartite graph. -/
theorem retire_from_front {V : Type*} [Fintype V] (G : SimpleGraph V) (r : ℕ)
    (U A : Finset V) (label : V → Fin (r ^ 4)) (hr : 1000000 ≤ r)
    (lo : r^1000 ≤ Fintype.card V) (hi : Fintype.card V ≤ r^1001)
    (hAU : A ⊆ U) (hweak : ∀ v ∈ A, (Bridge.weak G U label (r^1070)).degree v < r^800)
    (oracle : RouteOracle G A (fun u v ↦ (Bridge.strong G U label (r^1070)).Reachable (label u) (label v))
      ((4*r^4+3)*r^4) (Fintype.card V*r^10) (r^65) (r^960)) :
    ∃ H ≤ G, Reduction.Good H (16 * Fintype.card V) ∧ ∀ u ∈ A, ∀ v, G.Adj u v → H.Adj u v := by
  have hr' : 0 < r := by omega
  obtain ⟨W,hcount,hE⟩ := Inner.prepare_of_partition (fun H ↦ exists_path_partition H)
    G U label (r^1070) A (r^90) (r^800) hAU (pow_pos hr' _) hweak
  simp only [Fintype.card_fin] at hcount hE
  obtain ⟨hcap,hpos,hM,hU,hB,hcost⟩ := backBounds (Fintype.card V) r W.s W.p W.E.card hr lo hi hcount hE
  obtain ⟨H,hHG,hgood,hcover⟩ := SlotRouting.retire (U:=r^55) oracle W.one W.left W.right
    W.inside W.disj W.apart W.coverage W.aligned W.one_load W.pair_load hcap hpos
    (by simpa only [Fintype.card_fin] using hM) hU hB (fun _ h ↦ Angles.good_bipartite h)
  exact ⟨H,hHG,hgood.mono (by simpa only [Fintype.card_fin] using hcost),hcover⟩

universe u

/-- The routing and packing bounds give the local patch needed in the global potential argument. -/
theorem exists_patch : ∃ C N : ℕ, Outer.Patch.{u} C N := by
  obtain ⟨N,hN⟩ := eventually_scale 1000000
  refine ⟨16,N,?_⟩
  intro V _ _ G S hn hs hd
  obtain ⟨r,hr,lo,hi⟩ := hN _ hn
  obtain ⟨U,hUS,A,hAU,label,hfrac,hweak,horacle⟩ := denseFront G S r hr lo hi hs hd
  obtain ⟨H,hHG,hcost,hcovers⟩ := retire_from_front G r U A label hr lo hi hAU hweak horacle
  exact ⟨A,hAU.trans hUS,hfrac,H,hHG,hcost,hcovers⟩

end Erdos184.DensePatch
