import Submission.CodeDegree
import Submission.HostSeparation
import Submission.Interhost
import Submission.NearScale
import Submission.DataGraphs
import Submission.DemandRouter
import Submission.DemandMerge
import Submission.SmallReserve

/-! # Linear cycle decomposition at polynomially near-linear minimum degree -/

open Finset SimpleGraph Erdos184.Highmin
namespace Erdos184.Core

universe u
open scoped Classical in
/-- Above a universal order threshold, near-linear minimum degree allows a small
common-neighbor reserve to close the packed data paths. -/
theorem P1nearDense : ∃ (C n₀ : ℕ), ∀ {V : Type u} [Fintype V] (G : SimpleGraph V),
    n₀ ≤ Fintype.card V → (∀ v : V, (Fintype.card V) ^ 999 ≤ (G.degree v) ^ 1000) →
    Bound G (C * Fintype.card V) := by
  classical
  obtain ⟨K, makePool⟩ := exists_router_pool.{u}
  obtain ⟨n₀, grow⟩ := exists_scale (max (10^7) K)
  refine ⟨41, n₀, ?_⟩
  intro V _ G hn hd
  obtain ⟨k, hk, hlo, hhi⟩ := grow (Fintype.card V) hn
  obtain ⟨hlarge, hkK⟩ := max_le_iff.mp hk
  have h64 : 64 ≤ k := (show 64 ≤ 10^7 by decide).trans hlarge
  have h2 : 2 ≤ k := (show 2 ≤ 64 by decide).trans h64
  have hpos : 0 < k := (by decide : 0 < 2).trans_le h2
  have hV : 0 < Fintype.card V := (pow_pos hpos _).trans_le hlo
  have hdeg (x : V) := scale_min_degree hlo (hd x)
  let J := codeG G (k^100)
  obtain ⟨Cs, H⟩ := exists_hosts J h64 hlo hhi (codeG_degree G h64 hhi hdeg)
  obtain ⟨c, f, B, hc, _, hcx, hB, hf⟩ := favorite_partition G h64 hhi hdeg H
  obtain ⟨U, pool⟩ := makePool G J Cs k hkK hV hhi H.card_le H.nonempty H.degree H.robust
    (fun _ _ h => h.2)
  let R := (sep Cs ∪ B) ∪ U
  have hSB : sep Cs ∪ B ⊆ R := subset_union_left
  have hUR : U ⊆ R := subset_union_right
  have hSR : sep Cs ⊆ R := subset_union_left.trans hSB
  have hsize : R.card ≤ k ^ 992 := calc
    R.card ≤ (sep Cs).card + B.card + U.card :=
      (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
    _ ≤ k^991 + k^991 + k^991 := Nat.add_le_add (Nat.add_le_add
      (H.sep_le.trans (Nat.pow_le_pow_right hpos (by decide)))
      (hB.trans (Nat.pow_le_pow_right hpos (by decide)))) pool.small
    _ ≤ k * k^991 := by
      calc k^991 + k^991 + k^991 = 3 * k^991 := by omega
           _ ≤ _ := Nat.mul_le_mul_right _ ((by decide : 3 ≤ 64).trans h64)
    _ = _ := (pow_succ' k 991).symm
  let d := data_split G R c f
  let A := away G R
  let I := inside A c
  let F := rare A c f
  let M := mutualG A c f
  let E := I.edgeFinset ∪ F.edgeFinset
  obtain ⟨req⟩ := prepare_demands d.inside_le d.rare_le d.inside_rare_disjoint c Cs hc
    (fun h => h.2) h2 hlo H.card_le (fun x => (d.rare_degree_le hSB x).trans (hf x))
  have hcover : E ∪ M.edgeFinset = A.edgeFinset := d.edge_cover
  have hsub : E ⊆ A.edgeFinset := hcover ▸ subset_union_left
  have hsubM : M.edgeFinset ⊆ A.edgeFinset := hcover ▸ subset_union_right
  have hEG : E ⊆ G.edgeFinset := union_subset (edgeFinset_mono d.inside_le) (edgeFinset_mono d.rare_le)
  obtain ⟨P⟩ := req.route (pool.fresh hlarge hhi) hlarge hEG
    (fun e he x hx hxe => d.outside (hsub he) x hxe (hUR hx))
    (fun e he x hxe => ⟨hc x, hcx x (fun hx => d.outside (hsub he) x hxe (hSR hx))⟩)
  obtain ⟨χ, hχ⟩ := d.bipartite
  have hEM : Disjoint E M.edgeFinset := by
    simpa only [edgeFinset_sup] using disjoint_edgeFinset.mpr d.sup_mutual_disjoint
  obtain ⟨T, _, hT⟩ := P.withBound d.mutual_le (bipartite_bound M χ hχ) hEM
    (fun e he x hx hxe => d.outside (hsubM he) x hxe (hUR hx))
  have paid : ∀ ⦃u v⦄, G.Adj u v → u ∉ R → v ∉ R → s(u,v) ∈ T.biUnion id := by
    intro u v huv hu hv
    apply hT.cover
    rw [hcover]
    exact SimpleGraph.mem_edgeFinset.mpr ((away G R).mem_edgeSet.mpr ⟨huv, hu, hv⟩)
  obtain ⟨S, _, hg, hdis, hu, hsn⟩ := finish_small_reserve_family G R T hT.good hT.disj paid
    le_rfl h2 hlo hsize
  refine ⟨S, hg, hdis, hu, hsn.trans ?_⟩
  calc
    T.card + 6 * Fintype.card V ≤ (33 * Fintype.card V + 2 * Fintype.card V) +
        6 * Fintype.card V := Nat.add_le_add_right hT.cost _
    _ = _ := by omega

end Erdos184.Core
