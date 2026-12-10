import Submission.Graph.ExpanderRoute
import Submission.Graph.ExpanderScales

/-! # An absolute linear cycle-and-edge partition bound for expanders

Sample a hereditarily sparse expanding reserve. Outside the reserve, partition
into paths avoiding one of three return banks, trim their terminals, and close
them with a single globally edge-disjoint batch of routes. The unused reserve
inherits the same sparse estimate, independently of which routes were chosen.
-/

namespace CyclePartition

open Finset

private theorem Expander.small_edges {Q : Vertices} {E : Edges} (he : On Q E) :
    E.card ≤ Q.card * Q.card := by
  have hsub : E ⊆ Q.sym2 := by
    rintro ⟨x,y⟩ hxy
    exact mk_mem_sym2_iff.mpr (he hxy).2
  exact (card_le_card hsub).trans (by rw [sym2_eq_image, ← card_product]; exact card_image_le)

open Expander Routes in
/-- There is an absolute linear piece budget for all simple graphs with edge
expansion at least the indicated `n^.995` scale. -/
theorem expander_linear : ∃ K : ℕ, ∀ (Q : Vertices) (E : Edges), On Q E →
    Expands Q E ((Q.card:ℝ)^(0.995:ℝ)) → Bound E (K*Q.card) := by
  classical
  obtain ⟨N₁,hreserve⟩ := sample_reserve
  obtain ⟨N₂,hbanks⟩ := Sample.vertex_banks (α := ℕ) 3
  obtain ⟨N₃,hscales⟩ := Filter.eventually_atTop.mp Expander.eventually_scales
  obtain ⟨C,hsparse⟩ := sparse_hereditary_subgraphs 6000 (by norm_num : (0:ℝ) < 0.001)
  let N := max N₁ (max N₂ N₃)
  refine ⟨max N (30+C), fun Q E hon hex => ?_⟩
  by_cases hn : N ≤ Q.card
  · have hn₁ : N₁ ≤ Q.card := (le_max_left ..).trans hn
    have hn₂₃ : max N₂ N₃ ≤ Q.card := (le_max_right ..).trans hn
    have sc := hscales Q.card ((le_max_right ..).trans hn₂₃)
    obtain ⟨R,hR,hres,hthin⟩ := hreserve Q Q E _ hn₁ Subset.rfl le_rfl hex
    have hRE : R ⊆ E := hR.trans (filter_subset ..)
    have hscale : Expands Q R (reserveScale Q.card) := by
      simpa only [reserveScale, ← Real.rpow_add sc.pos,
        show (0.995:ℝ) + -0.002 = 0.993 by norm_num] using hres
    obtain ⟨W,hW,hA,router⟩ := bank_route_witnesses hscale (Real.rpow_pos_of_pos sc.pos _) le_rfl
    obtain ⟨B,_,hdis,_,hhit⟩ := hbanks Q W ((le_max_left ..).trans hn₂₃) (by omega)
      (fun A h => ⟨(hA A h).1, sc.witness.trans (hA A h).2⟩)
    obtain ⟨U,hU,hclose⟩ := route_outside (R := R) (F := E \ R)
      (fun {_ _} h => hon (mem_sdiff.mp h).1) sdiff_disjoint B hdis
      (fun j A h => hhit A h j) router sc.cut_pos sc.enough sc.cap_pos sc.room
    have hrem := hsparse Q R hthin Q Subset.rfl (R \ U) sdiff_subset
      (fun {_ _} h => hon (hRE (mem_sdiff.mp h).1))
    have hd : Disjoint (E \ R ∪ U) (R \ U) := disjoint_union_left.mpr
      ⟨sdiff_disjoint.mono_right sdiff_subset, disjoint_sdiff⟩
    have hb := sparse_bound_union hd hclose hrem
    rw [union_assoc, union_sdiff_of_subset hU, sdiff_union_of_subset hRE, ← Nat.add_mul] at hb
    exact sparse_bound_mono hb (Nat.mul_le_mul_right _ (le_max_right ..))
  · exact sparse_bound_mono (sparse_bound_edges E) ((Expander.small_edges hon).trans
      (Nat.mul_le_mul_right _ ((Nat.le_of_lt (Nat.lt_of_not_ge hn)).trans (le_max_left ..))))

end CyclePartition
