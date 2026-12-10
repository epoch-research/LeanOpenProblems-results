import Submission.HN.ResearchDense4.CrossingCover
import Submission.HN.ResearchDense4.Geometry


namespace HN4.Chart
open Set Crossing


theorem exists_three_le_card_in_square (C : Chart) (o : Plane) {s : ℝ} (hs : 1 < s) :
    ∃ z ∈ range (squarePoint o s), 3 ≤ (C.L z).card := by
  obtain ⟨z, hz, i,j,k, hij,hik,hjk,hi,hj,hk⟩ := triple_of_small_connected_cover C.F o hs
    (fun _ => isClosed_closure) (by
      intro x _
      have H := C.dense x
      rwa [closure_iUnion_of_finite, mem_iUnion] at H)
    (fun _ _ hK hsub _ hx _ hy => C.dist_le_one_of_preconnected hK.isPreconnected hsub hx hy)
  exact ⟨z, hz, Finset.two_lt_card_iff.mpr ⟨i,j,k, C.mem_L.mpr hi, C.mem_L.mpr hj,
    C.mem_L.mpr hk, hij, hik, hjk⟩⟩


theorem not_forall_card_le_two (C : Chart) : ¬ ∀ x, (C.L x).card ≤ 2 := by
  obtain ⟨z, -, hz⟩ := C.exists_three_le_card_in_square 0 (s := 2) (by norm_num)
  exact fun h => (by omega : ¬ (C.L z).card ≤ 2) (h z)

end HN4.Chart
