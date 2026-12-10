import Submission.BipEven
import Submission.BipRouting
import Submission.BipDecomp

/-! A linear cycle-and-edge budget for a finite bipartite graph. -/

namespace EG
open SimpleGraph Finset
variable {V : Type*} [Fintype V]

open scoped Classical in
/-- In fact one budget of `U.card` suffices for the forest and another for the
cycles of the even core. Vertices outside `U` incur no cost. -/
theorem bipPack_two (G : SimpleGraph V) (U A : Finset V)
    (hs : ∀ e ∈ G.edgeFinset, ∀ v ∈ e, v ∈ U)
    (hb : ∀ x y, G.Adj x y → (x ∈ A ↔ y ∉ A)) : Pack G.edgeFinset (2 * U.card) := by
  classical
  let : LinearOrder V := (Fintype.equivFin V).linearOrder
  obtain ⟨H, hHG, he, hrem⟩ := Bip.even_core G U hs
  have hsub : H.edgeFinset ⊆ G.edgeFinset := edgeFinset_mono hHG
  obtain ⟨d, f, hi, hu, hc, hw⟩ := Bip.route_even H U he (fun e h => hs e (hsub h))
  have hr := Bip.pack_routing A (fun x y h => hb x y (hHG h)) d hi univ f
    (fun _ _ => mem_univ _) (fun i _ => hc i)
  rw [hu] at hr
  have hcore : Pack H.edgeFinset U.card := hr.mono (by rwa [Bip.weight_eq_card])
  have hrest := Bip.singles (G.edgeFinset \ H.edgeFinset)
    (fun _ h => G.not_isDiag_of_mem_edgeFinset (mem_sdiff.mp h).1)
  have hp := Pack.union hcore hrest disjoint_sdiff
  rw [union_sdiff_of_subset hsub] at hp
  exact hp.mono (by omega)

open scoped Classical in
/-- The bipartite packing bound in the `4 * U.card` interface. -/
theorem bipPack (G : SimpleGraph V) (U A : Finset V)
    (hs : ∀ e ∈ G.edgeFinset, ∀ v ∈ e, v ∈ U)
    (hb : ∀ x y, G.Adj x y → (x ∈ A ↔ y ∉ A)) : Pack G.edgeFinset (4 * U.card) :=
  (bipPack_two G U A hs hb).mono (by omega)

end EG
