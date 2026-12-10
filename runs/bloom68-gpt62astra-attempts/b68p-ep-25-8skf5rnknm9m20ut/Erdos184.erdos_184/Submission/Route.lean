import Submission.Interfaces
import Submission.RTPacking

/-! Local cleaning: close the packed core paths, pay for the exceptional core
edges one at a time, then apply the bipartite bound to the unused cut. -/
namespace EG184
open Finset

theorem routeGoal : RouteGoal := by
  classical
  rintro ⟨c,bip⟩ paths
  refine ⟨16,c+3,?_⟩
  intro V H E t ht hH hE K R
  have hX : K.X ⊆ V := K.Xsub.trans hH
  obtain ⟨P,pack⟩ := paths R.A (ind R.A E) (on_ind hE)
  obtain ⟨D,hD,hc,cover,hd⟩ := RT.routed_pack ht hX pack
  let S := ind R.A E \ P.biUnion pe
  let U := D ∪ S
  have costU : Cost U (P.card + S.card) := Cost.union hd hc (cost_edges S)
  have subU : U ⊆ E := union_subset hD (fun _ h => (mem_filter.mp (mem_sdiff.mp h).1).1)
  have inside : ind R.A E ⊆ U := by
    intro e he
    by_cases h : e ∈ P.biUnion pe
    · exact mem_union_left _ (cover h)
    · exact mem_union_right _ (mem_sdiff.mpr ⟨he,h⟩)
  let cut := E.filter (fun e => ∃ a ∈ R.A, ∃ b ∉ R.A, e = s(a,b))
  let M := cut \ U
  have subM : M ⊆ E := fun _ h => (mem_filter.mp (mem_sdiff.mp h).1).1
  have cross {x y : ℕ} (h : s(x,y) ∈ M) : x ∈ R.A ↔ y ∉ R.A := by
    obtain ⟨a,ha,b,hb,he⟩ := (mem_filter.mp (mem_sdiff.mp h).1).2
    rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [ha,hb]
  have costM := bip V R.A M (hE.mono subM) @cross
  have dis : Disjoint U M := disjoint_left.mpr fun _ hu hm => (mem_sdiff.mp hm).2 hu
  refine ⟨U ∪ M,union_subset subU subM,(Cost.union dis costU costM).mono ?_,?_⟩
  · have hpaths := pack.count
    have hextra : S.card ≤ R.A.card := pack.extra
    have hA := card_le_card (R.Asub.trans hX)
    rw [Nat.add_mul]; omega
  · intro a b ha he
    by_cases hu : s(a,b) ∈ U
    · exact mem_union_left _ hu
    · have hb : b ∉ R.A := fun h => hu (inside (mem_ind.mpr ⟨he,ha,h⟩))
      exact mem_union_right _ (mem_sdiff.mpr ⟨mem_filter.mpr ⟨he,a,ha,b,hb,rfl⟩,hu⟩)

end EG184
