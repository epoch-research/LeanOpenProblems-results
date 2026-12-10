import Submission.Claims
import Submission.Twins.Pairing

/-! # Sparse exceptional edges

Peel off full-length paths and path-partition the residue. Trim to external
ports, pair disjoint bodies of equal ordered end colors, and pay the fringes
singly. The bodies and fringes partition the required primary edges, and all
auxiliary edges lie in the unspent zone. -/

noncomputable section
open SimpleGraph ErdosGallaiPathPartition Finset
namespace EG
universe u

open Twins in
/-- Cover the exceptional primary edges, using only fresh zone edges for
links. The path and fringe accounting in fact gives at most `10n` pieces. -/
theorem twin_claim : TwinClaim.{u} := by
  classical
  intro V _ G A m T J hm hn _hu F₀ _hF₀ h₀
  let E := OutE G T.D J.S ∩ J.H
  let L := m^250000
  let n := Fintype.card V
  have hL : 0 < L := DRC.pow_pos_nat (by omega) _
  have he (e) (he : e ∈ E) : e ∈ G.edgeSet :=
    mem_edgeFinset.mp (mem_filter.mp (mem_inter.mp he).1).1
  have hsize : E.card ≤ n*L := (card_le_card (s := E) inter_subset_right).trans
    (J.smallH.trans (exception_le_segments (by omega) hn))
  obtain ⟨P, hd, hu, hs, hc⟩ := short_partition L hL E he
  have hP : P.card ≤ 3*n := by
    apply Nat.le_of_mul_le_mul_right (c := L) _ hL
    calc
      _ ≤ 2*n*L + E.card := hc
      _ ≤ 2*n*L + n*L := Nat.add_le_add_left hsize _
      _ = 3*n*L := by rw [← Nat.add_mul, show 2*n+n = 3*n by omega]
  have hh (e) (he : e ∈ P.biUnion PathE) : Hits T.D e ∧ ¬Hits J.S e := by
    rw [hu] at he
    have hout : e ∈ OutE G T.D J.S := (mem_inter.mp he).1
    exact (mem_filter.mp hout).2
  obtain ⟨C, hsep, hsub, hb, hC, hgap⟩ := trim_family T.D J.S L P hd hs hh
  rw [hu] at hsub hgap
  obtain ⟨a⟩ := pack_bodies J hm hn F₀ h₀ C hsep hb hsub
  let F := E \ C.biUnion PathE
  have hf (e) (hef : e ∈ F) := he e (mem_sdiff.mp hef).1
  have hFZ : Disjoint F (Zone G J.S T.W \ F₀) := (outE_zone G T.D J.S T.W).mono
    (sdiff_subset.trans inter_subset_left) sdiff_subset
  have hjoin : Disjoint (Pack.singles F hf).used a.pack.used := by
    rw [Pack.used_singles]
    exact (disjoint_union_right.mpr ⟨sdiff_disjoint, hFZ⟩).mono_right a.allowed
  refine ⟨(Pack.singles F hf).join a.pack hjoin, ?_, ?_, ?_⟩
  · apply (Pack.card_join ..).trans
    have hfCost := (Pack.card_singles F hf).trans hgap
    have haCost := a.cost
    change (Pack.singles F hf).parts.card + a.pack.parts.card ≤ 20*n
    change a.pack.parts.card ≤ C.card + n at haCost
    omega
  · rw [Pack.used_join, Pack.used_singles]
    change E ⊆ F ∪ a.pack.used
    calc E = F ∪ C.biUnion PathE := (sdiff_union_of_subset hsub).symm
         _ ⊆ _ := union_subset_union Subset.rfl a.cover
  · rw [Pack.used_join, Pack.used_singles]
    exact union_subset (sdiff_subset.trans subset_union_left)
      (a.allowed.trans (union_subset_union hsub Subset.rfl))

end EG
