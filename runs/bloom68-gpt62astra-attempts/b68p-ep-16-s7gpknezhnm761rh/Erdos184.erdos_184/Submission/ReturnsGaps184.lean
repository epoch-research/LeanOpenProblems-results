import Submission.ReturnsLoad184
import Submission.ReturnsClear184

/-! # Routing all ordinary gaps

Jobs have dependent indices `(cluster, gap in that cluster)`. Thus every
ordinary gap can recover its connection, with no lookup based on equality
of requests, and there is no job at a singleton hub. -/
namespace EG184.Returning
noncomputable section
set_option linter.style.openClassical false
set_option exponentiation.threshold 4096
open scoped Classical
open Finset
universe u
variable {V : Type u} {t : ℕ} {J : Scene V t} {B : Smooth J} {P : Painted J B}
  {F : Fans J B P} {D : Ready F} {R : Sketch D}

abbrev Job (R : Sketch D) := Σ c : ↥J.cl, ↥(group R c.val)
abbrev gapOf {R : Sketch D} (q : Job R) : Gap R := q.2.val

structure Service (L : Links R) (T : EndpointAssignment D) where
  path : Job R → List V
  routed : ∀ q, Router.Routed J.E q.1.val (passive P) B.Z t (req L T (gapOf q)) (path q)
  disj : Pairwise fun q r => Disjoint (edgeListSet (path q)) (edgeListSet (path r))

theorem serve_all (L : Links R) (T : EndpointAssignment D) (ht : 400 ≤ t) : Nonempty (Service L T) := by
  have one (c : ↥J.cl) : ∃ p : ↥(group R c.val) → List V,
      (∀ j, Router.Routed J.E c.val (passive P) B.Z t (req L T j.val) (p j)) ∧
      Pairwise fun j k => Disjoint (edgeListSet (p j)) (edgeListSet (p k)) := by
    apply route_indexed (P.layers c c.property) (by omega)
      (B.small.trans (Nat.pow_le_pow_right (by omega) (by decide)))
    · exact fun j => adm L T c c.property j.val j.property
    · rw [Fintype.card_coe]; exact (card_le_univ _).trans (gap_count R ht)
    · intro v _
      exact (sum_coe_sort _ (fun j => atPort (srcAt L T j) v + atPort (dstAt L T j) v)).le.trans
        (group_load L T ht c v)
  choose p complete free using one
  refine ⟨⟨fun q => p q.1 q.2, fun q => complete q.1 q.2, ?_⟩⟩
  rintro ⟨c,j⟩ ⟨d,k⟩ hne
  by_cases h : c = d
  · subst d
    apply free c
    exact fun h => hne (congrArg (fun w : ↥(group R c.val) => (⟨c,w⟩ : Job R)) h)
  · exact (complete c j).disjoint_of_clusters (complete d k) (J.disj c.property d.property (mt Subtype.ext h))

theorem Service.clear {L : Links R} {T : EndpointAssignment D} (S : Service L T) (q : Job R) {v : V}
    (hv : v ∈ S.path q) : v ∉ (rib D (gapOf q).1).word := by
  by_cases hs : v = srcAt L T (gapOf q)
  · exact hs ▸ src_clear L T (gapOf q)
  by_cases hd : v = dstAt L T (gapOf q)
  · exact hd ▸ dst_clear L T (gapOf q)
  exact palette_clear ((S.routed q).internal v hv hs hd)

end
end EG184.Returning
