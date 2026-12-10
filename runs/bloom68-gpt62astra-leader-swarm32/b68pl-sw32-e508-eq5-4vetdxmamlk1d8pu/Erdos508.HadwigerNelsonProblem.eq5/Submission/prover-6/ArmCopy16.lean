import Submission.CircleDust
import Submission.HonestLF
import Submission.ArmGraph17

/-! Connect the actual-arm graph in the forest-retraction argument to the
honest-contact graph. No four-arm geometry or extra certificates are used here. -/
open Set SimpleGraph
namespace HN.ArmReroute

theorem honestCopy_of_armCycle {n : ℕ} (U : Fin 5 → Set ℂ)
    (hd : IsTotallyDisconnected (tripleLocus U)) {p : ℂ}
    (h : ArmCycle (n+3) (fun i => closure (U i)) p) :
    Nonempty ((cycleGraph (n+3)).Copy (HonestLF.graph (fun i => closure (U i)) p)) := by
  classical
  rcases h with ⟨r,hr⟩
  have edge (i : Fin (n+3)) : (HonestLF.graph (fun k => closure (U k)) p).Adj (r i) (r (i+1)) := by
    obtain ⟨K,hK,hpre,hp,⟨q,hq,hne⟩,hsub⟩ := hr i
    let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
    let _ : PreconnectedSpace K := isPreconnected_iff_preconnectedSpace.mp hpre
    let _ : Nontrivial K := ⟨⟨q,hq⟩, ⟨p,hp⟩, fun e => hne (congrArg Subtype.val e)⟩
    have dij : r i ≠ r (i+1) := by
      apply r.injective.ne
      intro he
      have h01 : (0 : Fin (n+3)) = 1 := add_left_cancel (by rwa [add_zero] : i+0=i+1)
      exact zero_ne_one h01
    refine ⟨dij, ?_⟩
    let B : Set ℂ := {z | {k | z ∈ closure (U k)} = ({r i, r (i+1)} : Set (Fin 5))}
    have D := (dense_avoid_dust_curve (isClosed_tripleLocus U) hd
      (continuous_subtype_val (p:=fun x=>x∈K)) Subtype.val_injective).2
    have incl (z : K) (hz : z.val ∉ tripleLocus U) : z.val ∈ B := by
      obtain ⟨hi,hj⟩ := hsub z.property
      ext k
      simp only [mem_ofPred_eq,mem_insert_iff,mem_singleton_iff]
      constructor
      · intro hk
        by_contra! h'
        exact hz ⟨_,_,_,dij,h'.1.symm,h'.2.symm,hi,hj,hk⟩
      · rintro (rfl|rfl)
        · exact hi
        · exact hj
    exact closure_minimal (t:=Subtype.val ⁻¹' closure B) (fun z hz => subset_closure (incl z hz))
      (isClosed_closure.preimage continuous_subtype_val) (D (⟨p,hp⟩ : K))
  refine ⟨⟨⟨r,fun {i j} hij => ?_⟩,r.injective⟩⟩
  rcases cycleGraph_adj.mp hij with h|h
  · obtain rfl := sub_eq_iff_eq_add'.mp h
    exact (edge j).symm
  · obtain rfl := sub_eq_iff_eq_add'.mp h
    exact edge i

/-- Three cyclic consecutive arms can be indexed instead by their *missing* hue,
exactly as required by `HN.noC3Actual18`. -/
theorem triangleArms_of_armCycle {X : Type*} [MetricSpace X] (V : Fin 5 → Set X) {p : X}
    (h : ArmCycle 3 V p) : ∃ (r : Fin 3 ↪ Fin 5) (T : Fin 3 → Set X),
    (∀ i, p ∈ T i) ∧ (∀ i, IsPreconnected (T i)) ∧ (∀ i, (T i).Nontrivial) ∧
    ∀ j i, j ≠ i → T j ⊆ V (r i) := by
  rcases h with ⟨r,hr⟩
  choose A _ hpre hp hn hs using hr
  refine ⟨r,fun j => A (j+1),fun j => hp _,fun j => hpre _,?_,?_⟩
  · intro j
    obtain ⟨q,hq,hqp⟩ := hn (j+1)
    exact ⟨q,hq,p,hp _,hqp⟩
  · intro j i hij x hx
    have H : ∀ j i : Fin 3, j ≠ i → i = j+1 ∨ i = (j+1)+1 := by decide
    rcases H j i hij with rfl|rfl
    · exact (hs _ hx).1
    · exact (hs _ hx).2

end HN.ArmReroute
