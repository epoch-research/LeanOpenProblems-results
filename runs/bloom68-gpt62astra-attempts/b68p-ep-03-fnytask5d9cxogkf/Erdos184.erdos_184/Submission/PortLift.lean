import Submission.PortHubs

/-! Lifting the hub orbit, including periods one and two. Each hub visit contributes a
block consisting of the hub and the *whole* oriented primary list of its outgoing segment. -/
namespace EG.Port
open Finset OrderTools
variable {V : Type*} [DecidableEq V]

/-- The selected primary lists do not even share a vertex. -/
def VSeparate (J : Finset (Segment V)) := ∀ i ∈ J, ∀ j ∈ J, i ≠ j → i.vs.Disjoint j.vs

private theorem tour_edges (x : ℕ → V) (b : ℕ → List V) (n : ℕ) :
    ed (((List.range n).flatMap (fun k => x k :: b k)) ++ [x n]) =
      (range n).biUnion (fun k => ed ((x k :: b k) ++ [x (k+1)])) := by
  induction n with
  | zero => simp [ed,links]
  | succ n ih =>
    rw [List.range_succ,List.flatMap_append,range_add_one,biUnion_insert]
    simp only [List.flatMap_singleton,List.append_assoc,List.cons_append]
    rw [ed_at _ (x n),ih,union_comm]; rfl

/-- More primary-disjoint segments than hubs force a simple cycle consisting of whole
augmented segments. There need not be a simple (or loopless) projection to the hubs. -/
theorem lift_circuit (H : Finset V) (s : Ports V) (J : Finset (Segment V))
    (hn : ∀ i ∈ J, i.vs.Nodup) (hv : VSeparate J)
    (ha : ∀ i ∈ J, ∀ v ∈ i.vs, v ∉ H) (hh : ∀ i ∈ J, ∀ v ∈ i.ends, s i v ∈ H)
    (hd : H.card < J.card) : ∃ B ⊆ J, B.Nonempty ∧ Circuit (B.biUnion (Segment.full s)) := by
  classical
  let L := fun i : Segment V => s i i.a
  let R := fun i : Segment V => s i i.b
  obtain ⟨K,hK,⟨x₀,hx₀⟩,pick,hinj,hp⟩ := hub_representatives L R H J
    (fun i hi => ⟨hh i hi _ (by simp),hh i hi _ (by simp)⟩) hd
  let next := fun x : ↥K => if (x:V) = L (pick x) then (⟨R (pick x),(hp x).2.2.1⟩ : ↥K)
                            else ⟨L (pick x),(hp x).2.1⟩
  let inner := fun x : ↥K => if (x:V) = L (pick x) then (pick x).vs else (pick x).vs.reverse
  have hm (x : ↥K) (v : V) : v ∈ inner x ↔ v ∈ (pick x).vs := by dsimp [inner]; split <;> simp
  have hh₁ (x : ↥K) : (inner x).Nodup := by dsimp [inner]; split <;> simp [hn _ (hp x).1]
  have hh₂ (x : ↥K) : 2 ≤ (inner x).length := by dsimp [inner]; split <;> simp
  have outside (x : ↥K) {v : V} (h : v ∈ inner x) : v ∉ H := ha _ (hp x).1 v ((hm x v).mp h)
  have arc (x : ↥K) : ed (((x:V) :: inner x) ++ [(next x).val]) = (pick x).full s := by
    by_cases hl : (x:V) = L (pick x)
    · simp only [inner,next,if_pos hl]; rw [hl]; exact (Segment.full_eq ..).symm
    · have hr := (hp x).2.2.2.resolve_left hl
      simp only [inner,next,if_neg hl]; rw [hr,Segment.full_eq]
      have he := ed_reverse (((L (pick x)) :: (pick x).vs) ++ [R (pick x)])
      simpa only [List.reverse_append,List.reverse_cons,List.reverse_nil,List.cons_append,List.nil_append] using he
  let block := fun x : ↥K => x.val :: inner x
  have bnd (x : ↥K) : (block x).Nodup := List.nodup_cons.mpr ⟨fun h => outside x h (hK x.2),hh₁ x⟩
  have bsep {x y : ↥K} (hne : x ≠ y) : (block x).Disjoint (block y) := by
    apply List.disjoint_left.mpr; intro v h h'
    rcases List.mem_cons.mp h with h|h <;> rcases List.mem_cons.mp h' with h'|h'
    · exact hne (Subtype.ext (h.symm.trans h'))
    · exact outside y h' (h ▸ hK x.2)
    · exact outside x h (h' ▸ hK y.2)
    · exact List.disjoint_left.mp (hv _ (hp x).1 _ (hp y).1 (fun he => hne (hinj he))) ((hm x v).mp h) ((hm y v).mp h')
  obtain ⟨p,n,hpos,hend,hstep,hdist⟩ := orbit next (⟨x₀,hx₀⟩ : ↥K)
  let B := (range n).image (fun k => pick (p k))
  let tour := (List.range n).flatMap (fun k => block (p k))
  have nod : tour.Nodup := by
    apply List.nodup_flatMap.mpr; refine ⟨fun k _ => bnd _,?_⟩
    exact List.Pairwise.imp_of_mem (R := (· ≠ ·)) (fun hi hj h => bsep (fun he => h (hdist (List.mem_range.mp hi) (List.mem_range.mp hj) he))) List.nodup_range
  have ledger : ed (tour ++ [(p 0).val]) = B.biUnion (Segment.full s) := by
    rw [← hend]; change ed (((List.range n).flatMap (fun k => (p k).val :: inner (p k))) ++ [(p n).val]) = _
    rw [tour_edges]; change _ = ((range n).image (fun k => pick (p k))).biUnion _
    rw [image_biUnion]; apply biUnion_congr rfl; intro k _; rw [hstep]; exact arc _
  refine ⟨B,image_subset_iff.mpr (fun k _ => (hp _).1),⟨pick (p 0),mem_image_of_mem _ (mem_range.mpr hpos)⟩,?_⟩
  obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  let tail := inner (p 0) ++ ((List.range m).map Nat.succ).flatMap (fun k => block (p k))
  have eqn : tour = (p 0).val :: tail := by simp only [tour,hm,List.range_succ_eq_map,List.flatMap_cons,block,List.cons_append,tail]
  exact ⟨(p 0).val,tail,eqn ▸ nod,(hh₂ (p 0)).trans (by simp [tail]),eqn ▸ ledger.symm⟩

end EG.Port
