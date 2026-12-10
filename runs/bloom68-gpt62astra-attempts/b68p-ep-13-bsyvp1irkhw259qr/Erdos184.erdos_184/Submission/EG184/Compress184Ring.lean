import Submission.EG184.Compress184Task

/-! Lift a simple ring of quotient edges.  At each abstract port the incoming
and outgoing physical labels either agree, or are the ends of one nonzero link.
The legs of the lifted cycle are link followed by ordinary edge. -/
open SimpleGraph
open scoped Classical
namespace EG184Work.Compress184
open CycleJobs184
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {H T : Finset V} {g : ℕ}

set_option maxHeartbeats 900000 in
theorem ring_task (f : H → Fin g) (A : Ports (WType H T g)) (h3 : 3 ≤ A.k)
    (u v : Fin A.k → V)
    (hu : ∀ i, label H T f (u i) = A.port i) (hv : ∀ i, label H T f (v i) = A.port i)
    (E : Finset (Sym2 V)) (sub : E ⊆ (G \ block G H).edgeFinset)
    (inventory : ∀ e, e ∈ E ↔ ∃ i, s(v i,u (i+1)) = e) :
    ∃ P : Task G, P.E = E ∧ P.Fits H T f (2*g) g := by
  classical
  let pin := Finset.univ.image u ∪ Finset.univ.image v
  let gaps := Finset.univ.filter fun i ↦ u i ≠ v i
  have injU : Function.Injective u := fun i j e ↦ A.port.injective ((hu i).symm.trans ((congrArg _ e).trans (hu j)))
  have injV : Function.Injective v := fun i j e ↦ A.port.injective ((hv i).symm.trans ((congrArg _ e).trans (hv j)))
  have pu (i) : u i ∈ pin := Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  have pv (i) : v i ∈ pin := Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  have edge (i) : s(v i,u (i+1)) ∈ E := (inventory _).mpr ⟨i,rfl⟩
  have adj (i) : G.Adj (v i) (u (i+1)) := (mem_edgeFinset.mp (sub (edge i)) : (G \ block G H).Adj _ _).1
  have hit (i) : (∃ e ∈ E, u i ∈ e) ∧ ∃ e ∈ E, v i ∈ e := by
    refine ⟨⟨_,edge (i-1),by simp⟩,⟨_,edge i,by simp⟩⟩
  let Q := Finset.univ.filter fun i ↦ ∃ c, A.port i = Sum.inr (Sum.inr c)
  have qsize : Q.card ≤ g := by
    let pick (i : Q) := (Finset.mem_filter.mp i.prop).2.choose
    have key (i : Q) : A.port i.val = Sum.inr (Sum.inr (pick i)) := (Finset.mem_filter.mp i.prop).2.choose_spec
    simpa using Fintype.card_le_of_injective pick (fun i j eq ↦ Subtype.ext (A.port.injective ((key i).trans (eq ▸ (key j).symm))))
  have virt (i : gaps) : ∃ c, label H T f (u i) = .inr (.inr c) ∧ label H T f (v i) = .inr (.inr c) := by
    have eq := (hu i).trans (hv i).symm
    obtain ⟨c,h⟩ := label_pair eq (Finset.mem_filter.mp i.prop).2
    exact ⟨c,h,eq ▸ h⟩
  have inside (a : Fin A.k → V) (ha : ∀ i, label H T f (a i) = A.port i) {z c}
      (hz : z ∈ Finset.univ.image a) (hc : z ∈ cell f c) (hT : z ∉ T) : z ∈ Q.image a := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hz
    exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,c,(ha i).symm.trans (label_virtual.mpr ⟨hc,hT⟩)⟩)
  let P : Task G := {
    E := E, k := A.k, gaps := gaps, x := fun i ↦ u i, y := fun i ↦ v i
    xi := injU.comp Subtype.val_injective, yi := injV.comp Subtype.val_injective
    xy := by
      intro i j eq
      have h := A.port.injective ((hu i.val).symm.trans ((congrArg _ eq).trans (hv j.val)))
      exact (Finset.mem_filter.mp i.prop).2 (h ▸ eq)
    pins := pin, pinned := fun i ↦ ⟨pu i,pv i⟩, incident := fun i ↦ hit i
    build := by
      intro p simpP avoid sep
      let link (i : Fin A.k) : G.Walk (u i) (v i) := if h : i ∈ gaps then p ⟨i,h⟩ else
        (.nil : G.Walk (u i) (u i)).copy rfl (by simpa [gaps] using h)
      have lin (i : gaps) : link i = p i := dif_pos i.prop
      have lout {i} (hi : i ∉ gaps) : (link i).Nil := by simp only [link,dif_neg hi,Walk.nil_copy];exact .nil
      have simple (i) : (link i).IsPath := by
        by_cases h : i ∈ gaps
        · rw [show link i = _ from lin ⟨i,h⟩]; exact simpP _
        · exact Walk.IsPath.mk' (by simp [Walk.nil_iff_support_eq.mp (lout h)])
      have void {i} (h : i ∉ gaps) : interior (link i) = ∅ := by
        ext z; simp [CycleJobs184.interior,Walk.nil_iff_support_eq.mp (lout h)]; tauto
      have avoid' (i) : Disjoint (interior (link i)) (pin : Set V) := by
        by_cases h : i ∈ gaps
        · exact (lin ⟨i,h⟩) ▸ avoid ⟨i,h⟩
        · rw [void h];simp
      have sep' : Pairwise fun i j ↦ Disjoint (interior (link i)) (interior (link j)) := by
        intro i j hn;by_cases hi : i ∈ gaps <;> by_cases hj : j ∈ gaps
        · rw [show link i = _ from lin ⟨i,hi⟩,show link j = _ from lin ⟨j,hj⟩];exact sep (fun eq ↦ hn (congrArg Subtype.val eq))
        all_goals first | rw [void hi];simp | rw [void hj];simp
      have classify {i z} (hz : z ∈ (link i).support) : (label H T f z = A.port i ∧ z ∈ pin) ∨ z ∈ interior (link i) := by
        by_cases a : z=u i; exact .inl (a ▸ ⟨hu i,pu i⟩)
        by_cases b : z=v i; exact .inl (b ▸ ⟨hv i,pv i⟩)
        exact .inr ⟨hz,a,b⟩
      have dis {i j z} (hn : i ≠ j) (hi : z ∈ (link i).support) (hj : z ∈ (link j).support) : False := by
        rcases classify hi with ⟨ei,pi⟩|hi <;> rcases classify hj with ⟨ej,pj⟩|hj
        · exact hn (A.port.injective (ei.symm.trans ej))
        · exact Set.disjoint_left.mp (avoid' j) hj pi
        · exact Set.disjoint_left.mp (avoid' i) hi pj
        · exact Set.disjoint_left.mp (sep' hn) hi hj
      let anchors : Fin A.k ↪ V := ⟨u,injU⟩
      let leg : Legs G anchors := fun i ↦ (link i).concat (adj i)
      have noNext (i : Fin A.k) : i ≠ i+1 := by
        intro h; have h' : i+0 = i+1 := by simpa using h
        have := Fin.one_eq_zero_iff.mp (add_left_cancel h').symm;omega
      have inSeg {i z} (h : z ∈ interior (leg i)) : z ∈ (link i).support := by
        have hz := h.1; change z ∈ ((link i).concat _).support at hz
        simpa [Walk.support_concat,h.2.2] using hz
      have priv : PrivateLegs anchors leg := {
        simple := fun i ↦ (simple i).concat (fun h ↦ dis (noNext i) h (link (i+1)).start_mem_support) _
        avoid := fun i ↦ Set.disjoint_left.mpr fun z hz ⟨j,hj⟩ ↦ by
          by_cases e : i=j; exact hz.2.1 (e ▸ hj.symm)
          exact dis e (inSeg hz) (hj ▸ (link j).start_mem_support)
        separate := fun _ _ ne ↦ Set.disjoint_left.mpr fun _ hi hj ↦ dis ne (inSeg hi) (inSeg hj) }
      let walk := cyclicWalk anchors leg
      refine ⟨walk.toSubgraph,isPiece_cycle walk (priv.isCycle_of_three_ports h3),?_⟩
      rw [Walk.edgeSet_toSubgraph,show walk.edgeSet = _ from edgeSet_cyclicWalk anchors leg]
      ext e; simp only [Set.mem_iUnion,Set.mem_union,Finset.mem_coe,Walk.mem_edgeSet,inventory]
      have law (i) : e ∈ (leg i).edges ↔ e ∈ (link i).edges ∨ s(v i,u (i+1)) = e := by simp [leg,anchors,Walk.edges_concat,eq_comm]
      simp only [law]; constructor
      · rintro ⟨i,h|h⟩
        · by_cases hi : i ∈ gaps
          · exact .inr ⟨⟨i,hi⟩, (lin ⟨i,hi⟩) ▸ h⟩
          · have hn : (link i).edges = [] := List.eq_nil_of_length_eq_zero (by rw [Walk.length_edges];exact Walk.length_eq_zero_iff.mpr (lout hi)); rw [hn] at h;contradiction
        · exact .inl ⟨i,h⟩
      · rintro (⟨i,h⟩|⟨i,h⟩); exact ⟨i,.inr h⟩;exact ⟨i,.inl ((lin i).symm ▸ h)⟩ }
  refine ⟨P,rfl,sub,virt,fun c ↦ ?_,?_⟩
  · have incl : (pin ∩ cell f c) \ T ⊆ Q.image u ∪ Q.image v := by
      intro z hz; obtain ⟨hz,ht⟩ := Finset.mem_sdiff.mp hz
      obtain ⟨hz,hc⟩ := Finset.mem_inter.mp hz
      exact (Finset.mem_union.mp hz).elim (fun h ↦ Finset.mem_union_left _ (inside u hu h hc ht)) (fun h ↦ Finset.mem_union_right _ (inside v hv h hc ht))
    have small (a : Fin A.k → V) := (Finset.card_image_le (s:=Q) (f:=a)).trans qsize
    exact (Finset.card_le_card incl).trans ((Finset.card_union_le ..).trans ((Nat.add_le_add (small u) (small v)).trans_eq (by omega)))
  · apply (Finset.card_le_card (t:=Q) ?_).trans qsize
    intro i hi;obtain ⟨c,h,_⟩ := virt ⟨i,hi⟩; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,c,(hu i).symm.trans h⟩

end EG184Work.Compress184
