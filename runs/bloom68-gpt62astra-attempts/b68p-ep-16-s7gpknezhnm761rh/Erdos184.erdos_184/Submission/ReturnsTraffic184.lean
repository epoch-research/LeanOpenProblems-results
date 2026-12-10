import Submission.ReturnsGaps184
import Submission.ReadyWord184

/-! # Accounting for physical edges

Every edge has an occurrence-level owner (arm, hop or cluster job). Arms
touch active vertices; link edges use only link colors or exceptional hubs;
router edges are passive and touch a nonexceptional routing color. These
tests separate the three kinds globally, not just within one palette. -/
namespace EG184.Returning
noncomputable section
set_option linter.style.openClassical false
open scoped Classical
open Finset
universe u
variable {V : Type u} {t : ℕ} {J : Scene V t} {B : Smooth J} {P : Painted J B}
  {F : Fans J B P} {D : Ready F} {R : Sketch D}

private theorem link_subset (L : Links R) (j : Pos R) : linkEdges (L.link j) ⊆ J.E := by
  intro e he
  have f := link_facts L j
  rcases mem_insert.mp he with rfl | he
  · exact f.edge₁
  · exact mem_singleton.mp he ▸ f.edge₂

private theorem link_vertex (L : Links R) (j : Pos R) {e : Sym2 V} (he : e ∈ linkEdges (L.link j))
    {x : V} (hx : x ∈ e) : LinkBand P (rib D j.1).side x := by
  have f := link_facts L j
  simp only [linkEdges,mem_insert,mem_singleton] at he
  rcases he with rfl | rfl
  · rcases Sym2.mem_iff.mp hx with rfl | rfl
    · exact f.band₁
    · exact f.band₂
  · rcases Sym2.mem_iff.mp hx with rfl | rfl
    · exact f.band₂
    · exact f.band₃

variable {L : Links R} {T : EndpointAssignment D} (S : Service L T)

private theorem job_inactive (q : Job R) {e : Sym2 V} (he : e ∈ edgeListSet (S.path q)) {x : V} (hx : x ∈ e) :
    x ∉ active J B.Z P.col := by
  obtain ⟨⟨a,b⟩,rfl⟩ := e.exists_rep
  obtain ⟨ha,hb,_⟩ := (S.routed q).on_passive a b he
  rcases Sym2.mem_iff.mp hx with rfl | rfl
  · exact (mem_sdiff.mp (mem_inter.mp ha).2).2
  · exact (mem_sdiff.mp (mem_inter.mp hb).2).2

private theorem job_palette (q : Job R) {e : Sym2 V} (he : e ∈ edgeListSet (S.path q)) :
    ∃ v ∈ e, v ∈ palette P (rib D (gapOf q).1).side \ B.Z := by
  obtain ⟨⟨a,b⟩,rfl⟩ := e.exists_rep
  rcases (S.routed q).palette_edge a b he with h | h
  · exact ⟨_,Sym2.mem_mk_left ..,h.1⟩
  · exact ⟨_,Sym2.mem_mk_right ..,h.1⟩

inductive Segment (R : Sketch D) where
  | arm (o : D.EndIndex)
  | link (j : Pos R)
  | job (q : Job R)

def Segment.owner : Segment R → Idx D
  | .arm o => o.1
  | .link j => j.1
  | .job q => (gapOf q).1

def segEdges : Segment R → Finset (Sym2 V)
  | .arm o => {T.arm o}
  | .link j => linkEdges (L.link j)
  | .job q => edgeListSet (S.path q)

theorem seg_sub (s : Segment R) : segEdges S s ⊆ J.E := by
  cases s with
  | arm o => exact singleton_subset_iff.mpr (F.reserve_subset (T.arm_mem_reserve o))
  | link j => exact link_subset L j
  | job q => exact (S.routed q).edges

private theorem not_main_of_inactive {e : Sym2 V} (h : ∀ x ∈ e, x ∉ active J B.Z P.col) : e ∉ mainEdges F := by
  intro he
  obtain ⟨x,hx,hin⟩ := (mem_filter.mp he).2
  exact h x hin hx

theorem seg_skip (s : Segment R) : Disjoint (segEdges S s) (mainEdges F) := by
  apply disjoint_left.mpr; intro e he
  cases s with
  | arm o =>
    have h : e = T.arm o := mem_singleton.mp he
    exact fun hm => (mem_sdiff.mp (mem_filter.mp hm).1).2 (h ▸ T.arm_mem_reserve o)
  | link j => exact not_main_of_inactive fun _ hx => band_inactive (link_vertex L j he hx)
  | job q => exact not_main_of_inactive fun _ hx => job_inactive S q he hx

private theorem arm_link (T : EndpointAssignment D) (L : Links R) (o : D.EndIndex) (j : Pos R) :
    Disjoint {T.arm o} (linkEdges (L.link j)) := by
  apply disjoint_singleton_left.mpr; intro he
  exact band_inactive (link_vertex L j he (Sym2.mem_mk_left ..)) (D.endVertex_active o)

private theorem arm_job (o : D.EndIndex) (q : Job R) : Disjoint {T.arm o} (edgeListSet (S.path q)) := by
  apply disjoint_singleton_left.mpr; intro he
  exact job_inactive S q he (Sym2.mem_mk_left ..) (D.endVertex_active o)

private theorem link_job (j : Pos R) (q : Job R) : Disjoint (linkEdges (L.link j)) (edgeListSet (S.path q)) := by
  apply disjoint_left.mpr; intro e hl hr
  obtain ⟨x,hxe,hx⟩ := job_palette S q hr
  exact band_not_palette (link_vertex L j hl hxe) _ hx

theorem seg_disj : Pairwise fun a b : Segment R => Disjoint (segEdges S a) (segEdges S b) := by
  rintro (o | j | q) (o' | j' | q') hn
  · apply disjoint_singleton_left.mpr
    exact fun he => hn (congrArg Segment.arm (T.arms_injective (mem_singleton.mp he)))
  · exact arm_link T L o j'
  · exact arm_job S o q'
  · exact (arm_link T L o' j).symm
  · exact L.disj fun h => hn (congrArg Segment.link h)
  · exact link_job S j q'
  · exact (arm_job S o' q).symm
  · exact (link_job S j' q).symm
  · exact S.disj fun h => hn (congrArg Segment.job h)

theorem seg_inter (s : Segment R) {e : Sym2 V} (he : e ∈ segEdges S s) {x : V} (hx : x ∈ e)
    (hm : x ∈ (rib D s.owner).word) : x = (rib D s.owner).start ∨ x = (rib D s.owner).stop := by
  cases s with
  | arm o =>
    obtain rfl : e = T.arm o := mem_singleton.mp he
    rcases Sym2.mem_iff.mp hx with rfl | rfl
    · obtain ⟨i,b⟩ := o
      cases b
      · exact Or.inl rfl
      · exact Or.inr rfl
    · exact (palette_clear (i := o.1) (tip_palette T o) hm).elim
  | link j => exact (band_clear j (link_vertex L j he hx) hm).elim
  | job q =>
    obtain ⟨⟨a,b⟩,rfl⟩ := e.exists_rep
    obtain ⟨ha,hb⟩ := Readying.end_mem_word (w := S.path q) he
    rcases Sym2.mem_iff.mp hx with rfl | rfl
    · exact (S.clear q ha hm).elim
    · exact (S.clear q hb hm).elim

/-- Taking the union for one ribbon forgets individual edge ownership, but
retains disjointness across ribbons. -/
def track (i : Idx D) : Set (Sym2 V) := {e | ∃ s : Segment R, s.owner = i ∧ e ∈ segEdges S s}

theorem track_sub (i : Idx D) {e : Sym2 V} (he : e ∈ track S i) : e ∈ J.E := by
  obtain ⟨s,_,hs⟩ := he; exact seg_sub S s hs

theorem track_skip (i : Idx D) {e : Sym2 V} (he : e ∈ track S i) : e ∉ mainEdges F := by
  obtain ⟨s,_,hs⟩ := he; exact disjoint_left.mp (seg_skip S s) hs

theorem track_disj : Pairwise fun i j : Idx D => Disjoint (track S i) (track S j) := by
  intro i j hne
  apply Set.disjoint_left.mpr
  rintro e ⟨a,ha,hea⟩ ⟨b,hb,heb⟩
  exact disjoint_left.mp (seg_disj S (fun h => hne (ha.symm.trans ((congrArg Segment.owner h).trans hb)))) hea heb

theorem track_inter (i : Idx D) {e : Sym2 V} (he : e ∈ track S i) {x : V} (hx : x ∈ e)
    (hm : x ∈ (rib D i).word) : x = (rib D i).start ∨ x = (rib D i).stop := by
  obtain ⟨s,rfl,hs⟩ := he
  exact seg_inter S s hs hx hm

end
end EG184.Returning
