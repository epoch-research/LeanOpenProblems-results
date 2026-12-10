import Submission.Light.PLBlock
import Submission.Light.PLLeader

/-! # Identify the actual exteriors, edge partition and Q sizes -/
namespace PP.PL.Block
open Finset
noncomputable section
open Classical
variable {T : Page} (I : Block T)

lemma fromC {x} (hx : x∈I.C.vertices) : x∈I.M := I.qsub (plus_mem.mpr (Or.inr (plus_mem.mpr (Or.inr hx))))
lemma leftQ (hl : I.lc) : I.z∈I.Q := plus_mem.mpr (Or.inl ⟨hl,rfl⟩)
lemma rightQ (hr : I.rc) : I.y∈I.Q := plus_mem.mpr (Or.inr (plus_mem.mpr (Or.inl ⟨hr,rfl⟩)))
lemma leftM (hl : I.lc) : Pos.hub (I.a-1)∈I.M := plus_mem.mpr (Or.inl ⟨hl,rfl⟩)
lemma rightM (hr : I.rc) : Pos.hub I.b∈I.M := plus_mem.mpr (Or.inr (plus_mem.mpr (Or.inl ⟨hr,rfl⟩)))

theorem partition_edges (hk : T.k=2) : T.edges⊆I.outside∪I.inside := by
  have ha := I.lo; have hb := I.hi; have hab := I.pos
  have pass (e : Pos×Pos) (he : e∈T.edges) (hC : e∈I.C.edges) : e∈I.outside∪I.inside :=
    mem_union_right _ (mem_filter.mpr ⟨he,I.fromC (edge_ends hC).1,I.fromC (edge_ends hC).2⟩)
  have part {l} (hl : l∈T.links) : l∈I.L.links ∨ l∈I.R.links ∨ l∈I.C.links ∨ (I.lc ∧ l=.spine (I.a-1)) ∨ I.rc ∧ l=.spine (I.b-1) := by
    cases l <;> pp_unblock
  have ed (U : Page) {l : Link} (hl : l∈U.links) (s : ℕ) (hs : s<U.k) : (l.atPos U.k s,l.atPos U.k (s+1))∈U.edges :=
    mem_union_right _ (mem_biUnion.mpr ⟨l,hl,mem_image_of_mem _ (mem_range.mpr hs)⟩)
  have left (hl : I.lc) (s : ℕ) (hs : s≤T.k) : (Link.spine (I.a-1)).atPos T.k s∈I.M := by
    rcases (by omega : s=0 ∨ s=1 ∨ s=2) with rfl|rfl|rfl
    · exact I.leftM hl
    · simpa [hk,Link.atPos,z] using I.qsub (I.leftQ hl)
    · change T.lo<I.a at hl; simp only [hk,at_last _ (by decide : 0<2),Link.stop,Nat.sub_add_cancel (by omega : 1≤I.a)]
      exact I.fromC ((has_hub ..).mpr (mem_Ico.mpr ⟨le_rfl,I.pos⟩))
  have right (hr : I.rc) (s : ℕ) (hs : s≤T.k) : (Link.spine (I.b-1)).atPos T.k s∈I.M := by
    rcases (by omega : s=0 ∨ s=1 ∨ s=2) with rfl|rfl|rfl
    · apply I.fromC; apply (has_hub ..).mpr; apply mem_Ico.mpr; change I.a≤I.b-1 ∧ I.b-1<I.b; omega
    · simpa [hk,Link.atPos,y] using I.qsub (I.rightQ hr)
    · simpa [hk,Link.atPos,Nat.sub_add_cancel (by omega : 1≤I.b)] using I.rightM hr
  intro e he; rcases mem_union.mp he with hh|hh
  · obtain ⟨i,hi,rfl⟩ := mem_image.mp hh
    have ed (U : Page) (hi : i∈U.hubs) : (Pos.hub i,Pos.direct i)∈U.edges := mem_union_left _ (mem_image_of_mem _ hi)
    rcases (by simp_all [L,R,C,Page.hubs,Page.sub]; omega : i∈I.L.hubs ∨ i∈I.R.hubs ∨ i∈I.C.hubs) with hi|hi|hi
    · exact mem_union_left _ (mem_union_left _ (ed _ hi))
    · exact mem_union_left _ (mem_union_right _ (ed _ hi))
    · exact pass _ he (ed _ hi)
  · obtain ⟨l,hl,h'⟩ := mem_biUnion.mp hh; obtain ⟨s,hs,rfl⟩ := mem_image.mp h'; have slt : s<T.k := mem_range.mp hs
    rcases part hl with h|h|h|⟨a,rfl⟩|⟨a,rfl⟩
    · exact mem_union_left _ (mem_union_left _ (ed _ h s slt))
    · exact mem_union_left _ (mem_union_right _ (ed _ h s slt))
    · exact pass _ he (ed _ h s slt)
    · exact mem_union_right _ (mem_filter.mpr ⟨he,left a s (mem_range.mp hs).le,left a _ (mem_range.mp hs)⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨he,right a s (mem_range.mp hs).le,right a _ (mem_range.mp hs)⟩)

def middle (hk : T.k=2) : Middle T where
  O := I.O
  M := I.M
  X := I.X
  inside := I.inside
  outside := I.outside
  apart := I.apart
  rootX _ := I.xRoot
  pin := .direct I.a
  pinX := I.pinX
  pinT := I.pinT
  cover := I.cover hk
  allRoot := I.rootCover
  edges := I.partition_edges hk
  outer := by intro e he; rcases mem_union.mp he with he|he
              · exact ⟨mem_union_left _ (edge_ends he).1,mem_union_left _ (edge_ends he).2⟩
              · exact ⟨mem_union_right _ (edge_ends he).1,mem_union_right _ (edge_ends he).2⟩
  inner _ he := (mem_filter.mp he).2

def leftExt (hl : I.lc) : Exterior T := ⟨T.lo,I.a,le_rfl,hl,(I.pos.trans_le I.hi).le,Or.inr (I.pos.trans_le I.hi)⟩
def rightExt (hr : I.rc) : Exterior T := ⟨I.b,T.hi,I.lo.trans I.pos.le,hr,le_rfl,Or.inl (I.lo.trans_lt I.pos)⟩
lemma noLeft (hl : ¬I.lc) : I.L.vertices=∅ ∧ I.L.edges=∅ := by
  have he : I.a=T.lo := by have := I.lo; change ¬T.lo<I.a at hl; omega
  simp [L,he,Page.vertices,Page.interiors,Page.roots,Page.edges,Page.links,Page.hubs,Page.sub]
lemma noRight (hr : ¬I.rc) : I.R.vertices=∅ ∧ I.R.edges=∅ := by
  have he : I.b=T.hi := by have := I.hi; change ¬I.b<T.hi at hr; omega
  simp [R,he,Page.vertices,Page.interiors,Page.roots,Page.edges,Page.links,Page.hubs,Page.sub]
lemma notInQ (hl : I.lc) : Pos.hub (I.a-1)∉I.Q := by change T.lo<I.a at hl; pp_unblock
lemma notInQ' : Pos.hub I.b∉I.Q := by pp_unblock
lemma Msize : I.M.card=I.Q.card+(if I.lc then 1 else 0)+(if I.rc then 1 else 0) := by
  have he : I.a-1≠I.b := by have := I.pos; omega
  by_cases hl : I.lc <;> by_cases hr : I.rc <;> simp [M,plus,hl,hr,card_insert_of_notMem,he,I.notInQ,I.notInQ']

end
end PP.PL.Block
