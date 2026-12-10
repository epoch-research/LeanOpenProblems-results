import Submission.RoughPairs184
import Submission.RoughCover184

/-! A graph band is cut out from `mainEdges`, not from the entire scene.
Its two sides are either identical (internal edges) or disjoint (bipartite
edges). In either case a linear simple-path partition can be paired. -/
namespace EG184.RoughBuild
set_option linter.style.openClassical false
open scoped Classical
universe u
variable {V : Type u} {t : ℕ} {J : Scene V t} {B : Smooth J} {P : Painted J B}

noncomputable def bandEdges (E : Finset (Sym2 V)) (L R : Finset V) :=
  E.filter fun e => ∃ x ∈ L, ∃ y ∈ R, e = s(x,y)

theorem mem_band {E : Finset (Sym2 V)} {L R : Finset V} {x y : V} :
    s(x,y) ∈ bandEdges E L R ↔ s(x,y) ∈ E ∧ Cross L R x y := by
  classical
  rw [bandEdges, Finset.mem_filter]; apply and_congr_right; intro _
  constructor
  · rintro ⟨a,ha,b,hb,he⟩
    rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact Or.inl ⟨ha,hb⟩
    · exact Or.inr ⟨ha,hb⟩
  · rintro (⟨hx,hy⟩ | ⟨hy,hx⟩)
    · exact ⟨x,hx,y,hy,rfl⟩
    · exact ⟨y,hy,x,hx,Sym2.eq_swap⟩

/-- Vertex conditions on both sides that will certify the ribbon. -/
structure BandOK (P : Painted J B) (flag : Option Bool) (L R : Finset V) : Prop where
  shape : L = R ∨ Disjoint L R
  anchors : L ⊆ active J B.Z P.col
  reg : ∀ g, flag = some g → ∀ v ∈ L ∪ R, v ∉ B.Z ∧ P.col v ≠ Mcol g ∧ P.col v ≠ Ycol g
  centers : flag = none → R ⊆ B.Z
  cell : flag = none → ∀ x ∈ L, ∀ y ∈ L, J.cell x = J.cell y

theorem main_sub (F : Fans J B P) : mainEdges F ⊆ J.E := fun _ he =>
  (Finset.mem_sdiff.mp (Finset.mem_filter.mp he).1).1

private theorem ribbon_ok {F : Fans J B P} {flag : Option Bool} {L R : Finset V}
    (h : BandOK P flag L R) {q : Ribbon V} (hq : q.flag = flag) (hr : q.run ≠ [])
    (hn : q.word.Nodup) (he : q.edges ⊆ mainEdges F) (hx : q.start ∈ L)
    (hm : ∀ a ∈ q.run, a.1 ∈ R ∧ a.2 ∈ L) : RibbonOK F q := by
  have hanc : ∀ x ∈ q.anchors, x ∈ L := by
    intro x hx'
    rcases List.mem_cons.mp hx' with rfl | hy
    · exact hx
    · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hy
      exact (hm _ ha).2
  refine ⟨hr,hn,fun x ha => h.anchors (hanc x ha),he,?_,?_⟩
  · intro g hg v hv
    apply h.reg g (hq ▸ hg) v
    rcases List.mem_cons.mp hv with rfl | hv
    · exact Finset.mem_union_left _ hx
    · obtain ⟨a,ha,hva⟩ := List.mem_flatMap.mp hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hva
      rcases hva with rfl | rfl
      · exact Finset.mem_union_right _ (hm _ ha).1
      · exact Finset.mem_union_left _ (hm _ ha).2
  · intro hf
    exact ⟨fun a ha => h.centers (hq ▸ hf) (hm _ ha).1,
      fun x ha => h.cell (hq ▸ hf) x (hanc x ha) _ hx⟩

/-- Convert an entire band into a partial cover, paying twice its order. -/
theorem cover_band (F : Fans J B P) {L R : Finset V} {flag : Option Bool}
    (h : BandOK P flag L R) :
    Covered F (bandEdges (mainEdges F) L R) (2 * (L ∪ R).card) := by
  classical
  let E := bandEdges (mainEdges F) L R
  have crossE : ∀ x y, s(x,y) ∈ E → Cross L R x y := fun _ _ he => (mem_band.mp he).2
  have onE : On E (L ∪ R) := by
    intro x y he
    have hne := (J.onE x y (main_sub F (mem_band.mp he).1)).2.2
    rcases crossE x y he with ⟨hx,hy⟩ | ⟨hy,hx⟩
    · exact ⟨Finset.mem_union_left _ hx, Finset.mem_union_right _ hy, hne⟩
    · exact ⟨Finset.mem_union_right _ hx, Finset.mem_union_left _ hy, hne⟩
  obtain ⟨ps,hps,hd,heq,hlen⟩ := linear_paths_two (L ∪ R) E onE
  rw [← show used (ps.map edgeListSet) = bandEdges (mainEdges F) L R from heq]
  apply (covered_list ps hd ?_).weaken hlen
  intro p hp
  have hsub : edgeListSet p ⊆ E := by
    rw [← heq]; intro e he
    exact Finset.mem_biUnion.mpr ⟨_,List.mem_toFinset.mpr (List.mem_map_of_mem hp),he⟩
  obtain ⟨q,D,hflag,hw,hx,hm,hE,hD⟩ := pair_path flag h.shape crossE p (hps p hp).2.1 hsub
  apply covered_one q _ D _ hE hD
  intro hr
  apply ribbon_ok h hflag hr (hw.nodup (hps p hp).1) _ hx hm
  intro e he
  have hep : e ∈ edgeListSet p := hE ▸ Finset.mem_union_left _ he
  exact (Finset.mem_filter.mp (hsub hep)).1

end EG184.RoughBuild
