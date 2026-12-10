import Submission.Light.PSEdges
import Submission.Algebraic.BCFold

/-! The finite support of the actual page, labelled with the two summands
of `BC.Vertex`. The numbering inside either summand is immaterial. -/
namespace PP.PB
open Finset SimpleGraph PL
noncomputable section
open Classical

abbrev Vtx (T : Page) := BC.Vertex T.roots.card T.interiors.card

def number (S : Finset Pos) : S ≃ Fin S.card := Fintype.equivFinOfCardEq (Fintype.card_coe S)

def pos (T : Page) : Vtx T → Pos
  | .inl r => ((number T.roots).symm r).val
  | .inr v => ((number T.interiors).symm v).val

theorem pos_mem (T : Page) (x : Vtx T) : pos T x ∈ T.vertices := by
  cases x with
  | inl r => exact mem_union_left _ ((number T.roots).symm r).prop
  | inr v => exact mem_union_right _ ((number T.interiors).symm v).prop

theorem pos_root (T : Page) (r : Fin T.roots.card) : (pos T (.inl r)).Root :=
  memroots_root ((number T.roots).symm r).prop

theorem not_root_of_interior {T : Page} {x : Pos} (hx : x∈T.interiors) : ¬x.Root := by
  cases x <;> simp_all [Page.interiors]

theorem pos_nonroot (T : Page) (v : Fin T.interiors.card) : ¬(pos T (.inr v)).Root :=
  not_root_of_interior ((number T.interiors).symm v).prop

theorem pos_injective (T : Page) : Function.Injective (pos T) := by
  rintro (r|v) (s|w) eq
  · exact congrArg Sum.inl ((number T.roots).symm.injective (Subtype.ext eq))
  · exact (pos_nonroot T w (eq ▸ pos_root T r)).elim
  · exact (pos_nonroot T v (eq.symm ▸ pos_root T s)).elim
  · exact congrArg Sum.inr ((number T.interiors).symm.injective (Subtype.ext eq))

def label (T : Page) (x : Pos) (hx : x∈T.vertices) : Vtx T :=
  if h : x∈T.roots then .inl (number _ ⟨x,h⟩)
  else .inr (number _ ⟨x,(mem_union.mp hx).resolve_left h⟩)

@[simp] theorem pos_label (T : Page) (x : Pos) (hx : x∈T.vertices) : pos T (label T x hx)=x := by
  unfold label; split <;> simp [pos]

@[simp] theorem label_pos (T : Page) (v : Vtx T) : label T (pos T v) (pos_mem T v)=v :=
  pos_injective T (pos_label ..)

/-- The single labelled rooted template, with exactly the `PBase` edges. -/
def base (T : Page) : SimpleGraph (Vtx T) where
  Adj x y := Touch T (pos T x) (pos T y)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨by
    intro x h
    have e : (pos T x,pos T x)∈T.edges := h.elim id id
    have hh : depth T (pos T x)=depth T (pos T x)+1 := PS.depth_edge e
    omega⟩

/-- Encode a true ordered page edge as a graph edge. -/
def symEdge (T : Page) (e : T.edges) : Sym2 (Vtx T) :=
  s(label T e.val.1 (edge_ends e.prop).1, label T e.val.2 (edge_ends e.prop).2)

theorem symEdge_mem (T : Page) (e : T.edges) : symEdge T e ∈ (base T).edgeFinset := by
  apply mem_edgeFinset.mpr; apply Or.inl; simpa only [pos_label] using e.prop

theorem symEdge_injective (T : Page) : Function.Injective (symEdge T) := by
  intro e f he
  have eq := congrArg (Sym2.map (pos T)) he
  simp only [symEdge, Sym2.map_mk, pos_label, Sym2.eq_iff] at eq
  rcases eq with h|h
  · exact Subtype.ext (Prod.ext h.1 h.2)
  · have a := PS.depth_edge e.prop; have b := PS.depth_edge f.prop
    rw [h.1,h.2] at a; omega

theorem base_edges (T : Page) : (base T).edgeFinset = univ.image (symEdge T) := by
  ext e; induction e using Sym2.inductionOn with | _ x y => ?_
  constructor
  · intro h; rcases (mem_edgeFinset.mp h : (base T).Adj x y) with h|h
    · exact mem_image.mpr ⟨⟨_,h⟩,mem_univ _,by simp [symEdge]⟩
    · exact mem_image.mpr ⟨⟨_,h⟩,mem_univ _,by simp [symEdge,Sym2.eq_swap]⟩
  · intro h; obtain ⟨f,_,eq⟩ := mem_image.mp h; exact eq ▸ symEdge_mem T f

theorem base_edge_card {T : Page} (hk : 2≤T.k) (h : T.lo<T.hi) : (base T).edgeFinset.card=T.e := by
  rw [base_edges,card_image_of_injective _ (symEdge_injective _),card_univ,Fintype.card_coe,PS.page_edge_card hk h]

/-- The numbering gives an equivalence, not just an injection into positions. -/
def supportEquiv (T : Page) : Vtx T ≃ T.vertices where
  toFun v := ⟨pos T v,pos_mem T v⟩
  invFun x := label T x x.prop
  left_inv := label_pos T
  right_inv _ := Subtype.ext (pos_label ..)

theorem base_preconnected {T : Page} (hk : 2≤T.k) : (base T).Preconnected := by
  intro v w
  let D := T.vertices.filter fun x => ∃ u, pos T u=x ∧ (base T).Reachable v u
  have hv : pos T v∈D := mem_filter.mpr ⟨pos_mem T v,v,rfl,.rfl⟩
  have full : D=T.vertices := by
    by_contra hn
    obtain ⟨x,hx,hno,y,hy,hxy⟩ := linked_page hk D (filter_subset ..) ⟨_,hv⟩ hn
    obtain ⟨u,rfl,path⟩ := (mem_filter.mp hy).2
    have adj : (base T).Adj u (label T x hx) := by change Touch T _ _; simpa only [pos_label] using hxy
    exact hno (mem_filter.mpr ⟨hx,label T x hx,pos_label ..,path.trans adj.reachable⟩)
  have hw : pos T w∈D := full ▸ pos_mem T w
  obtain ⟨u,eq,path⟩ := (mem_filter.mp hw).2
  exact pos_injective T eq ▸ path

theorem base_tree {T : Page} (hk : 2≤T.k) (h : T.lo<T.hi) : (base T).IsTree := by
  let : Nonempty (Vtx T) := ⟨label T (.hub T.lo) ((has_hub ..).mpr (mem_Ico.mpr ⟨le_rfl,h⟩))⟩
  apply isTree_iff_connected_and_card.mpr
  refine ⟨⟨base_preconnected hk⟩,?_⟩
  rw [Nat.card_eq_fintype_card, ← edgeFinset_card, base_edge_card hk h, Nat.card_eq_fintype_card,
    Fintype.card_congr (supportEquiv T), Fintype.card_coe, size_page h (by omega)]

theorem roots_independent (T : Page) (r s : Fin T.roots.card) : ¬(base T).Adj (.inl r) (.inl s) := by
  have neg {e : Pos×Pos} (he : e∈T.edges) : ¬e.1.Root := by
    rcases mem_union.mp he with h|h
    · obtain ⟨i,_,rfl⟩ := mem_image.mp h; simp
    · obtain ⟨l,_,hs⟩ := mem_biUnion.mp h; obtain ⟨j,hj,rfl⟩ := mem_image.mp hs
      have ne := (mem_range.mp hj).ne; cases l <;> by_cases z : j=0 <;> simp [Link.atPos,ne,z]
  rintro (e|e); exacts [neg e (pos_root T r),neg e (pos_root T s)]

/-- The first edge of any link witnesses *both* nonroot colours. -/
theorem nonroot_edge {T : Page} (hk : 2≤T.k) (hp : 0<T.p) :
    ∃ i j : Fin T.interiors.card, (base T).Adj (.inr i) (.inr j) := by
  obtain ⟨l,hl⟩ : T.links.Nonempty := card_pos.mp ((card_links T).symm ▸ hp)
  have he : (l.start,Pos.mid l 1)∈T.edges := by
    have eq : (l.atPos T.k 0,l.atPos T.k (0+1))∈T.edges := mem_union_right _
      (mem_biUnion.mpr ⟨l,hl,mem_image_of_mem _ (mem_range.mpr (by omega))⟩)
    simpa [Link.atPos,show 1≠T.k by omega] using eq
  have ex {x : Pos} (hx : x∈T.vertices) (hn : ¬x.Root) : ∃ i, pos T (.inr i)=x := by
    have hh := pos_label T x hx
    cases hg : label T x hx with
    | inl r => rw [hg] at hh; exact (hn (hh ▸ pos_root T r)).elim
    | inr i => exact ⟨i,hg ▸ hh⟩
  obtain ⟨i,hi⟩ := ex (edge_ends he).1 (by cases l <;> simp)
  obtain ⟨j,hj⟩ := ex (edge_ends he).2 (by simp)
  exact ⟨i,j,Or.inl (by simpa only [hi,hj] using he)⟩

end
end PP.PB
