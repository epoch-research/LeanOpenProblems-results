import Submission.CapClasses
import Submission.Encoding

/-!
# Compressing locked graphs to square-free bases

An edge of the quotient stands for an entire eight-by-eight rectangle. All
containments are ordinary (not necessarily induced). Closeness and locking are
measured in the input graph, before any incomplete rectangle is discarded.
-/

noncomputable section
namespace E713.CapQuot
open Finset SimpleGraph CapClasses

variable {V : Type*}

/-- Two distinct blocks are joined precisely when all their entries are edges. -/
def base (G : SimpleGraph V) (B : Finset (Finset V)) : SimpleGraph ↥B where
  Adj C D := C ≠ D ∧ Full G C.val D.val
  symm.symm _ _ h := ⟨h.1.symm, fun _ hx _ hz => (h.2 _ hz _ hx).symm⟩
  loopless.irrefl _ h := h.1 rfl

instance baseDecidableRel (G : SimpleGraph V) (B : Finset (Finset V)) :
    DecidableRel (base G B).Adj := fun _ _ => Classical.propDecidable _

lemma base_adj {G : SimpleGraph V} {B : Finset (Finset V)} {C D : ↥B} :
    (base G B).Adj C D ↔ C ≠ D ∧ Full G C.val D.val := Iff.rfl

/-- For nonempty blocks even the diagonal is correctly tested by `Full` alone. -/
lemma base_adj_iff_full {G : SimpleGraph V} {B : Finset (Finset V)}
    (h8 : ∀ C ∈ B, C.card = 8) {C D : ↥B} : (base G B).Adj C D ↔ Full G C.val D.val := by
  refine ⟨fun h => h.2, fun h => ⟨?_,h⟩⟩
  rintro rfl
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < C.val.card by rw [h8 _ C.prop]; decide)
  exact G.irrefl (h z hz z hz)

/-- Number the eight actual labels of a block. -/
def labelAt {B : Finset (Finset V)} (h8 : ∀ C ∈ B, C.card = 8) (C : ↥B) : Fin 8 ≃ ↥C.val :=
  (Fintype.equivFinOfCardEq (by simpa only [Fintype.card_coe] using h8 C.val C.prop)).symm

private lemma block_eq {B : Finset (Finset V)} (ha : (B : Set (Finset V)).PairwiseDisjoint id)
    {C D : ↥B} {z : V} (hz : z ∈ C.val) (hz' : z ∈ D.val) : C = D := by
  apply Subtype.ext
  by_contra hn
  exact disjoint_left.mp (ha C.prop D.prop hn) hz hz'

/-- The clone sits inside the host on exactly the original labels of the blocks. -/
def cloneCopy (G : SimpleGraph V) {B : Finset (Finset V)}
    (ha : (B : Set (Finset V)).PairwiseDisjoint id) (h8 : ∀ C ∈ B, C.card = 8) :
    Copy (eightClone (base G B)) G where
  toHom := {
    toFun := fun p => (labelAt h8 p.1 p.2).val
    map_rel' := fun {p q} h => h.2 _ (labelAt h8 p.1 p.2).prop _ (labelAt h8 q.1 q.2).prop }
  injective' := by
    rintro ⟨C,i⟩ ⟨D,j⟩ he
    change (labelAt h8 C i).val = (labelAt h8 D j).val at he
    obtain rfl := block_eq ha (labelAt h8 C i).prop (he ▸ (labelAt h8 D j).prop)
    exact Prod.ext rfl ((labelAt h8 C).injective (Subtype.ext he))

theorem clone_contained (G : SimpleGraph V) {B : Finset (Finset V)}
    (ha : (B : Set (Finset V)).PairwiseDisjoint id) (h8 : ∀ C ∈ B, C.card = 8) :
    eightClone (base G B) ⊑ G := ⟨cloneCopy G ha h8⟩

/-- The copy is not just an abstract graph of the right size: its oriented
edges, on their actual labels, are exactly the `Kept` pairs of the certificate. -/
theorem kept_iff_cloneCopy (G : SimpleGraph V) {B : Finset (Finset V)}
    (ha : (B : Set (Finset V)).PairwiseDisjoint id) (h8 : ∀ C ∈ B, C.card = 8) {v x : V} :
    Kept G B v x ↔ ∃ p q, (eightClone (base G B)).Adj p q ∧
      cloneCopy G ha h8 p = v ∧ cloneCopy G ha h8 q = x := by
  constructor
  · rintro ⟨C,hC,D,hD,hn,hv,hx,hf⟩
    let C' : ↥B := ⟨C,hC⟩
    let D' : ↥B := ⟨D,hD⟩
    refine ⟨(C',(labelAt h8 C').symm ⟨v,hv⟩),(D',(labelAt h8 D').symm ⟨x,hx⟩),
      ⟨fun e => hn (congrArg Subtype.val e),hf⟩,?_,?_⟩
    · exact congrArg Subtype.val ((labelAt h8 C').apply_symm_apply _)
    · exact congrArg Subtype.val ((labelAt h8 D').apply_symm_apply _)
  · rintro ⟨⟨C,i⟩,⟨D,j⟩,hab,rfl,rfl⟩
    exact ⟨C.val,C.prop,D.val,D.prop,fun e => hab.1 (Subtype.ext e),
      (labelAt h8 C i).prop,(labelAt h8 D j).prop,hab.2⟩

/-- Each unordered base edge gives exactly 64 unordered clone edges. -/
theorem eightClone_edges {W : Type*} [Fintype W] (F : SimpleGraph W) [DecidableRel F.Adj] : (eightClone F).edgeFinset.card = 64*F.edgeFinset.card := by
  classical
  have h (v : W × Fin 8) : (eightClone F).degree v = 8*F.degree v.1 := by
    have hn : (eightClone F).neighborFinset v = F.neighborFinset v.1 ×ˢ (univ : Finset (Fin 8)) := by
      ext ⟨w,i⟩; simp [eightClone]
    rw [← card_neighborFinset_eq_degree,hn,card_product]; simp [mul_comm]
  have hh := (eightClone F).sum_degrees_eq_twice_card_edges
  simp_rw [h] at hh
  rw [Fintype.sum_prod_type] at hh
  change (∑ v : W, ∑ _i : Fin 8, 8*F.degree v) = _ at hh
  have hk (v : W) : (∑ _i : Fin 8, 8*F.degree v) = 64*F.degree v := by simp; ring
  simp_rw [hk] at hh
  rw [← mul_sum, F.sum_degrees_eq_twice_card_edges] at hh
  omega

variable [DecidableEq V] (G : SimpleGraph V)

/-- A full `16 × 15` rectangle already supplies the entire fourteen-page
book on `ru`, after reserving a second label `s` on the root side. -/
theorem book_of_full {L R : Finset V} (hfull : Full G L R) (hL : 16 ≤ L.card) (hR : 15 ≤ R.card)
    {r s u : V} (hr : r ∈ L) (hs : s ∈ L) (hrs : r ≠ s) (hu : u ∈ R) :
    ∃ b : CapLock.Book G r, b.hub = u ∧ s ∉ b.offRoot := by
  have hLR {v w : V} (hv : v ∈ L) (hw : w ∈ R) : v ≠ w := (hfull _ hv _ hw).ne
  let X := R.erase u
  let Y := (L.erase r).erase s
  have hX : 14 ≤ X.card := by dsimp [X]; rw [card_erase_of_mem hu]; omega
  have hY : 14 ≤ Y.card := by
    dsimp [Y]; rw [card_erase_of_mem (mem_erase.mpr ⟨hrs.symm,hs⟩),card_erase_of_mem hr]; omega
  obtain ⟨f⟩ : Nonempty (Fin 14 ↪ ↥X) := Function.Embedding.nonempty_of_card_le (by simpa using hX)
  obtain ⟨g⟩ : Nonempty (Fin 14 ↪ ↥Y) := Function.Embedding.nonempty_of_card_le (by simpa using hY)
  let x (i : Fin 14) := (f i).val
  let y (i : Fin 14) := (g i).val
  have hx (i) : x i ≠ u ∧ x i ∈ R := mem_erase.mp (f i).prop
  have hy (i) : y i ≠ s ∧ y i ≠ r ∧ y i ∈ L :=
    ⟨(mem_erase.mp (g i).prop).1,mem_erase.mp (mem_erase.mp (g i).prop).2⟩
  have hxi : Function.Injective x := Subtype.val_injective.comp f.injective
  have hyi : Function.Injective y := Subtype.val_injective.comp g.injective
  let p (i : Fin 14) := (x i,y i)
  have ep {i : Fin 14} {v : V} : v ∈ CapLock.ends (p i) ↔ v = x i ∨ v = y i := by simp [CapLock.ends,p]
  have hp (i) : CapLock.Page G r u (p i) := by
    refine ⟨hfull _ hr _ (hx i).2, (hfull _ (hy i).2.2 _ (hx i).2).symm, hfull _ (hy i).2.2 _ hu, ?_, ?_⟩
    · exact fun h => (ep.mp h).elim (hLR hr (hx i).2) (hy i).2.1.symm
    · exact fun h => (ep.mp h).elim (hx i).1.symm (hLR (hy i).2.2 hu).symm
  have hd {i j : Fin 14} (hn : i ≠ j) : Disjoint (CapLock.ends (p i)) (CapLock.ends (p j)) := by
    apply Finset.disjoint_left.mpr; intro v hi hj
    rcases ep.mp hi with rfl | rfl <;> rcases ep.mp hj with he | he
    · exact hn (hxi he)
    · exact hLR (hy j).2.2 (hx i).2 he.symm
    · exact hLR (hy i).2.2 (hx j).2 he
    · exact hn (hyi he)
  have hpi : Function.Injective p := fun _ _ he => hxi (congrArg Prod.fst he)
  have hres : s ∉ insert u ((univ.image p).biUnion CapLock.ends) := by
    simp only [mem_insert, mem_biUnion, not_or, not_exists, not_and]
    refine ⟨hLR hs hu, fun q hq hq' => ?_⟩
    obtain ⟨i,_,rfl⟩ := mem_image.mp hq
    exact (ep.mp hq').elim (hLR hs (hx i).2) (hy i).1.symm
  let b : CapLock.Book G r := {
    hub := u, pages := univ.image p, spine := hfull _ hr _ hu
    page := by rintro q hq; obtain ⟨i,_,rfl⟩ := mem_image.mp hq; exact hp i
    apart := by
      rintro q hq q' hq' hn
      obtain ⟨i,_,rfl⟩ := mem_image.mp hq; obtain ⟨j,_,rfl⟩ := mem_image.mp hq'
      exact hd fun he => hn (congrArg p he)
    card := by rw [card_image_of_injective _ hpi]; simp }
  exact ⟨b,rfl,hres⟩

/-- A base square gives two unions of opposite blocks with **all** cross
edges present. Two close siblings on the first side then contradict locking. -/
theorem base_sqFree [Fintype V] [DecidableRel G.Adj] {K : ℕ} (hl : CapLock.Locked G K)
    {B : Finset (Finset V)} (ha : (B : Set (Finset V)).PairwiseDisjoint id)
    (h8 : ∀ C ∈ B, C.card = 8)
    (hcl : ∀ C ∈ B, ∀ v ∈ C, ∀ z ∈ C, v ≠ z → CapLock.Close G K v z) : SqFree (base G B) := by
  intro a b c d hab hbc hcd hda
  by_contra! hn
  have hac : a.val ≠ c.val := fun e => hn.1 (Subtype.ext e)
  have hbd : b.val ≠ d.val := fun e => hn.2 (Subtype.ext e)
  have hL : (a.val ∪ c.val).card = 16 := by
    rw [card_union_of_disjoint (show Disjoint a.val c.val from ha a.prop c.prop hac),h8 _ a.prop,h8 _ c.prop]
  have hR : (b.val ∪ d.val).card = 16 := by
    rw [card_union_of_disjoint (show Disjoint b.val d.val from ha b.prop d.prop hbd),h8 _ b.prop,h8 _ d.prop]
  have hfull : Full G (a.val ∪ c.val) (b.val ∪ d.val) := by
    intro v hv w hw
    rcases mem_union.mp hv with hv | hv <;> rcases mem_union.mp hw with hw | hw
    · exact hab.2 _ hv _ hw
    · exact (hda.2 _ hw _ hv).symm
    · exact (hbc.2 _ hw _ hv).symm
    · exact hcd.2 _ hv _ hw
  let r := labelAt h8 a 0
  let s := labelAt h8 a 1
  let u := labelAt h8 b 0
  have hrs : r.val ≠ s.val := fun e => (by decide : (0 : Fin 8) ≠ 1) ((labelAt h8 a).injective (Subtype.ext e))
  obtain ⟨bk,_,hb⟩ := book_of_full G hfull hL.ge (by omega) (mem_union_left _ r.prop)
    (mem_union_left _ s.prop) hrs (mem_union_left _ u.prop)
  exact hb (hl _ _ (hcl _ a.prop _ r.prop _ s.prop hrs) bk)

section Counts
variable [Fintype V] [DecidableRel G.Adj] {B : Finset (Finset V)}

/-- The order accounting includes uncovered labels, even if they are isolated. -/
theorem order_accounting (ha : (B : Set (Finset V)).PairwiseDisjoint id) (h8 : ∀ C ∈ B, C.card = 8) :
    ((univ : Finset V) \ covered B).card + 8*B.card = Fintype.card V := by
  have hc : (covered B).card = 8*B.card := by
    unfold covered
    rw [card_biUnion ha, sum_congr rfl (fun C hC => show (id C).card = 8 from h8 C hC)]
    simp [mul_comm]
  simpa only [hc,card_univ] using card_sdiff_add_card_eq_card (subset_univ (covered B))

omit [DecidableEq V] in
private lemma twice_edges (H : SimpleGraph V) [DecidableRel H.Adj] :
    2 * H.edgeFinset.card = (univ.filter fun p : V × V => H.Adj p.1 p.2).card := H.two_mul_card_edgeFinset

/-- Exact directed-edge accounting: the omitted arcs in the class certificate
are exactly the difference between the host and the embedded clone. -/
theorem edge_accounting (ha : (B : Set (Finset V)).PairwiseDisjoint id) (h8 : ∀ C ∈ B, C.card = 8) :
    2*G.edgeFinset.card = 128*(base G B).edgeFinset.card + (dropArcs G B).card := by
  let A := univ.filter fun p : ↥B × ↥B => (base G B).Adj p.1 p.2
  let R (p : ↥B × ↥B) := p.1.val ×ˢ p.2.val
  have hA : A.card = 2*(base G B).edgeFinset.card := (twice_edges _).symm
  have hR {v x : V} : (v,x) ∈ A.biUnion R ↔ Kept G B v x := by
    constructor
    · intro h
      obtain ⟨⟨C,D⟩,hp,hm⟩ := mem_biUnion.mp h
      obtain ⟨hn,hfull⟩ := (mem_filter.mp hp).2
      obtain ⟨hv,hx⟩ := mem_product.mp hm
      exact ⟨C.val,C.prop,D.val,D.prop,fun e => hn (Subtype.ext e),hv,hx,hfull⟩
    · rintro ⟨C,hC,D,hD,hn,hv,hx,hfull⟩
      let p : ↥B × ↥B := (⟨C,hC⟩,⟨D,hD⟩)
      exact mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨mem_univ _,fun e => hn (congrArg Subtype.val e),hfull⟩,
        mem_product.mpr ⟨hv,hx⟩⟩
  have hRd : (A : Set (↥B × ↥B)).PairwiseDisjoint R := by
    rintro ⟨C,D⟩ _ ⟨C',D'⟩ _ hn
    apply Finset.disjoint_left.mpr; rintro ⟨v,x⟩ hp hq
    obtain ⟨hC,hD⟩ := mem_product.mp hp; obtain ⟨hC',hD'⟩ := mem_product.mp hq
    exact hn (Prod.ext (block_eq ha hC hC') (block_eq ha hD hD'))
  have hc (p : ↥B × ↥B) (_ : p ∈ A) : (R p).card = 64 := by simp [R, h8 _ p.1.prop, h8 _ p.2.prop]
  have hcnt : (A.biUnion R).card = 128*(base G B).edgeFinset.card := by
    rw [card_biUnion hRd, sum_congr rfl hc]; simp [hA]; ring
  have hpart : (univ.filter fun p : V × V => G.Adj p.1 p.2) = A.biUnion R ∪ dropArcs G B := by
    ext ⟨v,x⟩
    simp only [mem_filter,mem_univ,true_and,mem_union,hR,mem_dropArcs]
    have hkept : Kept G B v x → G.Adj v x := fun ⟨_,_,_,_,_,hv,hx,hf⟩ => hf _ hv _ hx
    tauto
  have hd : Disjoint (A.biUnion R) (dropArcs G B) := Finset.disjoint_left.mpr <| by
    rintro ⟨v,x⟩ hm hl; exact ((mem_dropArcs G).mp hl).2 (hR.mp hm)
  rw [twice_edges, hpart, card_union_of_disjoint hd, hcnt]

theorem clone_edge_accounting (ha : (B : Set (Finset V)).PairwiseDisjoint id) (h8 : ∀ C ∈ B, C.card = 8) :
    2*G.edgeFinset.card = 2*(eightClone (base G B)).edgeFinset.card + (dropArcs G B).card := by
  rw [edge_accounting G ha h8,eightClone_edges]; ring

open scoped Classical in
/-- An original directed edge with both labels covered, whose **source**
block is not fully joined to the target label. Internal arcs are included. -/
def badArcs (B : Finset (Finset V)) : Finset (V × V) := univ.filter fun p =>
  G.Adj p.1 p.2 ∧ p.2 ∈ covered B ∧ ∃ C ∈ B, p.1 ∈ C ∧ ∃ z ∈ C, ¬ G.Adj z p.2

@[simp] lemma mem_badArcs {v x : V} : (v,x) ∈ badArcs G B ↔
    G.Adj v x ∧ x ∈ covered B ∧ ∃ C ∈ B, v ∈ C ∧ ∃ z ∈ C, ¬ G.Adj z x := by simp [badArcs]

/-- Looplessness makes every internal edge a bad arc in each orientation. -/
lemma mem_badArcs_of_same {C : Finset V} (hC : C ∈ B) {v x : V} (hv : v ∈ C) (hx : x ∈ C)
    (he : G.Adj v x) : (v,x) ∈ badArcs G B :=
  (mem_badArcs G).mpr ⟨he,mem_biUnion.mpr ⟨C,hC,hx⟩,C,hC,hv,x,hx,G.loopless.irrefl x⟩

private def owner (B : Finset (Finset V)) (v : V) : Finset V :=
  if h : v ∈ covered B then (mem_biUnion.mp h).choose else ∅

omit [Fintype V] in
private lemma owner_spec {v : V} (hv : v ∈ covered B) : owner B v ∈ B ∧ v ∈ owner B v := by
  simpa only [owner,dif_pos hv,id_eq] using (mem_biUnion.mp hv).choose_spec

omit [Fintype V] in
private lemma owner_eq (ha : (B : Set (Finset V)).PairwiseDisjoint id) {C : Finset V} (hC : C ∈ B)
    {v : V} (hv : v ∈ C) : owner B v = C := by
  have ho := owner_spec (show v ∈ covered B from mem_biUnion.mpr ⟨C,hC,hv⟩)
  exact congrArg Subtype.val (block_eq (C := ⟨_,ho.1⟩) (D := ⟨C,hC⟩) ha ho.2 hv)

/-- The two orientations of a label rectangle. -/
private def rect (B : Finset (Finset V)) (p : V × V) : Finset (V × V) :=
  owner B p.1 ×ˢ owner B p.2 ∪ owner B p.2 ×ˢ owner B p.1

private lemma incomplete_witness (ha : (B : Set (Finset V)).PairwiseDisjoint id) {v x : V}
    (hv : v ∈ covered B) (hx : x ∈ covered B) (he : G.Adj v x) (hl : ¬ Kept G B v x) :
    (v,x) ∈ (badArcs G B).biUnion (rect B) := by
  obtain ⟨C,hC,hvC⟩ := mem_biUnion.mp hv
  obtain ⟨D,hD,hxD⟩ := mem_biUnion.mp hx
  change v ∈ C at hvC; change x ∈ D at hxD
  by_cases hcol : ∀ z ∈ C, G.Adj z x
  · have hnot : ¬ Full G C D := fun h => hl ⟨C,hC,D,hD,fun e => G.irrefl (h _ hvC _ (e ▸ hvC)),hvC,hxD,h⟩
    obtain ⟨z,hz,w,hw,hn⟩ : ∃ z ∈ C, ∃ w ∈ D, ¬ G.Adj z w := by simpa [Full] using hnot
    have hz' : z ∈ covered B := mem_biUnion.mpr ⟨C,hC,hz⟩
    refine mem_biUnion.mpr ⟨(x,z),(mem_badArcs G).mpr ⟨(hcol z hz).symm,hz',D,hD,hxD,w,hw,fun a => hn a.symm⟩,?_⟩
    apply mem_union_right; apply mem_product.mpr
    simpa only [owner_eq ha hC hz,owner_eq ha hD hxD] using And.intro hvC hxD
  · obtain ⟨z,hz,hn⟩ : ∃ z ∈ C, ¬ G.Adj z x := by simpa using hcol
    refine mem_biUnion.mpr ⟨(v,x),(mem_badArcs G).mpr ⟨he,hx,C,hC,hvC,z,hz,hn⟩,?_⟩
    apply mem_union_left; apply mem_product.mpr
    simpa only [owner_eq ha hC hvC,owner_eq ha hD hxD] using And.intro hvC hxD

/-- Quantitative charging for *any* disjoint eight-block family. One endpoint
outside the partition costs its degree in each orientation; a bad incidence
pays for at most two `8 × 8` rectangles. No extra diagonal-block term is needed. -/
theorem dropArcs_le (ha : (B : Set (Finset V)).PairwiseDisjoint id) (h8 : ∀ C ∈ B, C.card = 8)
    {Δ : ℕ} (hd : ∀ v, G.degree v ≤ Δ) :
    (dropArcs G B).card ≤ 2*((univ \ covered B).card)*Δ + 128*(badArcs G B).card := by
  let S := (univ : Finset V) \ covered B
  let row (v : V) := ({v} : Finset V) ×ˢ G.neighborFinset v
  let O := S.biUnion row
  let I := (badArcs G B).biUnion (rect B)
  have hO : O.card ≤ S.card*Δ := card_biUnion_le_card_mul _ _ _ (fun v _ => by simpa [row] using hd v)
  have hI : I.card ≤ (badArcs G B).card*128 := by
    apply card_biUnion_le_card_mul; rintro ⟨v,x⟩ hp
    obtain ⟨_,hx,C,hC,hv,_⟩ := (mem_badArcs G).mp hp
    have hc := card_union_le (owner B v ×ˢ owner B x) (owner B x ×ˢ owner B v)
    simpa only [rect,card_product,h8 _ (owner_spec hx).1,h8 _ (owner_spec
        (show v ∈ covered B from mem_biUnion.mpr ⟨C,hC,hv⟩)).1] using hc
  have hout {v x : V} (hv : v ∉ covered B) (he : G.Adj v x) : (v,x) ∈ O := mem_biUnion.mpr
    ⟨v,mem_sdiff.mpr ⟨mem_univ _,hv⟩,mem_product.mpr ⟨mem_singleton_self _,(G.mem_neighborFinset ..).mpr he⟩⟩
  have hcover : dropArcs G B ⊆ (O ∪ O.image Prod.swap) ∪ I := by
    rintro ⟨v,x⟩ hp
    obtain ⟨he,hn⟩ := (mem_dropArcs G).mp hp
    by_cases hv : v ∈ covered B
    · by_cases hx : x ∈ covered B
      · exact mem_union_right _ (incomplete_witness G ha hv hx he hn)
      · exact mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨(x,v),hout hx he.symm,rfl⟩))
    · exact mem_union_left _ (mem_union_left _ (hout hv he))
  calc
    _ ≤ ((O ∪ O.image Prod.swap) ∪ I).card := card_le_card hcover
    _ ≤ (O.card+(O.image Prod.swap).card)+I.card := (card_union_le ..).trans (Nat.add_le_add_right (card_union_le ..) _)
    _ ≤ (S.card*Δ+S.card*Δ)+(badArcs G B).card*128 := Nat.add_le_add (Nat.add_le_add hO (card_image_le.trans hO)) hI
    _ = _ := by dsimp only [S]; ring

theorem edge_loss_le (ha : (B : Set (Finset V)).PairwiseDisjoint id) (h8 : ∀ C ∈ B, C.card = 8)
    {Δ : ℕ} (hd : ∀ v, G.degree v ≤ Δ) :
    2*G.edgeFinset.card - 128*(base G B).edgeFinset.card ≤
      2*((univ \ covered B).card)*Δ + 128*(badArcs G B).card := by
  rw [edge_accounting G ha h8, Nat.add_sub_cancel_left]
  exact dropArcs_le G ha h8 hd

/-- The same loss estimate with a real degree cap (in particular `A*√n`). -/
theorem edge_loss_le_real (ha : (B : Set (Finset V)).PairwiseDisjoint id) (h8 : ∀ C ∈ B, C.card = 8)
    {Δ : ℝ} (hΔ : 0 ≤ Δ) (hd : ∀ v, (G.degree v : ℝ) ≤ Δ) :
    2*(G.edgeFinset.card : ℝ) - 128*(base G B).edgeFinset.card ≤
      2*((univ \ covered B).card : ℝ)*Δ + 128*(badArcs G B).card := by
  have he : 2*(G.edgeFinset.card : ℝ) = 128*(base G B).edgeFinset.card + (dropArcs G B).card := by
    exact_mod_cast edge_accounting G ha h8
  have h : ((dropArcs G B).card : ℝ) ≤ 2*((univ \ covered B).card : ℝ)*(⌊Δ⌋₊ : ℝ) + 128*(badArcs G B).card := by
    exact_mod_cast dropArcs_le G ha h8 (fun v => Nat.le_floor (hd v))
  rw [he,add_sub_cancel_left]
  exact h.trans (add_le_add_left (mul_le_mul_of_nonneg_left (Nat.floor_le hΔ) (by positivity)) _)

/-- A certificate turns exact counting into a relative order estimate. -/
theorem order_bounds {K : ℕ} {ε : ℝ} (c : Certificate G K ε) :
    (1-ε)*(Fintype.card V : ℝ) ≤ 8*(c.B.card : ℝ) ∧ 8*c.B.card ≤ Fintype.card V := by
  have ho := order_accounting c.apart c.eight
  have hr : (((univ : Finset V) \ covered c.B).card : ℝ) + 8*(c.B.card : ℝ) = Fintype.card V := by exact_mod_cast ho
  exact ⟨by linarith only [hr,c.miss],by omega⟩

theorem loss_bound {K : ℕ} {ε : ℝ} (c : Certificate G K ε) :
    2*(G.edgeFinset.card : ℝ) - 128*(base G c.B).edgeFinset.card ≤
      ε*(Fintype.card V : ℝ)*Real.sqrt (Fintype.card V) := by
  have he : 2*(G.edgeFinset.card : ℝ) = 128*(base G c.B).edgeFinset.card + (dropArcs G c.B).card := by
    exact_mod_cast edge_accounting G c.apart c.eight
  linarith only [he,c.loss]

/-- From order `8m ≤ n` and a directed-edge loss at most `ε n√n`, the
coefficient `√8-δ` descends to `1-(δ+ε)/√8`. Multiplicative form avoids any
nonempty-order convention; the proof also handles negative lower bounds. -/
private theorem density_transfer {m n E L ε δ : ℝ} (hm : 0 ≤ m) (hsize : 8*m ≤ n) (hG : (Real.sqrt 8-δ)*n*Real.sqrt n ≤ L)
    (hloss : L-128*E ≤ ε*n*Real.sqrt n) (hE : 0 ≤ E) : (1-(δ+ε)/Real.sqrt 8)*m*Real.sqrt m ≤ 2*E := by
  have hr : 0 < Real.sqrt (8:ℝ) := by positivity
  have h1 : Real.sqrt 8 * Real.sqrt m ≤ Real.sqrt n := by
    simpa only [Real.sqrt_mul (by norm_num : 0 ≤ (8:ℝ))] using Real.sqrt_le_sqrt hsize
  let c := 1-(δ+ε)/Real.sqrt 8
  have he : c*Real.sqrt 8 = Real.sqrt 8-δ-ε := by dsimp [c]; field_simp; ring
  by_cases hc : 0 ≤ c
  · have h2 := mul_le_mul hsize h1 (mul_nonneg hr.le (Real.sqrt_nonneg _)) (le_trans (by positivity) hsize)
    have h3 := mul_le_mul_of_nonneg_left h2 (mul_nonneg hc hr.le)
    have h4 : c*Real.sqrt 8*(n*Real.sqrt n) ≤ 128*E := by rw [he]; linarith only [hG,hloss]
    have hh := h3.trans h4
    have h5 : c*Real.sqrt 8*(8*m*(Real.sqrt 8*Real.sqrt m)) = 64*(c*m*Real.sqrt m) := by
      have hs : Real.sqrt 8 * Real.sqrt 8 = (8:ℝ) := Real.mul_self_sqrt (by norm_num)
      linear_combination c*8*m*Real.sqrt m*hs
    linarith only [h5,hh]
  · exact (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hc) hm) (Real.sqrt_nonneg _)).trans (by positivity)

/-- Relative edge density at the quotient's **own** order. -/
theorem base_density {K : ℕ} {ε δ : ℝ} (c : Certificate G K ε)
    (hg : (Real.sqrt 8-δ)*(Fintype.card V : ℝ)*Real.sqrt (Fintype.card V) ≤ 2*(G.edgeFinset.card : ℝ)) :
    (1-(δ+ε)/Real.sqrt 8)*(c.B.card : ℝ)*Real.sqrt c.B.card ≤ 2*((base G c.B).edgeFinset.card : ℝ) :=
  density_transfer (by positivity) (by exact_mod_cast (order_bounds G c).2) hg (loss_bound G c) (by positivity)

end Counts

section Relabel

/-- Number the blocks themselves, as opposed to the labels within each block. -/
def blockAt (B : Finset (Finset V)) : Fin B.card ≃ ↥B :=
  (Fintype.equivFinOfCardEq (Fintype.card_coe B)).symm

/-- The very same quotient on `Fin m`, with `m` the actual number of classes. -/
def finBase (G : SimpleGraph V) (B : Finset (Finset V)) : SimpleGraph (Fin B.card) :=
  (base G B).comap (blockAt B)

instance finBaseDecidableRel (G : SimpleGraph V) (B : Finset (Finset V)) : DecidableRel (finBase G B).Adj :=
  inferInstanceAs (DecidableRel ((base G B).comap (blockAt B)).Adj)

def finBaseIso (G : SimpleGraph V) (B : Finset (Finset V)) : finBase G B ≃g base G B :=
  Iso.comap (blockAt B) (base G B)

def finCloneIso (G : SimpleGraph V) (B : Finset (Finset V)) :
    eightClone (finBase G B) ≃g eightClone (base G B) :=
  Iso.comap ((blockAt B).prodCongr (Equiv.refl (Fin 8))) (eightClone (base G B))

omit [DecidableEq V] in
@[simp] theorem finBase_edges (B : Finset (Finset V)) : (finBase G B).edgeFinset.card = (base G B).edgeFinset.card :=
  (finBaseIso G B).card_edgeFinset_eq

/-- Ordinary copies preserve square-freeness downwards. -/
theorem sqFree_of_copy {U W : Type*} {F : SimpleGraph U} {H : SimpleGraph W} (f : Copy F H) (h : SqFree H) :
    SqFree F := by
  intro a b c d hab hbc hcd hda
  have hh := h (f.toHom.map_adj hab) (f.toHom.map_adj hbc) (f.toHom.map_adj hcd) (f.toHom.map_adj hda)
  exact hh.imp (fun e => f.injective e) (fun e => f.injective e)

/-- Full compression, including both exact counts and the actual ordinary
copy. No positive order, coverage, density, or lower bound on `K` is needed. -/
theorem compress_fin [Fintype V] [DecidableRel G.Adj] {K : ℕ} (hl : CapLock.Locked G K)
    {B : Finset (Finset V)} (ha : (B : Set (Finset V)).PairwiseDisjoint id) (h8 : ∀ C ∈ B, C.card = 8)
    (hcl : ∀ C ∈ B, ∀ v ∈ C, ∀ z ∈ C, v ≠ z → CapLock.Close G K v z) :
    SqFree (finBase G B) ∧ eightClone (finBase G B) ⊑ G ∧
      ((univ \ covered B).card + 8*B.card = Fintype.card V) ∧
      2*G.edgeFinset.card = 128*(finBase G B).edgeFinset.card + (dropArcs G B).card :=
  ⟨sqFree_of_copy (finBaseIso G B).toCopy (base_sqFree G hl ha h8 hcl),
    ⟨(cloneCopy G ha h8).comp (finCloneIso G B).toCopy⟩,order_accounting ha h8,
    by rw [finBase_edges]; exact edge_accounting G ha h8⟩

open scoped Classical in
/-- The finite near-equality conclusion in the form consumed by a density
argument: the base is measured at `m`, not at `n` or at a rounded `n/8`. -/
theorem exists_dense_base [Fintype V] [DecidableRel G.Adj] {K : ℕ} {ε δ : ℝ}
    (c : Certificate G K ε) (hl : CapLock.Locked G K)
    (hg : (Real.sqrt 8-δ)*(Fintype.card V : ℝ)*Real.sqrt (Fintype.card V) ≤ 2*(G.edgeFinset.card : ℝ)) :
    ∃ (m : ℕ) (F : SimpleGraph (Fin m)),
      (1-ε)*(Fintype.card V : ℝ) ≤ 8*(m : ℝ) ∧ 8*m ≤ Fintype.card V ∧
      SqFree F ∧ eightClone F ⊑ G ∧ (1-(δ+ε)/Real.sqrt 8)*(m : ℝ)*Real.sqrt m ≤ 2*(F.edgeFinset.card : ℝ) := by
  obtain ⟨hs,hc,_,_⟩ := compress_fin G hl c.apart c.eight c.close
  obtain ⟨ho,ho'⟩ := order_bounds G c
  refine ⟨c.B.card,finBase G c.B,ho,ho',hs,hc,(base_density G c hg).trans_eq ?_⟩
  congr 2
  exact (finBaseIso G c.B).symm.card_edgeFinset_eq

open scoped Classical in
/-- In particular take `T = E713.J` before feeding the relabeled base to a
low-degree peeling or split-Fano transcoding theorem. -/
theorem exists_free_dense_base [Fintype V] [DecidableRel G.Adj] {K : ℕ} {ε δ : ℝ}
    (c : Certificate G K ε) (hl : CapLock.Locked G K) {W : Type*} {T : SimpleGraph W} (hf : T.Free G)
    (hg : (Real.sqrt 8-δ)*(Fintype.card V : ℝ)*Real.sqrt (Fintype.card V) ≤ 2*(G.edgeFinset.card : ℝ)) :
    ∃ (m : ℕ) (F : SimpleGraph (Fin m)),
      (1-ε)*(Fintype.card V : ℝ) ≤ 8*(m : ℝ) ∧ 8*m ≤ Fintype.card V ∧
      SqFree F ∧ T.Free (eightClone F) ∧ (1-(δ+ε)/Real.sqrt 8)*(m : ℝ)*Real.sqrt m ≤ 2*(F.edgeFinset.card : ℝ) := by
  obtain ⟨m,F,ho,ho',hs,hc,he⟩ := exists_dense_base G c hl hg
  exact ⟨m,F,ho,ho',hs,fun h => hf (h.trans hc),he⟩

end Relabel
end E713.CapQuot
