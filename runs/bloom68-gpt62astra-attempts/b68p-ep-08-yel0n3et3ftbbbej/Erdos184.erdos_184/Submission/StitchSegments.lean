import Submission.Packing
import Submission.BulkBasic

/-! Decompose the demanded edges into short segments. Take a maximal pure family
first: in its complement a center has at most one neighbor of each color. -/
namespace EG.Stitching
open Finset
variable {V : Type*} [DecidableEq V]

structure Seg (V : Type*) where
  a : V
  b : V
  via : Option V
  deriving DecidableEq, Fintype

namespace Seg

def path (p : Seg V) := p.a :: (p.via.toList ++ [p.b])
def verts (p : Seg V) := p.path.toFinset
def base (p : Seg V) : ES V := match p.via with
  | none => {s(p.a,p.b)}
  | some w => {s(p.a,w), s(p.b,w)}

def Good (T : Finset V) (p : Seg V) : Prop :=
  p.a ∈ T ∧ p.b ∈ T ∧ p.a ≠ p.b ∧ ∀ w ∈ p.via, w ∉ T

def typ (col : V → ℕ) (p : Seg V) := (col p.a, col p.b)

theorem base_ne (p : Seg V) : p.base.Nonempty := by
  rcases p with ⟨a,b,_ | w⟩ <;> simp [base]

theorem base_card (p : Seg V) : p.base.card ≤ 2 := by
  rcases p with ⟨a,b,_ | w⟩ <;> simp [base, card_le_two]

omit [DecidableEq V] in
theorem path_length (p : Seg V) : 2 ≤ p.path.length ∧ p.path.length ≤ 3 := by
  rcases p with ⟨a,b,_ | w⟩ <;> simp [path]

theorem verts_card (p : Seg V) : p.verts.card ≤ 3 := p.path.toFinset_card_le.trans p.path_length.2

theorem mem_verts {p : Seg V} {x : V} : x ∈ p.verts ↔ x = p.a ∨ x = p.b ∨ p.via = some x := by
  rcases p with ⟨a,b,_ | w⟩ <;> simp [verts,path,or_comm,eq_comm]

theorem verts_base (p : Seg V) : Bulk.verts p.base = p.verts := by
  rcases p with ⟨a,b,_ | w⟩ <;> ext x <;> simp [Bulk.verts,base,verts,path,Sym2.toFinset_mk_eq]
  tauto

omit [DecidableEq V] in
theorem Good.nodup {T : Finset V} {p : Seg V} (h : p.Good T) : p.path.Nodup := by
  rcases p with ⟨a,b,_ | w⟩
  · simpa [path] using h.2.2.1
  · obtain ⟨ha,hb,hab,hw⟩ := h
    have hwt := hw w (by simp)
    simp only [path,Option.toList_some,List.cons_append,List.nil_append,List.nodup_cons,
      List.mem_cons,List.not_mem_nil,not_false_eq_true,List.nodup_nil,and_true]
    grind

end Seg

abbrev bases (A : Finset (Seg V)) := A.biUnion Seg.base

theorem count_disjoint {ι α : Type*} [DecidableEq α] {A : Finset ι} {f : ι → Finset α}
    (hd : (A : Set ι).PairwiseDisjoint f) (B : Finset α)
    (hw : ∀ p ∈ A, ∃ e ∈ f p, e ∈ B) : A.card ≤ B.card := by
  classical
  simpa using card_mul_le_card_mul (s := A) (t := B) (m := 1) (n := 1) (fun p e => e ∈ f p)
    (fun p hp => by
      obtain ⟨e,he,heB⟩ := hw p hp
      exact card_pos.mpr ⟨e,mem_filter.mpr ⟨heB,he⟩⟩)
    (fun e _ => card_le_one.mpr (by
      intro p hp q hq
      obtain ⟨hp,he⟩ := mem_filter.mp hp
      obtain ⟨hq,he'⟩ := mem_filter.mp hq
      by_contra hn
      exact disjoint_left.mp (hd hp hq hn) he he'))

theorem card_le_bases {A : Finset (Seg V)} (hd : (A : Set (Seg V)).PairwiseDisjoint Seg.base) :
    A.card ≤ (bases A).card := by
  apply count_disjoint hd
  intro p hp
  obtain ⟨e,he⟩ := p.base_ne
  exact ⟨e,he,mem_biUnion.mpr ⟨p,hp,he⟩⟩

/-- Maximize the number of eligible edge-disjoint segments. -/
theorem maximal_segments [Fintype V] (F : ES V) (ok : Seg V → Prop) :
    ∃ A : Finset (Seg V), (∀ p ∈ A, ok p) ∧ bases A ⊆ F ∧
      (A : Set (Seg V)).PairwiseDisjoint Seg.base ∧
      ∀ p, ok p → ¬p.base ⊆ F \ bases A := by
  classical
  let U := (univ : Finset (Finset (Seg V))).filter fun A =>
    (∀ p ∈ A, ok p) ∧ bases A ⊆ F ∧ (A : Set (Seg V)).PairwiseDisjoint Seg.base
  obtain ⟨A,hA,hm⟩ := U.exists_max_image card (show U.Nonempty from ⟨∅,by simp [U]⟩)
  obtain ⟨hok,hsub,hd⟩ := (mem_filter.mp hA).2
  refine ⟨A,hok,hsub,hd,?_⟩
  intro p hp he
  have hn : p ∉ A := by
    intro h
    obtain ⟨e,hep⟩ := p.base_ne
    exact (mem_sdiff.mp (he hep)).2 (mem_biUnion.mpr ⟨p,h,hep⟩)
  have hi : insert p A ∈ U := by
    refine mem_filter.mpr ⟨mem_univ _,fun q hq => ?_, ?_, ?_⟩
    · rcases mem_insert.mp hq with rfl | hq
      · exact hp
      · exact hok _ hq
    · exact biUnion_subset.mpr (by
        intro q hq
        rcases mem_insert.mp hq with rfl | hq
        · exact he.trans sdiff_subset
        · exact (subset_biUnion_of_mem _ hq).trans hsub)
    · rw [coe_insert,Set.pairwiseDisjoint_insert_of_notMem hn]
      exact ⟨hd,fun q hq => disjoint_left.mpr fun {_} h hp' =>
        (mem_sdiff.mp (he h)).2 (mem_biUnion.mpr ⟨q,hq,hp'⟩)⟩
  simpa [card_insert_of_notMem hn] using hm _ hi

private theorem unique_neighbor {T : Finset V} {F : ES V} {col : V → ℕ}
    (hm : ∀ p : Seg V, p.Good T ∧ col p.a = col p.b → ¬p.base ⊆ F)
    {w x y : V} (hw : w ∉ T) (hx : x ∈ T) (hy : y ∈ T) (hc : col x = col y)
    (he : s(x,w) ∈ F) (he' : s(y,w) ∈ F) : x = y := by
  by_contra hn
  exact hm ⟨x,y,some w⟩ ⟨⟨hx,hy,hn,by simpa using hw⟩,hc⟩ (by simp [Seg.base,insert_subset_iff, he, he'])

private theorem leftover {W T : Finset V} {H : ES V} (hon : On W H)
    (hm : ∀ p : Seg V, p.Good T → ¬p.base ⊆ H) :
    ∃ X ⊆ H, X.card ≤ W.card ∧ ∀ x ∈ T, ∀ y, s(x,y) ∈ H → s(x,y) ∈ X := by
  classical
  let f (w : V) : ES V := H.filter fun e => ∃ x ∈ T, e = s(x,w)
  refine ⟨(W \ T).biUnion f, biUnion_subset.mpr (fun _ _ => filter_subset ..), ?_, ?_⟩
  · have small (w : V) (hw : w ∈ W \ T) : (f w).card ≤ 1 := by
      apply card_le_one.mpr
      intro e he e' he'
      obtain ⟨he,x,hx,rfl⟩ := mem_filter.mp he
      obtain ⟨he',y,hy,rfl⟩ := mem_filter.mp he'
      have eq := unique_neighbor (col := fun _ => 0) (fun p hp => hm p hp.1)
        (mem_sdiff.mp hw).2 hx hy rfl he he'
      rw [eq]
    exact card_biUnion_le.trans ((sum_le_sum small).trans (by simpa using (card_le_card
      (sdiff_subset : W \ T ⊆ W))))
  · intro x hx y he
    have hy : y ∉ T := fun hy => hm ⟨x,y,none⟩ ⟨hx,hy,hon.ne_of_mem he,by simp⟩
      (by simpa [Seg.base] using he)
    exact mem_biUnion.mpr ⟨y,mem_sdiff.mpr ⟨(hon.endpoints_mem he).2,hy⟩,
      mem_filter.mpr ⟨he,x,hx,rfl⟩⟩

open scoped Classical in
abbrev fiber (S : Finset (Seg V)) (col : V → ℕ) (ij : ℕ × ℕ) := S.filter fun p => p.typ col = ij

open scoped Classical in
def load (T : Finset V) (col : V → ℕ) (D : ℕ) (ij : ℕ × ℕ) :=
  D + 1 + if ij.1 = ij.2 then (T.filter fun x => col x = ij.1).card else 0

/-- All demand except at most one single per outside vertex is accounted for by
edge-disjoint segments. `load` bounds vertex conflicts separately for each type. -/
theorem decompose [Fintype V] {W T : Finset V} {F : ES V} (col : V → ℕ) (D : ℕ)
    (hon : On W F) (hdeg : ∀ x ∈ T, (nb W F x).card ≤ D) :
    ∃ S : Finset (Seg V), (∀ p ∈ S, p.Good T) ∧ bases S ⊆ F ∧
      (S : Set (Seg V)).PairwiseDisjoint Seg.base ∧
      (∀ ij (x : V), ((fiber S col ij).filter (fun p => x ∈ p.verts)).card ≤ load T col D ij) ∧
      ∃ X ⊆ F \ bases S, X.card ≤ W.card ∧
        ∀ x ∈ T, ∀ y, s(x,y) ∈ F → s(x,y) ∈ bases S ∪ X := by
  classical
  obtain ⟨A,ha,hAF,hdA,hm⟩ := maximal_segments F fun p => p.Good T ∧ col p.a = col p.b
  let H := F \ bases A
  obtain ⟨B,hb,hBH,hdB,hn⟩ := maximal_segments H (Seg.Good T)
  let S := A ∪ B
  have good (p) (hp : p ∈ S) : p.Good T := (mem_union.mp hp).elim (fun h => (ha p h).1) (hb p)
  have hSf : bases S ⊆ F := by dsimp only [S,bases]; rw [union_biUnion]; exact union_subset hAF (hBH.trans sdiff_subset)
  have hd : (S : Set (Seg V)).PairwiseDisjoint Seg.base := by
    dsimp only [S]; rw [coe_union]
    exact hdA.union hdB fun p hp q hq _ => disjoint_left.mpr fun {_} he he' =>
      (mem_sdiff.mp (hBH (mem_biUnion.mpr ⟨q,hq,he'⟩))).2 (mem_biUnion.mpr ⟨p,hp,he⟩)
  refine ⟨S,good,hSf,hd,?_,?_⟩
  · intro ij x
    let L := (fiber S col ij).filter fun p => x ∈ p.verts
    change L.card ≤ _
    have sub : L ⊆ S := (filter_subset ..).trans (filter_subset ..)
    have ht {p} (hp : p ∈ L) : p.typ col = ij := (mem_filter.mp (mem_filter.mp hp).1).2
    have hv {p} (hp : p ∈ L) : x ∈ p.verts := (mem_filter.mp hp).2
    by_cases hx : x ∈ T
    · have bound := count_disjoint (hd.subset sub) (Bulk.inc F x) (by
        intro p hp
        obtain ⟨e,he,hxe⟩ := mem_biUnion.mp ((p.verts_base) ▸ hv hp : x ∈ Bulk.verts p.base)
        exact ⟨e,he,mem_filter.mpr ⟨hSf (mem_biUnion.mpr ⟨p,sub hp,he⟩),Sym2.mem_toFinset.mp hxe⟩⟩)
      rw [Bulk.inc_card hon] at bound
      exact ((bound.trans (hdeg x hx)).trans (by unfold load; omega))
    · have via {p} (hp : p ∈ L) : p.via = some x := by
        rcases Seg.mem_verts.mp (hv hp) with eq | eq | h
        · exact (hx (eq ▸ (good p (sub hp)).1)).elim
        · exact (hx (eq ▸ (good p (sub hp)).2.1)).elim
        · exact h
      have ed {p} (hp : p ∈ L) : s(p.a,x) ∈ p.base := by simp [Seg.base, via hp]
      have inj : (L : Set (Seg V)).InjOn Seg.a := by
        intro p hp q hq eq
        by_contra ne
        exact disjoint_left.mp (hd (sub hp) (sub hq) ne) (ed hp) (eq ▸ ed hq)
      have hc {p} (hp : p ∈ L) : col p.a = ij.1 := congrArg Prod.fst (ht hp)
      by_cases eq : ij.1 = ij.2
      · have bound := card_le_card_of_injOn Seg.a (t := T.filter fun v => col v = ij.1)
          (fun p hp => mem_filter.mpr ⟨(good p (sub hp)).1,hc hp⟩) inj
        simp only [load,if_pos eq]; omega
      · have eH {p} (hp : p ∈ L) : s(p.a,x) ∈ H := by
          rcases mem_union.mp (sub hp) with h | h
          · exact (eq ((hc hp).symm.trans ((ha p h).2.trans (congrArg Prod.snd (ht hp))))).elim
          · exact hBH (mem_biUnion.mpr ⟨p,h,ed hp⟩)
        have bound : L.card ≤ 1 := card_le_one.mpr fun p hp q hq => inj hp hq <|
          unique_neighbor hm hx (good p (sub hp)).1 (good q (sub hq)).1 ((hc hp).trans (hc hq).symm)
            (eH hp) (eH hq)
        unfold load; omega
  · have eq : F \ bases S = H \ bases B := by dsimp only [S,H,bases]; rw [union_biUnion]; ext e; simp; tauto
    obtain ⟨X,hX,hsize,hcovers⟩ := leftover ((hon.subset (sdiff_subset : H ⊆ F)).subset sdiff_subset) hn
    refine ⟨X,eq ▸ hX,hsize,?_⟩
    intro x hx y he
    by_cases h : s(x,y) ∈ bases S
    · exact mem_union_left _ h
    · exact mem_union_right _ (hcovers x hx y (eq ▸ mem_sdiff.mpr ⟨he,h⟩))

end EG.Stitching
