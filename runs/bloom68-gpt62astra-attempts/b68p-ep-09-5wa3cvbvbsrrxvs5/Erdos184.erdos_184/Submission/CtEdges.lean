import Submission.CtLift

/-! Exact physical ledger: quotient incidences, wedge links, routed edges, and untouched
terminal edges. In particular the last owner is the map of the *actual* router residue. -/
namespace EG.Ct.Board
open SimpleGraph Finset
open scoped Classical
noncomputable section
set_option backward.isDefEq.respectTransparency.types false
variable {V : Type} [Fintype V] (Z : Board V) (T : Parts Z.Q)

abbrev QID := Z.At T ⊕ T.S
def qedge : Z.QID T → Z.Q.edgeSet
  | .inl a => ⟨(T.tour a.1).edge a.2,(T.tour a.1).step a.2⟩
  | .inr j => T.single j

theorem qinj : Function.Injective (Z.qedge T) := by
  intro a b eq; cases a <;> cases b
  case inl.inl i j => exact congrArg Sum.inl (T.cinj (congrArg Subtype.val eq))
  case inr.inr i j => exact congrArg Sum.inr (T.sinj eq)
  case inl.inr i j => exact (T.apart i.1 i.2 j (congrArg Subtype.val eq)).elim
  case inr.inl i j => exact (T.apart j.1 j.2 i (congrArg Subtype.val eq.symm)).elim

theorem qonto : Function.Surjective (Z.qedge T) := by
  intro e; rcases T.cover e.val e.property with ⟨c,i,h⟩|⟨j,h⟩
  · exact ⟨.inl ⟨c,i⟩,Subtype.ext h⟩
  · exact ⟨.inr j,Subtype.ext h⟩

abbrev Ext := Z.QID T ⊕ (Z.W × Bool)
def outer : Z.Ext T → Sym2 V
  | .inl a => Z.repr (Z.qedge T a).val
  | .inr w => Z.wedge w.1 w.2

theorem outer_inj : Function.Injective (Z.outer T) := by
  intro a b eq; cases a <;> cases b
  case inl.inl i j => exact congrArg Sum.inl (Z.qinj T (Subtype.ext (Z.repr_inj (Z.qedge T i).property (Z.qedge T j).property eq)))
  case inr.inr i j => exact congrArg Sum.inr (Z.wedge_inj eq)
  case inl.inr i w => exact (Z.repr_ne_wedge (Z.qedge T i).property w.1 w.2 eq).elim
  case inr.inl w j => exact (Z.repr_ne_wedge (Z.qedge T j).property w.1 w.2 eq.symm).elim

abbrev phys (d : Sym2 Z.B) : Sym2 V := Sym2.map (emb Z.B) d
abbrev grid := Set.range Z.phys

theorem in_grid {x y : V} : s(x,y) ∈ Z.grid ↔ x ∈ Z.B ∧ y ∈ Z.B := by
  constructor
  · rintro ⟨d,eq⟩
    induction d using Sym2.ind with
    | h a b =>
      rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact ⟨a.property,b.property⟩
      · exact ⟨b.property,a.property⟩
  · rintro ⟨hx,hy⟩; exact ⟨s(⟨x,hx⟩,⟨y,hy⟩),rfl⟩

theorem outer_spec (e : Sym2 V) : e ∈ Z.F.edgeSet ∧ e ∉ Z.grid ↔ ∃ a, Z.outer T a = e := by
  constructor
  · induction e using Sym2.ind with
    | h x y =>
      rintro ⟨h,ext⟩; rcases Z.boundary_cover h (fun hh => ext (Z.in_grid.2 hh)) with ⟨e,he,hh⟩|⟨w,t,eq⟩
      · obtain ⟨a,ha⟩ := Z.qonto T ⟨e,he⟩; exact ⟨.inl a,(congrArg (fun e : Z.Q.edgeSet => Z.repr e.val) ha).trans hh⟩
      · exact ⟨.inr (w,t),eq⟩
  · rintro ⟨a,rfl⟩; cases a with
    | inr w => exact ⟨(Z.wedge_info w.1 w.2).2.2,fun hh => (Z.wedge_info w.1 w.2).2.1 (Z.in_grid.1 hh).2⟩
    | inl a =>
      change Z.repr _ ∈ Z.F.edgeSet ∧ Z.repr _ ∉ Z.grid
      obtain ⟨d,hd⟩ := Z.qedge T a
      induction d using Sym2.ind with
      | h x y => exact ⟨Z.step hd,fun hh => Z.step_ext hd (Z.in_grid.1 hh)⟩

namespace Routes
variable {Z T} (R : Z.Routes T)
abbrev leftOver := Z.core \ usedGraph R.p
abbrev residue := R.leftOver.map (emb Z.B)

theorem residue_sub : R.residue ≤ Z.F := by
  intro x y h; obtain ⟨a,b,hab,rfl,rfl⟩ := (map_adj ..).mp h; exact hab.1

theorem used_spec (d : Sym2 Z.B) : d ∈ (usedGraph R.p).edgeSet ↔ ∃ r, d ∈ (R.p r).edges := by
  rw [usedGraph,edgeSet_fromEdgeSet]; exact ⟨And.left,fun ⟨r,h⟩ => ⟨⟨r,h⟩,Z.core.not_isDiag_of_mem_edgeSet ((R.p r).edges_subset_edgeSet h)⟩⟩

theorem phys_mem (d : Sym2 Z.B) : Z.phys d ∈ R.residue.edgeSet ↔ d ∈ R.leftOver.edgeSet := by
  rw [edgeSet_map]; constructor
  · rintro ⟨a,ha,eq⟩; exact ((emb Z.B).sym2Map.injective (a₂ := d) eq) ▸ ha
  · exact fun h => ⟨d,h,rfl⟩

theorem on_walk (r : Z.Req T) (e : Sym2 V) : e ∈ (R.mp r).edges ↔ ∃ d ∈ (R.p r).edges, Z.phys d = e := by
  simp only [mp,Walk.edges_map,List.mem_map]; rfl

theorem walk_fresh {r j : Z.Req T} {e} (h : e ∈ (R.mp r).edges) (h' : e ∈ (R.mp j).edges) : r=j := by
  by_contra hn
  obtain ⟨d,hd,rfl⟩ := (R.on_walk _ _).1 h; obtain ⟨d',hd',eq⟩ := (R.on_walk _ _).1 h'
  have eq' := Sym2.map.injective (emb Z.B).injective eq
  exact Finset.disjoint_left.mp (R.fresh _ _ hn) (List.mem_toFinset.mpr hd) (List.mem_toFinset.mpr (eq' ▸ hd'))

theorem walk_grid {r e} (h : e ∈ (R.mp r).edges) : e ∈ Z.grid := by
  obtain ⟨d,_,hd⟩ := (R.on_walk _ _).1 h; exact ⟨d,hd⟩

theorem spectrum (e : Sym2 V) : e ∈ (Z.F \ R.residue).edgeSet ↔
    (∃ a, Z.outer T a = e) ∨ ∃ r, e ∈ (R.mp r).edges := by
  rw [edgeSet_sdiff]; constructor
  · rintro ⟨he,hn⟩; by_cases hg : e ∈ Z.grid
    · obtain ⟨d,rfl⟩ := hg
      have hd : d ∈ Z.core.edgeSet := by induction d using Sym2.ind <;> exact he
      have hu : d ∈ (usedGraph R.p).edgeSet := by_contra fun hh =>
        hn ((R.phys_mem _).2 (show d ∈ (Z.core \ usedGraph R.p).edgeSet from edgeSet_sdiff .. ▸ ⟨hd,hh⟩))
      obtain ⟨r,hr⟩ := (R.used_spec d).1 hu; exact Or.inr ⟨r,(R.on_walk _ _).2 ⟨d,hr,rfl⟩⟩
    · exact Or.inl ((Z.outer_spec T e).1 ⟨he,hg⟩)
  · rintro (h|⟨r,he⟩)
    · obtain ⟨hf,hx⟩ := (Z.outer_spec T e).2 h; refine ⟨hf,fun hr => hx ?_⟩
      rw [edgeSet_map] at hr; obtain ⟨d,_,hd⟩ := hr; exact ⟨d,hd⟩
    · refine ⟨(R.mp r).edges_subset_edgeSet he,?_⟩
      obtain ⟨d,hd,rfl⟩ := (R.on_walk _ _).1 he
      intro hh; have hu := (R.phys_mem d).1 hh
      rw [edgeSet_sdiff] at hu; exact hu.2 ((R.used_spec _).2 ⟨r,hd⟩)
end Routes
end
end EG.Ct.Board
