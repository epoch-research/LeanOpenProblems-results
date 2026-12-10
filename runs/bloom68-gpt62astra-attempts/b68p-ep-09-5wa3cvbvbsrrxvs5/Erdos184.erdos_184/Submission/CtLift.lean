import Submission.CtRequests

/-! One physical simple cycle for every quotient cycle and every nonempty wedge batch. -/
namespace EG.Ct.Board
open SimpleGraph Finset
open scoped Classical
noncomputable section
set_option backward.isDefEq.respectTransparency.types false
variable {V : Type} [Fintype V] (Z : Board V) (T : Parts Z.Q)
abbrev core := Z.F.induce (Z.B : Set V)
abbrev inc : Z.core →g Z.F := Hom.comap (emb Z.B) Z.F

structure Routes where
  p : ∀ r : Z.Req T, Z.core.Walk (Z.x T r) (Z.y T r)
  path : ∀ r, (p r).IsPath
  away : ∀ r, Disjoint (p r).support.toFinset Z.P
  fresh : ∀ r r', r ≠ r' → Disjoint (p r).edges.toFinset (p r').edges.toFinset
  sep : ∀ r r', r ≠ r' → Z.batch T r = Z.batch T r' → Disjoint (p r).support.toFinset (p r').support.toFinset

namespace Routes
variable {Z T} (R : Z.Routes T)
abbrev mp (r) := (R.p r).map Z.inc

theorem inside {r v} (h : v ∈ (R.mp r).support) : v ∈ Z.B ∧ v ∉ Z.keep := by
  rw [Walk.support_map,List.mem_map] at h
  obtain ⟨a,ha,rfl⟩ := h
  exact ⟨a.property,fun hk => Finset.disjoint_left.mp (R.away r) (List.mem_toFinset.mpr ha) ((Z.mem_keep_low a).1 hk)⟩

theorem sep_map {i j : Z.Req T} (hn : i ≠ j) (hb : Z.batch T i = Z.batch T j) {v}
    (h : v ∈ (R.mp i).support) (h' : v ∈ (R.mp j).support) : False := by
  rw [Walk.support_map,List.mem_map] at h h'
  obtain ⟨a,ha,rfl⟩ := h; obtain ⟨b,hb',eq⟩ := h'
  exact Finset.disjoint_left.mp (R.sep _ _ hn hb) (List.mem_toFinset.mpr ha)
    (List.mem_toFinset.mpr (((emb Z.B).injective eq) ▸ hb'))

end Routes

def point (a : Z.At T) (t : Bool) := Z.foot (Z.label T a) (Z.nbr T a t)

theorem pin_val (a : Z.At T) (h : Z.label T a = none) (t : Bool) :
    (Z.pin T a t).1.val = Z.point T a t := by rw [point,h,pin,contact_fst]

theorem point_eq (a : Z.At T) (hn : ¬ Z.wants T a) : Z.point T a false = Z.point T a true := by
  cases hl : Z.label T a with
  | some v => simp [point,hl]
  | none =>
    rw [← Z.pin_val T a hl,← Z.pin_val T a hl]
    exact congrArg Subtype.val (not_not.mp fun hh => hn ⟨hl,hh⟩)

namespace Routes
variable {Z T} (R : Z.Routes T)

def atWalk (a : Z.At T) : Z.F.Walk (Z.point T a false) (Z.point T a true) :=
  if h : Z.wants T a then
    (R.mp (.inl ⟨a,h⟩)).copy (Z.pin_val T a h.1 false) (Z.pin_val T a h.1 true)
  else (Walk.nil : Z.F.Walk (Z.point T a false) _).copy rfl (Z.point_eq T a h)

theorem at_path (a) : (R.atWalk a).IsPath := by
  unfold atWalk; split
  · rename_i h
    exact (Walk.isPath_copy ..).mpr ((R.path (.inl ⟨a,h⟩)).map (emb Z.B).injective (f := Z.inc))
  · simp

theorem at_edges (a e) : e ∈ (R.atWalk a).edges ↔ ∃ h : Z.wants T a, e ∈ (R.mp (.inl ⟨a,h⟩)).edges := by
  by_cases h : Z.wants T a <;> simp [atWalk,h]

theorem at_proj (a) {v} (hv : v ∈ (R.atWalk a).support) : Z.proj v = Z.label T a := by
  by_cases h : Z.wants T a
  · simp only [atWalk,dif_pos h,Walk.support_copy] at hv
    rw [h.1,proj,dif_neg (R.inside hv).2]
  · simp only [atWalk,dif_neg h,Walk.support_copy,Walk.support_nil,List.mem_singleton] at hv
    exact hv ▸ Z.proj_foot (Z.nbr_adj T a false)

def qblock (a : Z.At T) : Block Z.F := ⟨_,_,R.atWalk a,R.at_path a⟩

theorem qcycle (c : T.C) : ∃ v, ∃ p : Z.F.Walk v v, p.IsCycle ∧ ∀ e,
    e ∈ p.edges ↔ (∃ i, Z.repr ((T.tour c).edge i) = e) ∨
      ∃ r : Z.Need T, r.val.1 = c ∧ e ∈ (R.mp (.inl r)).edges := by
  let H := T.tour c
  let bl (i : Fin H.n) := R.qblock ⟨c,i⟩
  have conn (i) : Z.F.Adj (bl i).b (bl (rot i)).a := by
    simpa [bl,qblock,point,label,nbr] using Z.step (H.step i)
  have bridge (i) : Block.bridge bl i = Z.repr (H.edge i) := by simp [Block.bridge,bl,qblock,point,label,nbr,Tour.edge,H]
  have dis (i j : Fin H.n) (hn : i ≠ j) : ∀ v ∈ (bl i).p.support, v ∉ (bl j).p.support := fun _ hi hj =>
    hn (H.v.injective ((R.at_proj ⟨c,i⟩ hi).symm.trans (R.at_proj ⟨c,j⟩ hj)))
  have hn := H.big
  obtain ⟨v,p,hp,hE⟩ := Block.close bl (by omega) conn dis (by omega)
  refine ⟨v,p,hp,fun e => ?_⟩
  rw [hE]; simp_rw [bridge]; constructor
  · rintro ⟨i,he|he⟩
    · obtain ⟨h,hh⟩ := (R.at_edges _ _).1 he; exact Or.inr ⟨⟨⟨c,i⟩,h⟩,rfl,hh⟩
    · exact Or.inl ⟨i,he.symm⟩
  · rintro (⟨i,he⟩|⟨⟨⟨d,i⟩,hh⟩,eq,he⟩)
    · exact ⟨i,Or.inr he.symm⟩
    · subst c; exact ⟨i,Or.inl ((R.at_edges _ _).2 ⟨hh,he⟩)⟩

/-- Begin at the exterior middle, take the outgoing link, then follow the join to the next
wedge's tip. The missing incoming link is the bridge between these blocks. -/
def wblock (w : Z.W) : Block Z.F where
  a := (Z.link w true).2
  b := (Z.y T (.inr w)).val
  p := .cons (Z.wedge_info w true).2.2.symm (R.mp (.inr w))
  path := by
    rw [Walk.isPath_def,Walk.support_cons,List.nodup_cons]
    exact ⟨fun h => (Z.wedge_info w true).2.1 (R.inside h).1,((R.path _).map (emb Z.B).injective (f := Z.inc)).support_nodup⟩

theorem wcycle (k) (hn : 0 < Z.tiles.n k) : ∃ v, ∃ p : Z.F.Walk v v, p.IsCycle ∧ ∀ e,
    e ∈ p.edges ↔ (∃ i t, Z.wedge ⟨k,i⟩ t = e) ∨ ∃ i, e ∈ (R.mp (.inr ⟨k,i⟩)).edges := by
  let bl (i : Fin (Z.tiles.n k)) := R.wblock ⟨k,i⟩
  have conn (i) : Z.F.Adj (bl i).b (bl (rot i)).a := (Z.wedge_info ⟨k,rot i⟩ false).2.2
  have bridge (i) : Block.bridge bl i = Z.wedge ⟨k,rot i⟩ false := rfl
  have ed (i e) : e ∈ (bl i).p.edges ↔ Z.wedge ⟨k,i⟩ true = e ∨ e ∈ (R.mp (.inr ⟨k,i⟩)).edges := by
    simp only [bl,wblock,Walk.edges_cons,List.mem_cons,wedge]; rw [Sym2.eq_swap]; exact or_congr_left eq_comm
  have dis (i j : Fin (Z.tiles.n k)) (hn : i ≠ j) : ∀ v ∈ (bl i).p.support, v ∉ (bl j).p.support := by
    intro v hi hj
    simp only [bl,wblock,Walk.support_cons,List.mem_cons] at hi hj
    rcases hi with rfl|hi <;> rcases hj with hh|hh
    · exact hn (Z.tiles.mid_inj k hh)
    · exact (Z.wedge_info ⟨k,i⟩ true).2.1 (R.inside hh).1
    · exact (Z.wedge_info ⟨k,j⟩ true).2.1 (hh ▸ (R.inside hi).1)
    · exact R.sep_map (fun eq => hn (sigma_mk_injective (β := fun k => Fin (Z.tiles.n k)) (Sum.inr.inj eq))) rfl hi hh
  let z : Fin (Z.tiles.n k) := ⟨0,hn⟩
  have pos : 0 < (R.mp (.inr ⟨k,z⟩)).length := Walk.not_nil_iff_lt_length.mp fun h =>
    (Z.ends T (.inr ⟨k,z⟩)).1 (Subtype.ext h.eq)
  obtain ⟨v,p,hp,hE⟩ := Block.close bl hn conn dis (by change 3 ≤ Z.tiles.n k + ((R.mp (.inr ⟨k,z⟩)).length+1); omega)
  refine ⟨v,p,hp,fun e => ?_⟩; rw [hE]; simp_rw [bridge,ed]; constructor
  · rintro ⟨i,(h|h)|h⟩
    · exact Or.inl ⟨i,true,h⟩
    · exact Or.inr ⟨i,h⟩
    · exact Or.inl ⟨rot i,false,h.symm⟩
  · rintro (⟨i,_|_,h⟩|⟨i,h⟩)
    · exact ⟨rot.symm i,Or.inr (by simpa using h.symm)⟩
    · exact ⟨i,Or.inl (Or.inl h)⟩
    · exact ⟨i,Or.inl (Or.inr h)⟩
end Routes
end
end EG.Ct.Board
