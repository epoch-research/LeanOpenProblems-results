import Submission.Frame
import Submission.Fiber

/-! # A layered host built from trees of predecessor ports -/

namespace E595

universe u

namespace HostConstruction

/-- A raw vertex remembers its layer, its label, and one optional parent per port. -/
inductive Raw (I T D : Type u) : Type u where
  | mk : I → T → (D → Option (Raw I T D)) → Raw I T D

namespace Raw

variable {I T D : Type u}

def layer : Raw I T D → I
  | mk i _ _ => i

def label : Raw I T D → T
  | mk _ t _ => t

def ports : Raw I T D → D → Option (Raw I T D)
  | mk _ _ A => A

variable [LinearOrder I]

/-- The directed part of adjacency points from an older parent to its child. -/
def Edge (x y : Raw I T D) : Prop := x.layer < y.layer ∧ InList y.ports x

def Linked (x y : Raw I T D) : Prop := Edge x y ∨ Edge y x

/-- Only the older neighborhood of this particular vertex is tested. -/
def Valid (v : Raw I T D) : Prop := ∀ x y z : Raw I T D,
  Edge x v → Edge y v → Edge z v → Linked x y → Linked x z → Linked y z → False

end Raw

abbrev Vertex (I T D : Type u) [LinearOrder I] := {v : Raw I T D // v.Valid}

def graph (I T D : Type u) [LinearOrder I] : SimpleGraph (Vertex I T D) where
  Adj x y := Raw.Linked x.1 y.1
  symm := ⟨fun _ _ h => h.elim Or.inr Or.inl⟩
  loopless := ⟨fun x h => lt_irrefl x.1.layer (h.elim id id).1⟩

theorem graph_same {I T D : Type u} [LinearOrder I] {x y : Vertex I T D}
    (e : x.val.layer = y.val.layer) : ¬(graph I T D).Adj x y := by
  rintro (h | h)
  · exact (ne_of_lt h.1) e
  · exact (ne_of_lt h.1) e.symm

/-- In a putative four-clique the three vertices other than a highest vertex must
all point towards it, contrary to its validity. -/
theorem graph_free (I T D : Type u) [LinearOrder I] : (graph I T D).CliqueFree 4 := by
  classical
  intro t ht
  have hn : t.Nonempty := Finset.card_pos.mp (by rw [ht.card_eq]; decide)
  obtain ⟨v, hv, hmax⟩ := t.exists_max_image (fun w => w.val.layer) hn
  have older (w : Vertex I T D) (hw : w ∈ t.erase v) : Raw.Edge w.val v.val := by
    obtain ⟨hne, hin⟩ := Finset.mem_erase.mp hw
    rcases (ht.isClique hin hv hne : Raw.Linked w.val v.val) with h | h
    · exact h
    · exact ((not_lt_of_ge (hmax w hin)) h.1).elim
  have htri : (graph I T D).IsNClique 3 (t.erase v) := ht.erase_of_mem hv
  obtain ⟨x, y, z, hxy, hxz, hyz, heq⟩ := SimpleGraph.is3Clique_iff.mp htri
  exact v.property x.val y.val z.val (older x (by simp [heq]))
    (older y (by simp [heq])) (older z (by simp [heq])) hxy hxz hyz

section Clones

variable {I T D : Type u} [LinearOrder I]

def rawPorts (A : D → Option (Vertex I T D)) : D → Option (Raw I T D) :=
  fun d => (A d).map Subtype.val

theorem in_rawPorts {A : D → Option (Vertex I T D)} {r : Raw I T D} :
    InList (rawPorts A) r ↔ ∃ v, InList A v ∧ v.val = r := by
  constructor
  · rintro ⟨d, hd⟩
    obtain ⟨v, hv, e⟩ := Option.map_eq_some_iff.mp hd
    exact ⟨v, ⟨d, hv⟩, e⟩
  · rintro ⟨v, ⟨d, hd⟩, rfl⟩
    exact ⟨d, Option.map_eq_some_iff.mpr ⟨v, hd, rfl⟩⟩

theorem in_rawPorts_val {A : D → Option (Vertex I T D)} {v : Vertex I T D} :
    InList (rawPorts A) v.val ↔ InList A v := by
  rw [in_rawPorts]
  constructor
  · rintro ⟨w, hw, e⟩
    exact Subtype.val_injective e ▸ hw
  · exact fun hv => ⟨v, hv, rfl⟩

def TraceFree (A : D → Option (Vertex I T D)) : Prop :=
  ∀ v w x, InList A v → InList A w → InList A x →
    (graph I T D).Adj v w → (graph I T D).Adj v x → (graph I T D).Adj w x → False

/-- The port list is the same for every label. Its trace condition validates
all the resulting raw vertices, regardless of their labels. -/
def clone (k : I) (t : T) (A : D → Option (Vertex I T D)) (ok : TraceFree A) : Vertex I T D :=
  ⟨Raw.mk k t (rawPorts A), by
    intro r s u hr hs hu hrs hru hsu
    obtain ⟨v, hv, rfl⟩ := in_rawPorts.mp hr.2
    obtain ⟨w, hw, rfl⟩ := in_rawPorts.mp hs.2
    obtain ⟨x, hx, rfl⟩ := in_rawPorts.mp hu.2
    exact ok v w x hv hw hx hrs hru hsu⟩

theorem clone_older (k : I) (t : T) {A : D → Option (Vertex I T D)} (ok : TraceFree A)
    (v : Vertex I T D) (hv : v.val.layer < k) :
    (graph I T D).Adj v (clone k t A ok) ↔ InList A v := by
  constructor
  · rintro (h | h)
    · exact in_rawPorts_val.mp h.2
    · exact ((not_lt_of_ge hv.le) h.1).elim
  · intro h
    exact Or.inl ⟨hv, in_rawPorts_val.mpr h⟩

end Clones

end HostConstruction

open HostConstruction in
/-- Existence of a layered host at the same universe as all four parameter types. -/
theorem exists_host (I B D P : Type u) [LinearOrder I] [Nonempty P] :
    ∃ V : Type u, Nonempty (Host I B D P V) := by
  classical
  let C := D → ℕ
  let T := B × Set (C × P)
  let V := Vertex I T D
  refine ⟨V, ⟨{ G := graph I T D, free := graph_free I T D, layer := fun v => v.val.layer,
                same := graph_same, extend := ?_ }⟩⟩
  intro c k A _ hfree
  let p₀ (b : B) (t : Set (C × P)) : V := clone k (b, t) (A b) (hfree b)
  let table (b : B) (t : Set (C × P)) : C := fun d =>
    (A b d).elim 0 (fun v => c v (p₀ b t))
  have fibers (b : B) := large_fiber C P (table b)
  choose pick hcolor using fibers
  let p (b : B) (a : P) : V := p₀ b (pick b a)
  let a₀ := Classical.arbitrary P
  refine ⟨p, fun b v => c v (p b a₀), ?_, fun _ _ => rfl, ?_, ?_⟩
  · rintro ⟨b, a⟩ ⟨b', a'⟩ heq
    have e : (b, pick b a) = (b', pick b' a') := congrArg (fun v : V => v.val.label) heq
    have eb := (Prod.mk.inj e).1
    subst b'
    exact Prod.ext rfl ((pick b).injective (Prod.mk.inj e).2)
  · intro b a v hv
    exact clone_older k (b, pick b a) (hfree b) v hv
  · rintro b a v ⟨d, hd⟩
    have e := congrFun (hcolor b a a₀) d
    simpa only [table, hd, Option.elim_some] using e

end E595
