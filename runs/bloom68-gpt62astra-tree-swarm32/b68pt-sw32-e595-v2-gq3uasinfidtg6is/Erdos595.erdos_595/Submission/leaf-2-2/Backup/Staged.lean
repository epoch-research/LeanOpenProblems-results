import FormalConjecturesUtil

/-! A simple staged K₄-free extension space. Each raw tree node lists a subset
of old vertices as children. Restrict to valid nodes, whose lower children
are triangle-free. -/

namespace Erdos595.Staged

universe u

variable {A B U : Type u}

inductive Raw (A B U : Type u) : Type u
  | mk (time : A) (id : U) (s : Set B) (child : s → Raw A B U) : Raw A B U

def Raw.time : Raw A B U → A | .mk t _ _ _ => t

def Raw.key : Raw A B U → U | .mk _ k _ _ => k

def Raw.child (x y : Raw A B U) : Prop := match x with
  | .mk _ _ _ f => ∃ j, y = f j

variable [LinearOrder A]

def Raw.lower (x y : Raw A B U) : Prop := y.time < x.time ∧ x.child y

def rawAdj (x y : Raw A B U) : Prop := x.lower y ∨ y.lower x

def Valid (x : Raw A B U) : Prop := ∀ y, x.lower y → ∀ z, x.lower z → ∀ w, x.lower w →
  rawAdj y z → rawAdj y w → ¬rawAdj z w

abbrev V (A B U : Type u) [LinearOrder A] := {x : Raw A B U // Valid x}

def level (x : V A B U) : A := x.1.time

def key (x : V A B U) : U := x.1.key

def graph : SimpleGraph (V A B U) where
  Adj x y := rawAdj x.1 y.1
  symm := ⟨fun _ _ h => h.elim Or.inr Or.inl⟩
  loopless := ⟨fun _ h => h.elim (fun p => lt_irrefl _ p.1) (fun p => lt_irrefl _ p.1)⟩

theorem cliqueFree_four : (graph (A:=A) (B:=B) (U:=U)).CliqueFree 4 := by
  classical
  intro s hs
  obtain ⟨x, hx, hmax⟩ := s.exists_max_image level (Finset.card_pos.mp (by simp [hs.card_eq]))
  have h3 : (graph (A:=A) (B:=B) (U:=U)).IsNClique 3 (s.erase x) :=
    ⟨hs.isClique.subset (Finset.coe_subset.mpr <| Finset.erase_subset ..),
      by rw [Finset.card_erase_of_mem hx, hs.card_eq]⟩
  obtain ⟨y, z, w, hyz, hyw, hzw, he⟩ := SimpleGraph.is3Clique_iff.mp h3
  have lower (b) (hb : b ∈ ({y,z,w} : Finset _)) : x.1.lower b.1 := by
    rw [← he] at hb
    obtain ⟨hne, hbs⟩ := Finset.mem_erase.mp hb
    have hadj := hs.isClique hx hbs hne.symm
    exact (show x.1.lower b.1 ∨ b.1.lower x.1 from hadj).resolve_right
      (fun h => (not_lt_of_ge (hmax b hbs)) h.1)
  exact x.2 y.1 (lower y (by simp)) z.1 (lower z (by simp)) w.1 (lower w (by simp)) hyz hyw hzw

/-- Add one fresh marker of given timestamp, key, and exact list of old neighbors. -/
def add (t : A) (k : U) (s : Set B) (f : s → V A B U)
    (h : ∀ i j w, graph.Adj (f i) (f j) → graph.Adj (f i) (f w) →
      ¬graph.Adj (f j) (f w)) : V A B U := by
  refine ⟨.mk t k s (fun i => (f i).1), ?_⟩
  intro y hy z hz w hw hyz hyw hzw
  obtain ⟨i, rfl⟩ := hy.2
  obtain ⟨j, rfl⟩ := hz.2
  obtain ⟨l, rfl⟩ := hw.2
  exact h i j l hyz hyw hzw

@[simp] theorem level_add {t : A} {k : U} {s : Set B} {f : s → V A B U} {h} :
    level (add t k s f h) = t := rfl

@[simp] theorem key_add {t : A} {k : U} {s : Set B} {f : s → V A B U} {h} :
    key (add t k s f h) = k := rfl

theorem add_adj_iff {t : A} {k : U} {s : Set B} {f : s → V A B U} {h} {y : V A B U}
    (hy : level y < t) : graph.Adj (add t k s f h) y ↔ ∃ j, y = f j := by
  constructor
  · intro hx
    rcases (show _ ∨ _ from hx) with hp|hp
    · exact hp.2.imp fun _ he => Subtype.ext he
    · exact False.elim ((not_lt_of_ge hy.le) hp.1)
  · rintro ⟨j, hj⟩
    exact Or.inl ⟨hy, j, congrArg Subtype.val hj⟩

theorem not_adj_of_level_eq {x y : V A B U} (h : level x = level y) : ¬graph.Adj x y := by
  intro hxy
  rcases (show _ ∨ _ from hxy) with hp|hp
  · exact h.symm.not_lt hp.1
  · exact h.not_lt hp.1

end Erdos595.Staged
