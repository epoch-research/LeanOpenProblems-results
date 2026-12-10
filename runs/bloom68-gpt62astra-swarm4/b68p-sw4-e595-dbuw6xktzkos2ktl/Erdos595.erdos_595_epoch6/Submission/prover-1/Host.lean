import FormalConjecturesUtil

/-! A universal layered graph for triangle-free one-vertex extension data.
Vertices are trees; the list of children of the root prescribes its lower neighbors.
The validity condition only has to be checked at the root of each tree.
-/

namespace Erdos595Host
open SimpleGraph Set Function

private inductive Raw (R J D T : Type) where
  | node (k : R) (tag : J) (copy : T) (child : D → Option (Raw R J D T)) : Raw R J D T

namespace Raw
variable {R J D T : Type}

private def height : Raw R J D T → R
  | .node k _ _ _ => k

private def children : Raw R J D T → D → Option (Raw R J D T)
  | .node _ _ _ f => f

variable [LinearOrder R]

private def Earlier (x y : Raw R J D T) : Prop := height x < height y ∧ some x ∈ range (children y)
private def Linked (x y : Raw R J D T) : Prop := Earlier x y ∨ Earlier y x
private def Good (x : Raw R J D T) : Prop := ¬ ∃ a b c, Earlier a x ∧ Earlier b x ∧ Earlier c x ∧
    Linked a b ∧ Linked a c ∧ Linked b c

private abbrev Vert (R J D T : Type) [LinearOrder R] := {x : Raw R J D T // Good x}

private def graph : SimpleGraph (Vert R J D T) where
  Adj x y := Linked x.val y.val
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => by rcases h with h|h <;> exact (lt_irrefl _) h.1⟩

private theorem k4free : (graph (R := R) (J := J) (D := D) (T := T)).CliqueFree 4 := by
  classical
  intro s hs
  obtain ⟨w, hw, hmax⟩ := s.exists_max_image (fun x ↦ height x.val)
    (Finset.card_pos.mp (by rw [hs.card_eq]; decide))
  have hc : graph.IsNClique 3 (s.erase w) := hs.erase_of_mem hw
  obtain ⟨a,b,c,hab,hac,hbc,hh⟩ := is3Clique_iff.mp hc
  have ha : a ∈ s.erase w := hh ▸ (by simp)
  have hb : b ∈ s.erase w := hh ▸ (by simp)
  have hcc : c ∈ s.erase w := hh ▸ (by simp)
  have hprev {x} (hx : x ∈ s.erase w) : Earlier x.val w.val := by
    obtain ⟨hxw,hxs⟩ := Finset.mem_erase.mp hx
    rcases (hs.isClique (show x ∈ (s : Set _) from hxs) (show w ∈ (s : Set _) from hw) hxw :
      Linked x.val w.val) with h|h
    · exact h
    · exact False.elim ((hmax x hxs).not_gt h.1)
  exact w.property ⟨a.val,b.val,c.val,hprev ha,hprev hb,hprev hcc,hab,hac,hbc⟩

omit [LinearOrder R] in
private theorem injectNode {k : R} {f : J → D → Option (Raw R J D T)} :
    Injective (fun p : J × T => Raw.node k p.1 p.2 (f p.1)) := by
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  injection h with _ ha hb
  exact Prod.ext ha hb

end Raw

/-- A set-sized `K₄`-free host with large simultaneous families of twins realizing
specified triangle-free lower neighborhoods. All vertices on one level are independent. -/
theorem exists_host (R J D T : Type) [LinearOrder R] [Nonempty R] [Nonempty J] [Infinite T] :
    ∃ (V : Type) (_ : Infinite V) (G : SimpleGraph V) (level : V → R), G.CliqueFree 4 ∧
      (∀ (k : R) (f : J → D → Option V), (∀ t d v, f t d = some v → level v < k) →
        (∀ t, ¬ ∃ x y z : V, (some x ∈ Set.range (f t)) ∧ (some y ∈ Set.range (f t)) ∧
          (some z ∈ Set.range (f t)) ∧ G.Adj x y ∧ G.Adj x z ∧ G.Adj y z) →
        ∃ Z : J → T → V, Function.Injective (Function.uncurry Z) ∧ (∀ t q, level (Z t q) = k) ∧
          (∀ t q x, level x < k → (G.Adj x (Z t q) ↔ some x ∈ Set.range (f t)))) ∧
      (∀ x y : V, level x = level y → ¬ G.Adj x y) := by
  classical
  let V := Raw.Vert R J D T
  let r₀ := Classical.choice ‹Nonempty R›
  let t₀ := Classical.choice ‹Nonempty J›
  let empty (q : T) : Raw R J D T := .node r₀ t₀ q fun _ ↦ none
  have isempty (q : T) : Raw.Good (empty q) := by
    rintro ⟨a,_,_,⟨_,d,hd⟩,_⟩
    contradiction
  let emb (q : T) : V := ⟨empty q,isempty q⟩
  have injemb : Injective emb := by
    intro x y h
    have h' := congrArg Subtype.val h
    change Raw.node r₀ t₀ x (fun _ : D => none) = Raw.node r₀ t₀ y (fun _ : D => none) at h'
    injection h'
  refine ⟨V,Infinite.of_injective emb injemb,Raw.graph,fun x ↦ Raw.height x.val,Raw.k4free,?_,?_⟩
  · intro k f hlev htf
    let f' (t : J) (d : D) : Option (Raw R J D T) := (f t d).map Subtype.val
    let N (t : J) (q : T) : Raw R J D T := .node k t q (f' t)
    have hlift {u : Raw R J D T} {t : J} (hu : some u ∈ Set.range (f' t)) :
        ∃ x : V, x.val = u ∧ some x ∈ Set.range (f t) := by
      obtain ⟨d,hd⟩ := hu
      change (f t d).map Subtype.val = some u at hd
      cases e : f t d with
      | none => simp [e] at hd
      | some x => exact ⟨x,by simpa [e] using hd,d,e⟩
    have good (t : J) (q : T) : Raw.Good (N t q) := by
      rintro ⟨x,y,z,⟨_,hx⟩,⟨_,hy⟩,⟨_,hz⟩,a,b,c⟩
      obtain ⟨x',rfl,hx'⟩ := hlift hx
      obtain ⟨y',rfl,hy'⟩ := hlift hy
      obtain ⟨z',rfl,hz'⟩ := hlift hz
      exact htf t ⟨x',y',z',hx',hy',hz',a,b,c⟩
    let Z (t : J) (q : T) : V := ⟨N t q,good t q⟩
    refine ⟨Z, fun p p' h ↦ Raw.injectNode (k := k) (f := f') (congrArg Subtype.val h),
      fun _ _ ↦ rfl, ?_⟩
    intro t q x hx
    change Raw.Earlier x.val (N t q) ∨ Raw.Earlier (N t q) x.val ↔ _
    constructor
    · rintro (⟨_,hu⟩|h)
      · obtain ⟨y,hy,hy'⟩ := hlift hu
        rwa [← Subtype.ext hy]
      · exact False.elim (hx.not_gt h.1)
    · rintro ⟨d,hd⟩
      exact Or.inl ⟨hx,d,by change (f t d).map _ = _; simp [hd]⟩
  · intro x y heq
    rintro (⟨h,_⟩|⟨h,_⟩)
    · exact h.ne heq
    · exact h.ne heq.symm

end Erdos595Host
