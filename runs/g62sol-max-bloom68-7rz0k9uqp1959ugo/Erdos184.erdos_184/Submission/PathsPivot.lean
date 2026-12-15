import Submission.PathsBasic

/-!
# Rotating a path at a pivot vertex

A path through a fixed pivot splits into two legs. If a new edge joins the
pivot to the tip of one leg, reverse the portion of that leg away from the
pivot. This exchanges two edges and moves just one endpoint. In particular,
the other leg and its attachment edge do not change.
-/

namespace Erdos184.Paths

open SimpleGraph

universe u

variable {V : Type u} {G : SimpleGraph V} {v : V}

structure Leg (G : SimpleGraph V) (v : V) where
  tip : V
  walk : G.Walk v tip
  simple : walk.IsPath

namespace Leg

open scoped Classical in
noncomputable def first (l : Leg G v) : Option V := if l.walk.Nil then none else some l.walk.snd

lemma pivot_not_mem (l : Leg G v) : v ∉ l.walk.support.tail := by
  have hn := l.simple.support_nodup
  rw [← l.walk.cons_tail_support, List.nodup_cons] at hn
  exact hn.1

lemma mem_tail_of_mem {l : Leg G v} {a : V} (ha : a ≠ v) (h : a ∈ l.walk.support) :
    a ∈ l.walk.support.tail := (l.walk.mem_support_iff.mp h).resolve_left ha

lemma not_nil_of_tip_ne {l : Leg G v} (h : l.tip ≠ v) : ¬l.walk.Nil :=
  fun hn => h ((l.simple.nil_iff_eq.mp hn).symm)

lemma first_eq_some_of_tip_ne {l : Leg G v} (h : l.tip ≠ v) : l.first = some l.walk.snd := by
  simp [first, not_nil_of_tip_ne h]

lemma first_spec {l : Leg G v} {y : V} (h : l.first = some y) :
    G.Adj v y ∧ y ∈ l.walk.support.tail ∧ s(v, y) ∈ l.walk.edges := by
  classical
  by_cases hn : l.walk.Nil
  · simp [first, hn] at h
  have hy : l.walk.snd = y := by simpa [first, hn] using h
  subst y
  refine ⟨Walk.adj_snd hn, ?_, ?_⟩
  · rw [← Walk.support_tail_of_not_nil _ hn]
    exact l.walk.tail.start_mem_support
  · have he := congrArg Walk.edges (Walk.cons_tail_eq l.walk hn)
    rw [Walk.edges_cons] at he
    rw [← he]
    exact List.mem_cons_self

/-- Reattach the leg by its old tip, reversing its part away from the pivot. -/
def turn (l : Leg G v) (hl : ¬l.walk.Nil) (hx : G.Adj v l.tip) : Leg G v :=
  ⟨l.walk.snd, .cons hx l.walk.tail.reverse, by
    apply l.simple.tail.reverse.cons
    rw [Walk.support_reverse, List.mem_reverse, Walk.support_tail_of_not_nil _ hl]
    exact l.pivot_not_mem⟩

lemma turn_tip (l : Leg G v) (hl : ¬l.walk.Nil) (hx : G.Adj v l.tip) :
    (l.turn hl hx).tip = l.walk.snd := rfl

lemma turn_inner (l : Leg G v) (hl : ¬l.walk.Nil) (hx : G.Adj v l.tip) {a : V} :
    a ∈ (l.turn hl hx).walk.support.tail ↔ a ∈ l.walk.support.tail := by
  change a ∈ l.walk.tail.reverse.support ↔ _
  rw [Walk.support_reverse, List.mem_reverse, Walk.support_tail_of_not_nil _ hl]

lemma turn_edges (l : Leg G v) (hl : ¬l.walk.Nil) (hx : G.Adj v l.tip) :
    ((l.turn hl hx).walk.edges : Multiset (Sym2 V)) + {s(v, l.walk.snd)} =
      (l.walk.edges : Multiset (Sym2 V)) + {s(v, l.tip)} := by
  have h := congrArg Walk.edges (Walk.cons_tail_eq l.walk hl)
  rw [Walk.edges_cons] at h
  calc
    _ = {s(v, l.tip)} + (l.walk.tail.edges : Multiset (Sym2 V)) + {s(v, l.walk.snd)} := by
      simp [turn, Walk.edges_cons, Walk.edges_reverse, Multiset.singleton_add]
    _ = (l.walk.edges : Multiset (Sym2 V)) + {s(v, l.tip)} := by
      rw [← h]
      change _ = ({s(v, l.walk.snd)} + (l.walk.tail.edges : Multiset (Sym2 V))) + _
      ac_rfl

end Leg

/-- A path either avoids the pivot or is presented as two legs joined there. -/
inductive PivotPiece (G : SimpleGraph V) (v : V)
  | off (p : Piece G) (avoid : v ∉ p.walk.support)
  | on (l r : Leg G v) (disj : l.walk.support.tail.Disjoint r.walk.support.tail)
      (nontrivial : l.tip ≠ v ∨ r.tip ≠ v)

namespace PivotPiece

private lemma join_isPath (l r : Leg G v)
    (hd : l.walk.support.tail.Disjoint r.walk.support.tail) :
    (l.walk.reverse.append r.walk).IsPath := by
  rw [Walk.isPath_def, Walk.support_append, List.nodup_append']
  refine ⟨l.simple.reverse.support_nodup, r.simple.support_nodup.tail, ?_⟩
  intro a ha hb
  have ha' : a ∈ l.walk.support := by simpa [Walk.support_reverse] using ha
  have hav : a ≠ v := fun e => r.pivot_not_mem (e ▸ hb)
  exact hd (Leg.mem_tail_of_mem hav ha') hb

private lemma join_ne (l r : Leg G v) (hd : l.walk.support.tail.Disjoint r.walk.support.tail)
    (hn : l.tip ≠ v ∨ r.tip ≠ v) : l.tip ≠ r.tip := by
  intro e
  have h : l.tip ≠ v := hn.elim id (fun hr => e ▸ hr)
  exact hd (Leg.mem_tail_of_mem h l.walk.end_mem_support)
    (e.symm ▸ Leg.mem_tail_of_mem (e ▸ h) r.walk.end_mem_support)

/-- Forget the split, giving an ordinary path piece. -/
def toPiece : PivotPiece G v → Piece G
  | .off p _ => p
  | .on l r hd hn => ⟨l.tip, r.tip, l.walk.reverse.append r.walk, join_isPath l r hd, join_ne l r hd hn⟩

/-- The first neighbor at the pivot for this endpoint's leg, if that leg is nonempty. -/
noncomputable def first (p : PivotPiece G v) (b : Bool) : Option V :=
  match p with
  | .off _ _ => none
  | .on l r _ _ => if b then r.first else l.first

/-- A path avoiding the pivot can be extended without any rotation. -/
def isOff (p : PivotPiece G v) : Prop := v ∉ p.toPiece.walk.support

lemma not_off_on (l r : Leg G v) (hd) (hn) : ¬(PivotPiece.on l r hd hn).isOff := by
  intro h
  exact h ((Walk.mem_support_append_iff l.walk.reverse r.walk).mpr (Or.inr r.walk.start_mem_support))

lemma exists_toPiece (p : Piece G) : ∃ q : PivotPiece G v, q.toPiece = p := by
  classical
  by_cases hv : v ∈ p.walk.support
  · obtain ⟨l, r, hL, hR, heq⟩ := p.simple.mem_support_iff_exists_append.mp hv
    let L : Leg G v := ⟨p.start, l.reverse, hL.reverse⟩
    let R : Leg G v := ⟨p.finish, r, hR⟩
    have hnodup := p.simple.support_nodup
    rw [heq, Walk.support_append, List.nodup_append'] at hnodup
    have hd : L.walk.support.tail.Disjoint R.walk.support.tail := by
      intro a ha hb
      apply hnodup.2.2 _ hb
      simpa [L, Walk.support_reverse] using (List.mem_of_mem_tail ha)
    have hn : L.tip ≠ v ∨ R.tip ≠ v := by
      change p.start ≠ v ∨ p.finish ≠ v
      by_cases h : p.start = v
      · exact Or.inr (fun h' => p.ne (h.trans h'.symm))
      · exact Or.inl h
    have hw : L.walk.reverse.append R.walk = p.walk := by simpa [L, R] using heq.symm
    refine ⟨.on L R hd hn, ?_⟩
    cases p
    dsimp [toPiece, L, R] at hw ⊢
    congr
  · exact ⟨.off p hv, rfl⟩

lemma first_or_off (p : PivotPiece G v) (b : Bool) (hne : p.toPiece.endpoint b ≠ v) :
    (∃ y, p.first b = some y) ∨ p.isOff := by
  cases p with
  | off p hv => exact Or.inr hv
  | on l r hd hn =>
    left
    cases b
    · exact ⟨_, Leg.first_eq_some_of_tip_ne hne⟩
    · exact ⟨_, Leg.first_eq_some_of_tip_ne hne⟩

lemma first_spec (p : PivotPiece G v) {b : Bool} {y : V} (h : p.first b = some y) :
    G.Adj v y ∧ s(v, y) ∈ p.toPiece.walk.edgeSet ∧ ¬p.isOff := by
  cases p with
  | off p hv => simp [first] at h
  | on l r hd hn =>
    refine ⟨?_, ?_, not_off_on _ _ _ _⟩
    all_goals cases b
    · exact (Leg.first_spec h).1
    · exact (Leg.first_spec h).1
    · have hl : s(v, y) ∈ l.walk.edges := (Leg.first_spec h).2.2
      change s(v,y) ∈ (l.walk.reverse.append r.walk).edges
      simp [Walk.edges_append, Walk.edges_reverse, hl]
    · have hr : s(v, y) ∈ r.walk.edges := (Leg.first_spec h).2.2
      change s(v,y) ∈ (l.walk.reverse.append r.walk).edges
      simp [Walk.edges_append, hr]

lemma first_inj (p : PivotPiece G v) {b c : Bool} {y : V}
    (hb : p.first b = some y) (hc : p.first c = some y) : b = c := by
  cases p with
  | off p hv => simp [first] at hb
  | on l r hd hn =>
    cases b <;> cases c
    · rfl
    · exact (hd (Leg.first_spec hb).2.1 (Leg.first_spec hc).2.1).elim
    · exact (hd (Leg.first_spec hc).2.1 (Leg.first_spec hb).2.1).elim
    · rfl

private lemma on_edges (l r : Leg G v) (hd) (hn) :
    (PivotPiece.on l r hd hn).toPiece.edges =
      (l.walk.edges : Multiset (Sym2 V)) + (r.walk.edges : Multiset (Sym2 V)) := by
  change ((l.walk.reverse.append r.walk).edges : Multiset (Sym2 V)) = _
  rw [Walk.edges_append, ← Multiset.coe_add, Walk.edges_reverse, Multiset.coe_reverse]

lemma rotate (p : PivotPiece G v) (b : Bool) {y : V}
    (hy : p.first b = some y) (hx : G.Adj v (p.toPiece.endpoint b)) :
    ∃ q : PivotPiece G v, q.toPiece.endpoint b = y ∧
      (∀ c ≠ b, q.toPiece.endpoint c = p.toPiece.endpoint c ∧ q.first c = p.first c) ∧
      q.toPiece.edges + {s(v, y)} = p.toPiece.edges + {s(v, p.toPiece.endpoint b)} := by
  classical
  cases p with
  | off p hv => simp [first] at hy
  | on l r hd hn =>
    cases b
    · change l.first = some y at hy
      have hl : ¬l.walk.Nil := by intro h; simp [Leg.first, h] at hy
      have he : l.walk.snd = y := by simpa [Leg.first, hl] using hy
      subst y
      let L := l.turn hl hx
      have hd' : L.walk.support.tail.Disjoint r.walk.support.tail :=
        fun _ ha hb => hd ((l.turn_inner hl hx).mp ha) hb
      have hL : L.tip ≠ v := (Walk.adj_snd hl).ne.symm
      refine ⟨.on L r hd' (Or.inl hL), rfl, ?_, ?_⟩
      · intro c hc
        cases c
        · exact (hc rfl).elim
        · exact ⟨rfl, rfl⟩
      · rw [on_edges, on_edges]
        change _ + _ + _ = _ + _ + {s(v, l.tip)}
        rw [add_right_comm, l.turn_edges hl hx, add_right_comm]
    · change r.first = some y at hy
      have hr : ¬r.walk.Nil := by intro h; simp [Leg.first, h] at hy
      have he : r.walk.snd = y := by simpa [Leg.first, hr] using hy
      subst y
      let R := r.turn hr hx
      have hd' : l.walk.support.tail.Disjoint R.walk.support.tail :=
        fun _ ha hb => hd ha ((r.turn_inner hr hx).mp hb)
      have hR : R.tip ≠ v := (Walk.adj_snd hr).ne.symm
      refine ⟨.on l R hd' (Or.inr hR), rfl, ?_, ?_⟩
      · intro c hc
        cases c
        · exact ⟨rfl, rfl⟩
        · exact (hc rfl).elim
      · rw [on_edges, on_edges]
        change _ + _ + _ = _ + _ + {s(v, r.tip)}
        rw [add_assoc, r.turn_edges hr hx, add_assoc]

lemma extend (p : Piece G) (b : Bool) (h : v ∉ p.walk.support)
    (hx : G.Adj v (p.endpoint b)) :
    ∃ q : Piece G, q.endpoint b = v ∧ (∀ c ≠ b, q.endpoint c = p.endpoint c) ∧
      q.edges = p.edges + {s(v, p.endpoint b)} := by
  cases b
  · refine ⟨⟨v, p.finish, .cons hx p.walk, p.simple.cons h,
      fun e => h (e ▸ p.walk.end_mem_support)⟩, rfl, ?_, ?_⟩
    · intro c hc
      cases c
      · exact (hc rfl).elim
      · rfl
    · rw [add_comm]
      rfl
  · change G.Adj v p.finish at hx
    refine ⟨⟨p.start, v, p.walk.concat hx.symm, p.simple.concat h hx.symm,
      fun e => h (e ▸ p.walk.start_mem_support)⟩, rfl, ?_, ?_⟩
    · intro c hc
      cases c
      · rfl
      · exact (hc rfl).elim
    · change ((p.walk.concat hx.symm).edges : Multiset (Sym2 V)) =
          (p.walk.edges : Multiset (Sym2 V)) + {s(v, p.finish)}
      rw [Walk.edges_concat, List.concat_eq_append, ← Multiset.coe_add, Multiset.coe_singleton, Sym2.eq_swap]

end PivotPiece

end Erdos184.Paths
