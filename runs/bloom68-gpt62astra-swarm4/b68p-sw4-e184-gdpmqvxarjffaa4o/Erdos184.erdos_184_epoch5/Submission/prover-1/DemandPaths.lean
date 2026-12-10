import Submission.DempInitRuns

/-!
# Path partition with bounded endpoint load

At a vertex separate the edges to lower and to higher neighbors. Within each such
row, index edges in order of increasing width and group consecutive pairs. Color
all the edges simultaneously so each full pair has both colors. Interpreting the
colors as orientations, continue an incoming edge of block `j` along the outgoing
edge of block `j+1` in the same row. The interval between the endpoints of an edge
then strictly expands, with the new vertex outside the old interval. Hence maximal
runs are simple paths. Only the first and the last two blocks can supply loose ends.
-/

namespace Erdos184.Highmin
open SimpleGraph Finset DP

open scoped Classical in
/-- The edges of a finite simple graph partition into nontrivial simple paths with
at most eight paths ending at any one vertex. -/
theorem path_family {V : Type*} [Fintype V] (G : SimpleGraph V) : Nonempty (PathFamily G 8) := by
  classical
  let r (v : V) : ℕ := (Fintype.equivFin V v).val
  have rinj : Function.Injective r := Fin.val_injective.comp (Fintype.equivFin V).injective
  let E := {p : V × V // G.Adj p.1 p.2 ∧ r p.1 < r p.2}
  let lo (e : E) := e.val.1
  let hi (e : E) := e.val.2
  let w (e : E) := r (hi e) - r (lo e)
  let row (s : Bool) (e : E) := if s then hi e else lo e
  have increasing (e : E) : r (lo e) < r (hi e) := e.property.2
  have edge (e : E) : G.Adj (lo e) (hi e) := e.property.1
  have extE {e f : E} (hl : lo e = lo f) (hh : hi e = hi f) : e = f := Subtype.ext (Prod.ext hl hh)
  have uniq (s : Bool) {e f : E} (hs : row s e = row s f) (hw : w e = w f) : e = f := by
    have he := increasing e
    have hf := increasing f
    dsimp only [w] at hw
    cases s with
    | false =>
      change lo e = lo f at hs
      rw [hs] at he hw
      exact extE hs (rinj (by omega))
    | true =>
      change hi e = hi f at hs
      rw [hs] at he hw
      exact extE (rinj (by omega)) hs
  choose L hrow hsort using fun s => sorted_layout (row s) w (uniq s)
  obtain ⟨c, hc⟩ := color_layouts L
  let T : Turn E V := ⟨L, c, hc⟩
  have headEq (e : E) : T.head e = row (!T.color e) e := congrFun (hrow _) e
  have tailEq (e : E) : T.tail e = row (T.color e) e := congrFun (hrow _) e
  have ends (e : E) : (T.head e = lo e ∧ T.tail e = hi e) ∨
      (T.head e = hi e ∧ T.tail e = lo e) := by
    rw [headEq, tailEq]
    cases T.color e <;> simp [row]
  have pivot {e f : E} (h : T.Next e f) : row (T.color f) e = row (T.color f) f := by
    simpa only [headEq, tailEq, h.1] using h.2.1
  have grow {e f : E} (h : T.Next e f) : w e < w f := by
    have hb := h.2.2
    unfold Turn.endBlock Turn.startBlock at hb
    rw [h.1] at hb
    apply hsort (T.color f) (pivot h)
    change (L (T.color f)).idx e / 2 + 1 = (L (T.color f)).idx f / 2 at hb
    omega
  have frame {e f : E} (h : T.Next e f) :
      (lo e = lo f ∧ r (hi e) < r (hi f) ∧ T.head f = hi f) ∨
      (hi e = hi f ∧ r (lo f) < r (lo e) ∧ T.head f = lo f) := by
    have hw := grow h
    have hp := pivot h
    have he := increasing e
    have hf := increasing f
    dsimp only [w] at hw
    cases hcf : T.color f with
    | false =>
      have hl : lo e = lo f := by simpa [hcf, row] using hp
      rw [hl] at hw he
      exact Or.inl ⟨hl, by omega, by simp [headEq, hcf, row]⟩
    | true =>
      have hh : hi e = hi f := by simpa [hcf, row] using hp
      rw [hh] at hw he
      exact Or.inr ⟨hh, by omega, by simp [headEq, hcf, row]⟩
  let box (e : E) : Set V := {v | r (lo e) ≤ r v ∧ r v ≤ r (hi e)}
  have memLo (e : E) : lo e ∈ box e := ⟨le_rfl, (increasing e).le⟩
  have memHi (e : E) : hi e ∈ box e := ⟨(increasing e).le, le_rfl⟩
  let B : Geometry T G := {
    adj := fun e => by
      obtain ⟨hh, ht⟩ | ⟨hh, ht⟩ := ends e <;> rw [hh, ht]
      · exact edge e
      · exact (edge e).symm
    weight := w
    inc := grow
    box := box
    head_mem := fun e => by
      rcases ends e with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
      · exact memLo _
      · exact memHi _
    tail_mem := fun e => by
      rcases ends e with ⟨_, h⟩ | ⟨_, h⟩ <;> rw [h]
      · exact memHi _
      · exact memLo _
    nest := fun h v ⟨h₁, h₂⟩ => by
      rcases frame h with ⟨hl, hh, _⟩ | ⟨hh, hl, _⟩
      · exact ⟨hl ▸ h₁, h₂.trans hh.le⟩
      · exact ⟨hl.le.trans h₁, hh ▸ h₂⟩
    fresh := fun h ⟨h₁, h₂⟩ => by
      rcases frame h with ⟨_, hh, hf⟩ | ⟨_, hl, hf⟩
      · exact (not_le_of_gt hh) (hf ▸ h₂)
      · exact (not_le_of_gt hl) (hf ▸ h₁) }
  have atomEq (e : E) : T.atom e = s(lo e, hi e) := by
    unfold Turn.atom
    rcases ends e with ⟨hh, ht⟩ | ⟨hh, ht⟩ <;> rw [hh, ht]
    exact Sym2.eq_swap
  apply B.family
  · intro e f h
    rw [atomEq, atomEq, Sym2.eq_iff] at h
    obtain ⟨hl, hh⟩ | ⟨hl, hh⟩ := h
    · exact extE hl hh
    · have he := increasing e
      rw [hl, hh] at he
      exact (lt_asymm he (increasing f)).elim
  · intro x
    induction x using Sym2.inductionOn with
    | _ u v =>
      intro h
      have ha := G.mem_edgeSet.mp (mem_edgeFinset.mp h)
      obtain hlt | hgt := lt_or_gt_of_ne (rinj.ne ha.ne)
      · let e : E := ⟨(u, v), ha, hlt⟩
        exact ⟨e, atomEq e⟩
      · let e : E := ⟨(v, u), ha.symm, hgt⟩
        exact ⟨e, (atomEq e).trans Sym2.eq_swap⟩

end Erdos184.Highmin
