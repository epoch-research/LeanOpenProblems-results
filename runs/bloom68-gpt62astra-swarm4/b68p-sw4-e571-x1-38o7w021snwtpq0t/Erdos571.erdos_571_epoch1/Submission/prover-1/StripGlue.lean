import Submission.SpineStrip
import Submission.StripContain

/-!
# Gluing two strips at a common fan

Rows overlap at exactly the last row of the first strip; arm slots and links do
not overlap. The hypothesis on actual vertices allows only the hub and ordered
leaves of that fan to be shared. In particular neither strip's path interiors
can meet the other strip, since they already avoid their own scaffold.
This module also exports the strip-to-caterpillar containment from `StripContain`.
-/

namespace Erdos571.Spine.Strip

open SimpleGraph Erdos571.SP Finset Function

variable {V : Type*} {G : SimpleGraph V} {k r s c t : ℕ}

/-- A strip vertex is either a scaffold label or interior to a routed link. -/
theorem mem_verts (P : Strip G k r c t) (v : V) :
    v ∈ P.verts ↔ (∃ a, P.g a = v) ∨ ∃ e, v ∈ (P.paths.path e).inside := by
  classical
  simp only [verts, mem_union, mem_image, mem_biUnion, mem_univ, true_and]

theorem label_mem_verts (P : Strip G k r c t) (a : Node r c t) : P.g a ∈ P.verts :=
  (P.mem_verts _).2 (.inl ⟨a, rfl⟩)

theorem inside_subset_verts (P : Strip G k r c t) (e : Link r c t) :
    (P.paths.path e).inside ⊆ P.verts := fun _ hv => (P.mem_verts _).2 (.inr ⟨e, hv⟩)

private theorem mem_stateVerts (P : Strip G k r c t) (i : Fin (r+1)) (v : V) :
    v ∈ (P.state i).verts ↔ v = P.g (.hub i) ∨ ∃ l, P.g (.main i l) = v := by
  classical
  simp only [Fan.verts, mem_insert, mem_image, mem_univ, true_and]
  rfl

private theorem inside_disjoint_state (P : Strip G k r c t) (e : Link r c t) (i : Fin (r+1)) :
    Disjoint (P.paths.path e).inside (P.state i).verts := by
  apply Finset.disjoint_left.mpr
  intro v hv hs
  rcases (mem_stateVerts P i v).1 hs with rfl | ⟨l, rfl⟩
  · exact P.paths.fresh e _ hv
  · exact P.paths.fresh e _ hv

/- The inclusions of the old labels. A state row on the left may be the
boundary row, whereas a cell (an arm slot or link row) on the left never is. -/
private def leftRow (s : ℕ) (i : Fin (r+1)) : Fin (r+s+1) := i.castLE (by omega)

private def leftNode (s : ℕ) : Node r c t → Node (r+s) c t
  | .hub i => .hub (leftRow s i)
  | .main i l => .main (leftRow s i) l
  | .tip i d => .tip (i.castAdd s) d

private def rightNode (r : ℕ) : Node s c t → Node (r+s) c t
  | .hub i => .hub (Fin.natAdd r i)
  | .main i l => .main (Fin.natAdd r i) l
  | .tip i d => .tip (Fin.natAdd r i) d

private def leftLink (s : ℕ) : Link r c t → Link (r+s) c t
  | .spine i l => .spine (i.castAdd s) l
  | .arm i d l => .arm (i.castAdd s) d l

private def rightLink (r : ℕ) : Link s c t → Link (r+s) c t
  | .spine i l => .spine (Fin.natAdd r i) l
  | .arm i d l => .arm (Fin.natAdd r i) d l

private theorem nodeCover (w : Node (r+s) c t) :
    (∃ a, leftNode s a = w) ∨ ∃ b, rightNode r b = w := by
  cases w with
  | hub i =>
    refine Fin.addCases (m := r) (n := s+1) ?_ ?_ i
    · exact fun j => .inl ⟨.hub j.castSucc, rfl⟩
    · exact fun j => .inr ⟨.hub j, rfl⟩
  | main i l =>
    refine Fin.addCases (m := r) (n := s+1) ?_ ?_ i
    · exact fun j => .inl ⟨.main j.castSucc l, rfl⟩
    · exact fun j => .inr ⟨.main j l, rfl⟩
  | tip i d =>
    refine Fin.addCases ?_ ?_ i
    · exact fun j => .inl ⟨.tip j d, rfl⟩
    · exact fun j => .inr ⟨.tip j d, rfl⟩

private theorem linkCover (e : Link (r+s) c t) :
    (∃ a, leftLink s a = e) ∨ ∃ b, rightLink r b = e := by
  cases e with
  | spine i l =>
    refine Fin.addCases ?_ ?_ i
    · exact fun j => .inl ⟨.spine j l, rfl⟩
    · exact fun j => .inr ⟨.spine j l, rfl⟩
  | arm i d l =>
    refine Fin.addCases ?_ ?_ i
    · exact fun j => .inl ⟨.arm j d l, rfl⟩
    · exact fun j => .inr ⟨.arm j d l, rfl⟩

variable (P : Strip G k r c t) (Q : Strip G k s c t)

/-- Use the first `r` states of `P`, then *all* `s+1` states of `Q`. -/
private def row : Fin (r+s+1) → Fan V t :=
  Fin.append (m := r) (n := s+1) (fun i => P.state i.castSucc) Q.state

private theorem row_right (i : Fin (s+1)) : row P Q (Fin.natAdd r i) = Q.state i :=
  Fin.append_right _ _ i

private theorem row_left (h : P.state (Fin.last r) = Q.state 0) (i : Fin (r+1)) :
    row P Q (leftRow s i) = P.state i := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · exact (row_right P Q 0).trans h.symm
  · exact Fin.append_left _ _ j

private def label : Node (r+s) c t → V
  | .hub i => (row P Q i).hub
  | .main i l => (row P Q i).leaf l
  | .tip i d => Fin.append (fun j => P.g (.tip j d)) (fun j => Q.g (.tip j d)) i

private theorem label_left (h : P.state (Fin.last r) = Q.state 0) (a : Node r c t) :
    label P Q (leftNode s a) = P.g a := by
  cases a with
  | hub i => exact congrArg Fan.hub (row_left P Q h i)
  | main i l => exact congrArg (fun F => F.leaf l) (row_left P Q h i)
  | tip i d => exact Fin.append_left _ _ i

private theorem label_right (b : Node s c t) : label P Q (rightNode r b) = Q.g b := by
  cases b with
  | hub i => exact congrArg Fan.hub (row_right P Q i)
  | main i l => exact congrArg (fun F => F.leaf l) (row_right P Q i)
  | tip i d => exact Fin.append_right _ _ i

private def route : Link (r+s) c t → Path G k
  | .spine i l => Fin.append (fun j => P.paths.path (.spine j l)) (fun j => Q.paths.path (.spine j l)) i
  | .arm i d l => Fin.append (fun j => P.paths.path (.arm j d l)) (fun j => Q.paths.path (.arm j d l)) i

private theorem route_left (a : Link r c t) : route P Q (leftLink s a) = P.paths.path a := by
  cases a <;> simp [leftLink, route]

private theorem route_right (b : Link s c t) : route P Q (rightLink r b) = Q.paths.path b := by
  cases b <;> simp [rightLink, route]

private theorem src_left (a : Link r c t) : (leftLink s a).src = leftNode s a.src := by cases a <;> rfl
private theorem dst_left (a : Link r c t) : (leftLink s a).dst = leftNode s a.dst := by cases a <;> rfl
private theorem src_right (b : Link s c t) : (rightLink r b).src = rightNode r b.src := by cases b <;> rfl
private theorem dst_right (b : Link s c t) : (rightLink r b).dst = rightNode r b.dst := by cases b <;> rfl

/-- Equal *actual* labels on different sides must represent the same formal
label in the joined strip. The order of the common fan identifies the layers. -/
private theorem cross_label (h : P.state (Fin.last r) = Q.state 0)
    (allowed : ∀ v ∈ P.verts, v ∈ Q.verts → v ∈ (P.state (Fin.last r)).verts)
    {a : Node r c t} {b : Node s c t} (eq : P.g a = Q.g b) : leftNode s a = rightNode r b := by
  have hv := allowed _ (P.label_mem_verts a) (eq ▸ Q.label_mem_verts b)
  rcases (mem_stateVerts P _ _).1 hv with hh | ⟨l, hl⟩
  · have hb : Q.g b = Q.g (.hub 0) := eq.symm.trans (hh.trans (congrArg Fan.hub h))
    rw [P.g.injective hh, Q.g.injective hb]; rfl
  · have hb : Q.g b = Q.g (.main 0 l) := eq.symm.trans (hl.symm.trans (congrArg (fun F => F.leaf l) h))
    rw [P.g.injective hl.symm, Q.g.injective hb]; rfl

private theorem label_injective (h : P.state (Fin.last r) = Q.state 0)
    (allowed : ∀ v ∈ P.verts, v ∈ Q.verts → v ∈ (P.state (Fin.last r)).verts) :
    Injective (label P Q) := by
  intro w z eq
  rcases nodeCover w with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;> rcases nodeCover z with ⟨b, rfl⟩ | ⟨b, rfl⟩ <;>
    simp only [label_left P Q h, label_right] at eq
  · exact congrArg _ (P.g.injective eq)
  · exact cross_label P Q h allowed eq
  · exact (cross_label P Q h allowed eq.symm).symm
  · exact congrArg _ (Q.g.injective eq)

private theorem inside_disjoint_other (i : Fin (r+1))
    (allowed : ∀ v ∈ P.verts, v ∈ Q.verts → v ∈ (P.state i).verts) (e : Link r c t) :
    Disjoint (P.paths.path e).inside Q.verts := by
  apply Finset.disjoint_left.mpr
  intro v hi hv
  exact Finset.disjoint_left.mp (inside_disjoint_state P e i) hi
    (allowed v (P.inside_subset_verts e hi) hv)

private theorem label_adj (i : Fin (r+s+1)) (l : Fin t) :
    G.Adj (label P Q (.hub i)) (label P Q (.main i l)) := by
  change G.Adj ((row P Q i).hub) ((row P Q i).leaf l)
  refine Fin.addCases (m := r) (n := s+1) ?_ ?_ i
  · intro j; simp only [row, Fin.append_left]; exact P.adj _ _
  · intro j; rw [row_right]; exact Q.adj _ _

/-- Concatenate strips whose only allowed intersection is their common ordered
fan. No positive-length assumption is needed on either strip. The decidable
equality parameter only selects the implementation of the finset union. -/
theorem exists_join [DecidableEq V] (h : P.state (Fin.last r) = Q.state 0)
    (allowed : ∀ v ∈ P.verts, v ∈ Q.verts → v ∈ (P.state (Fin.last r)).verts) :
    ∃ R : Strip G k (r+s) c t,
      R.state 0 = P.state 0 ∧ R.state (Fin.last (r+s)) = Q.state (Fin.last s) ∧
        R.verts ⊆ P.verts ∪ Q.verts := by
  have apartPQ := inside_disjoint_other P Q (Fin.last r) allowed
  have apartQP := inside_disjoint_other Q P 0 (fun v hv hp => h ▸ allowed v hp hv)
  let g : Node (r+s) c t ↪ V := ⟨label P Q, label_injective P Q h allowed⟩
  let L : LinkSystem G g Link.src Link.dst k := {
    path := route P Q
    start := by
      intro e
      change (route P Q e).start = label P Q e.src
      rcases linkCover e with ⟨a, rfl⟩ | ⟨b, rfl⟩
      · rw [route_left, src_left, label_left P Q h]; exact P.paths.start a
      · rw [route_right, src_right, label_right]; exact Q.paths.start b
    finish := by
      intro e
      change (route P Q e).finish = label P Q e.dst
      rcases linkCover e with ⟨a, rfl⟩ | ⟨b, rfl⟩
      · rw [route_left, dst_left, label_left P Q h]; exact P.paths.finish a
      · rw [route_right, dst_right, label_right]; exact Q.paths.finish b
    fresh := by
      intro e w
      change label P Q w ∉ (route P Q e).inside
      rcases linkCover e with ⟨a, rfl⟩ | ⟨b, rfl⟩ <;>
        rcases nodeCover w with ⟨x, rfl⟩ | ⟨y, rfl⟩ <;>
        simp only [route_left, route_right, label_left P Q h, label_right]
      · exact P.paths.fresh a x
      · exact Finset.disjoint_right.mp (apartPQ a) (Q.label_mem_verts y)
      · exact Finset.disjoint_right.mp (apartQP b) (P.label_mem_verts x)
      · exact Q.paths.fresh b y
    sep := by
      intro e f nef
      rcases linkCover e with ⟨a, rfl⟩ | ⟨b, rfl⟩ <;>
        rcases linkCover f with ⟨x, rfl⟩ | ⟨y, rfl⟩ <;> simp only [route_left, route_right]
      · exact P.paths.sep (fun eq => nef (congrArg _ eq))
      · exact (apartPQ a).mono_right (Q.inside_subset_verts y)
      · exact (apartQP b).mono_right (P.inside_subset_verts x)
      · exact Q.paths.sep (fun eq => nef (congrArg _ eq)) }
  let R : Strip G k (r+s) c t := ⟨g, label_adj P Q, L⟩
  refine ⟨R, row_left P Q h 0, row_right P Q (Fin.last s), ?_⟩
  intro v hv
  rcases (R.mem_verts v).1 hv with ⟨w, rfl⟩ | ⟨e, hi⟩
  · change label P Q w ∈ P.verts ∪ Q.verts
    rcases nodeCover w with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · rw [label_left P Q h]; exact mem_union_left _ (P.label_mem_verts a)
    · rw [label_right]; exact mem_union_right _ (Q.label_mem_verts b)
  · change v ∈ (route P Q e).inside at hi
    rcases linkCover e with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · rw [route_left] at hi; exact mem_union_left _ (P.inside_subset_verts a hi)
    · rw [route_right] at hi; exact mem_union_right _ (Q.inside_subset_verts b hi)

open scoped Classical in
/-- Instance-free version for an arbitrary host type, using classical finset union. -/
theorem exists_join_classical (h : P.state (Fin.last r) = Q.state 0)
    (allowed : ∀ v ∈ P.verts, v ∈ Q.verts → v ∈ (P.state (Fin.last r)).verts) :
    ∃ R : Strip G k (r+s) c t,
      R.state 0 = P.state 0 ∧ R.state (Fin.last (r+s)) = Q.state (Fin.last s) ∧
        R.verts ⊆ P.verts ∪ Q.verts :=
  P.exists_join Q h allowed

end Erdos571.Spine.Strip
