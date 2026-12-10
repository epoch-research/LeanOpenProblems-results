import Submission.PortAPI

/-! Alternating frames for pairs of distinct edges in a bipartite matching. -/
namespace E184.Pair

/-- One chosen orientation, from the first core to the second, for each edge in `E`. -/
structure Sides (E : Edges) (c d : Nodes) where
  x : Edge → ℕ
  y : Edge → ℕ
  edge : ∀ e ∈ E, s(x e,y e) = e
  left : ∀ e ∈ E, x e ∈ c
  right : ∀ e ∈ E, y e ∈ d
  ne : ∀ e ∈ E, x e ≠ y e

/-- Relate a frame to its original edges before doing list-wide accounting. -/
structure Describes (c d : Nodes) (es : List Edge) (f : Frame) : Prop where
  valid : f.Valid
  fixed : f.fixed = es.toFinset
  good : ∀ j ∈ f.holes, (j.dom = c ∨ j.dom = d) ∧ j.allow = j.dom
  body : f.body.length ≤ 2 * es.length
  holes : f.holes.length ≤ es.length
  load : ∀ z : ℕ, (f.holes.flatMap Hole.tips).count z ≤ es.countP (fun e => decide (z ∈ e))

abbrev Duo := Edge × Edge

def listed (ps : List Duo) : List Edge := ps.flatMap fun p => [p.1,p.2]

@[simp] theorem listed_cons (p : Duo) (ps : List Duo) :
    listed (p :: ps) = p.1 :: p.2 :: listed ps := rfl

@[simp] theorem length_listed (ps : List Duo) : (listed ps).length = 2 * ps.length := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp only [listed_cons, List.length_cons, ih]; omega

namespace Sides
variable {E : Edges} {c d : Nodes} (D : Sides E c d)

private def ends (e : Edge) : List ℕ := [D.x e, D.y e]
private def word (p : Duo) : List ℕ := [D.x p.1, D.y p.1, D.y p.2, D.x p.2]
private def first : List Duo → ℕ → ℕ
  | [], a => a
  | p :: _, _ => D.x p.1
private def gaps (a : ℕ) : List Duo → List Hole
  | [] => []
  | p :: ps => ⟨D.y p.1, D.y p.2, d, d⟩ :: ⟨D.x p.2, D.first ps a, c, c⟩ :: gaps a ps

def frame (ps : List Duo) : Frame := ⟨ps.flatMap D.word, D.gaps (D.first ps 0) ps⟩

private theorem length_word (ps : List Duo) : (ps.flatMap D.word).length = 4 * ps.length := by
  induction ps <;> simp [word, Nat.mul_succ, *]

private theorem length_gaps (a : ℕ) (ps : List Duo) : (D.gaps a ps).length = 2 * ps.length := by
  induction ps <;> simp [gaps, Nat.mul_succ, *]

private theorem ends_mem {e : Edge} (he : e ∈ E) {z : ℕ} : z ∈ D.ends e ↔ z ∈ e := by
  conv_rhs => rw [← D.edge e he, Sym2.mem_iff]
  simp [ends]

private theorem word_perm (ps : List Duo) : (ps.flatMap D.word).Perm ((listed ps).flatMap D.ends) := by
  induction ps with
  | nil => rfl
  | cons p ps ih => exact (((List.Perm.swap _ _ _).trans ((ih.cons _).cons _)).cons _).cons _

private theorem first_mem (ps : List Duo) (a : ℕ) (ha : a ∈ c)
    (mem : ∀ e ∈ listed ps, e ∈ E) : D.first ps a ∈ c := by
  cases ps with
  | nil => exact ha
  | cons p ps => exact D.left p.1 (mem _ (by simp))

private theorem gap_sides (ps : List Duo) (a : ℕ) (ha : a ∈ c)
    (mem : ∀ e ∈ listed ps, e ∈ E) {j : Hole} (hj : j ∈ D.gaps a ps) :
    ((j.dom = c ∨ j.dom = d) ∧ j.allow = j.dom) ∧ j.x ∈ j.dom ∧ j.y ∈ j.dom := by
  induction ps with
  | nil => cases hj
  | cons p ps ih =>
    have mem' : ∀ e ∈ listed ps, e ∈ E := fun e he => mem e (by simp [he])
    rcases List.mem_cons.mp hj with rfl | h
    · exact ⟨⟨Or.inr rfl,rfl⟩, D.right _ (mem _ (by simp)), D.right _ (mem _ (by simp))⟩
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨⟨Or.inl rfl,rfl⟩, D.left _ (mem _ (by simp)), D.first_mem ps a ha mem'⟩
    · exact ih mem' h

/-- The gap tips follow the body word shifted one vertex around the cycle. -/
private theorem tips_shift (ps : List Duo) (a : ℕ) :
    D.first ps a :: (D.gaps a ps).flatMap Hole.tips = ps.flatMap D.word ++ [a] := by
  induction ps with
  | nil => rfl
  | cons p ps ih => exact congrArg (D.x p.1 :: D.y p.1 :: D.y p.2 :: D.x p.2 :: ·) ih

private theorem tips_perm (ps : List Duo) :
    ((D.frame ps).holes.flatMap Hole.tips).Perm (D.frame ps).body := by
  let a := D.first ps 0
  have ha : D.first ps a = a := by cases ps <;> rfl
  have h := D.tips_shift ps a
  rw [ha] at h
  exact List.Perm.cons_inv (h ▸ List.perm_append_singleton a (ps.flatMap D.word))

/-- Put the original matching edges first and the in-core gaps last. -/
private theorem edges_perm_aux (ps : List Duo) (a : ℕ) (mem : ∀ e ∈ listed ps, e ∈ E) :
    (wordEdges (ps.flatMap D.word ++ [a])).Perm (listed ps ++ (D.gaps a ps).map Hole.edge) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have h : wordEdges ((p::ps).flatMap D.word ++ [a]) =
        s(D.x p.1, D.y p.1) :: s(D.y p.1, D.y p.2) :: s(D.y p.2, D.x p.2) ::
        s(D.x p.2, D.first ps a) :: wordEdges (ps.flatMap D.word ++ [a]) := by cases ps <;> rfl
    rw [h, D.edge _ (mem p.1 (by simp)), Sym2.eq_swap (a := D.y p.2) (b := D.x p.2),
      D.edge _ (mem p.2 (by simp))]
    have h' := ih (fun e he => mem e (by simp [he]))
    exact (List.perm_cons_append_cons (l₁ := p.2 :: listed ps) _
      ((List.perm_cons_append_cons _ h').cons p.2)).cons p.1

private theorem edges_perm (ps : List Duo) (mem : ∀ e ∈ listed ps, e ∈ E) :
    let f := D.frame ps
    (wordEdges (f.body ++ f.body.head?.toList)).Perm (listed ps ++ f.holes.map Hole.edge) := by
  cases ps with
  | nil => rfl
  | cons p ps => exact D.edges_perm_aux (p :: ps) (D.x p.1) mem

/-- Close a nonempty even matching batch. In each pair, traverse one edge forward
and one backward, so the two kinds of gaps lie entirely in their respective cores. -/
theorem describes_frame (ps : List Duo) (hne : ps ≠ []) (mem : ∀ e ∈ listed ps, e ∈ E)
    (hd : (listed ps).Pairwise (fun e q => Disjoint e.toFinset q.toFinset)) :
    Describes c d (listed ps) (D.frame ps) := by
  let f := D.frame ps
  have ends_nd : ((listed ps).flatMap D.ends).Nodup := by
    apply List.nodup_flatMap.mpr
    refine ⟨fun e he => by simp [ends, D.ne e (mem e he)], hd.imp_of_mem ?_⟩
    intro e q he hq h z hze hzq
    exact Finset.disjoint_left.mp h (Sym2.mem_toFinset.mpr ((D.ends_mem (mem _ he)).mp hze))
      (Sym2.mem_toFinset.mpr ((D.ends_mem (mem _ hq)).mp hzq))
  have body : f.body.Nodup := (D.word_perm ps).nodup_iff.mpr ends_nd
  have bw : f.body.length = 4 * ps.length := D.length_word ps
  have hw : f.holes.length = 2 * ps.length := D.length_gaps _ ps
  have bl : 3 ≤ f.body.length := by have := List.length_pos_iff.mpr hne; omega
  have ep := D.edges_perm ps mem
  have both := List.nodup_append'.mp (ep.nodup_iff.mp (nodup_wordEdges_close body bl))
  have decomp : cedges f.body = (listed ps).toFinset ∪ (f.holes.map Hole.edge).toFinset := by
    ext e
    simpa only [cedges, pedges, List.mem_toFinset, List.mem_append, Finset.mem_union] using
      (ep.mem_iff (a := e))
  have ha : D.first ps 0 ∈ c := by
    cases ps with
    | nil => exact (hne rfl).elim
    | cons p ps => exact D.left _ (mem _ (by simp))
  have info {j : Hole} (hj : j ∈ f.holes) := D.gap_sides ps _ ha mem hj
  have tipsP := D.tips_perm ps
  have tipsN := tipsP.nodup_iff.mpr body
  refine ⟨⟨body, Or.inl bl, both.2.1, ?_⟩, ?_, fun j hj => (info hj).1, ?_, ?_, ?_⟩
  · intro j hj
    obtain ⟨⟨_, allow⟩, hx, hy⟩ := info hj
    have hn := (List.nodup_flatMap.mp tipsN).1 j hj
    refine ⟨?_, by simpa [Hole.tips] using hn, hx, hy, by rw [allow]⟩
    change j.edge ∈ cedges f.body
    rw [decomp]
    exact Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_map_of_mem hj))
  · change cedges f.body \ (f.holes.map Hole.edge).toFinset = _
    rw [decomp, Finset.union_sdiff_cancel_right]
    exact Finset.disjoint_left.mpr fun _ h k => both.2.2 (List.mem_toFinset.mp h) (List.mem_toFinset.mp k)
  · change f.body.length ≤ _
    rw [bw, length_listed]; omega
  · change f.holes.length ≤ _
    rw [hw, length_listed]
  · intro z
    by_cases hz : z ∈ f.holes.flatMap Hole.tips
    · obtain ⟨e, he, hz'⟩ := List.mem_flatMap.mp ((tipsP.trans (D.word_perm ps)).subset hz)
      apply (List.nodup_iff_count_le_one.mp tipsN z).trans
      exact List.countP_pos_iff.mpr ⟨e, he, decide_eq_true ((D.ends_mem (mem _ he)).mp hz')⟩
    · change (f.holes.flatMap Hole.tips).count z ≤ _
      simp [List.count_eq_zero_of_not_mem hz]

def single (e : Edge) : Frame := ⟨D.ends e, []⟩

theorem describes_single (e : Edge) (he : e ∈ E) : Describes c d [e] (D.single e) := by
  refine ⟨⟨by simp [single, ends, D.ne _ he], Or.inr ⟨rfl,rfl⟩, by simp [single], by simp [single]⟩,
    ?_, by simp [single], by simp [single, ends], by simp [single], by simp [single]⟩
  simp [Frame.fixed, single, ends, cedges, Sym2.eq_swap (a := D.y e) (b := D.x e), D.edge _ he]

end Sides
end E184.Pair
