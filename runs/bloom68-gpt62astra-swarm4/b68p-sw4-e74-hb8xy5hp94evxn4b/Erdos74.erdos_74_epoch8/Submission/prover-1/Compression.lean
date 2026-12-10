import Submission.Core

/-!
# Bounded witnesses in a graph covered by short balls

If a finite region is covered by bounded-length paths to a bounded number of
centers, failure of bipartiteness already occurs on a bounded subset. This
holds after any bounded number of edge deletions as well: when a path uses a
deleted edge we may stop just before that edge and count its end as a new
center. Branching over the edges of the small witnesses compresses failure
of bipartiteness *after at most `k` deletions* into a bounded subset too.
-/

open SimpleGraph Finset
namespace E74

variable {V : Type*} {G : SimpleGraph V}

private theorem card_biUnion_le_const {α β : Type*} [DecidableEq β]
    (s : Finset α) (f : α → Finset β) (b : ℕ) (hf : ∀ x ∈ s, (f x).card ≤ b) :
    (s.biUnion f).card ≤ s.card * b := by
  calc
    _ ≤ ∑ x ∈ s, (f x).card := Finset.card_biUnion_le
    _ ≤ ∑ _x ∈ s, b := Finset.sum_le_sum hf
    _ = _ := by simp

/-- If a walk is interrupted by a deleted edge, retain its prefix and make
that endpoint a center. -/
private theorem truncate_walk (F : Finset (Sym2 V)) {u v : V} (p : G.Walk u v) :
    ∃ y, (y = v ∨ ∃ e ∈ F, y ∈ e) ∧
      ∃ q : (G.deleteEdges (↑F : Set (Sym2 V))).Walk u y,
        q.length ≤ p.length ∧ q.support ⊆ p.support := by
  classical
  induction p with
  | nil => exact ⟨_, Or.inl rfl, .nil, le_rfl, List.Subset.refl _⟩
  | @cons u w v huw p ih =>
    by_cases hf : s(u,w) ∈ F
    · exact ⟨u, Or.inr ⟨_, hf, by simp⟩, .nil, by simp, by simp⟩
    · obtain ⟨y, hy, q, hq, hs⟩ := ih
      refine ⟨y, hy, .cons (deleteEdges_adj.mpr ⟨huw, hf⟩) q, ?_, ?_⟩
      · simpa using hq
      · simpa using List.cons_subset_cons u hs

/-- A dominating family of paths remains such a family after deleting `F`,
if we also allow the endpoints of `F` as centers. -/
private theorem dom_delete {S X : Finset V} {R : ℕ} (h : Dom G S X R)
    (F : Finset (Sym2 V)) :
    ∃ Y : Finset V, Y.card ≤ X.card + 2*F.card ∧
      Dom (G.deleteEdges (↑F : Set (Sym2 V))) S Y R := by
  classical
  let Z := F.biUnion fun e => e.toFinset
  have hcard : Z.card ≤ F.card * 2 :=
    card_biUnion_le_const _ _ _ fun e _ => by rw [Sym2.card_toFinset]; split <;> decide
  refine ⟨X ∪ Z, (card_union_le X Z).trans (by omega), ?_⟩
  intro v hv
  obtain ⟨x, hx, p, hp, hs⟩ := h v hv
  obtain ⟨y, hy, q, hq, hs'⟩ := truncate_walk F p
  refine ⟨y, ?_, q, hq.trans hp, fun z hz => hs z (hs' hz)⟩
  rcases hy with rfl | ⟨e, he, hy⟩
  · exact mem_union_left _ hx
  · exact mem_union_right _ (mem_biUnion.mpr ⟨e, he, by simpa using hy⟩)

private def flipColor (a : Fin 2) : Fin 2 := if a = 0 then 1 else 0

private theorem eq_flip {a b : Fin 2} (h : a ≠ b) : a = flipColor b := by
  fin_cases a <;> fin_cases b <;> simp_all [flipColor]

/-- The color forced at the start of a path by the color at the end. -/
private def backColor {u v : V} : G.Walk u v → Fin 2 → Fin 2
  | .nil, a => a
  | .cons _ p, a => flipColor (backColor p a)

private theorem backColor_forced (c : V → Fin 2) {u v : V} (p : G.Walk u v)
    (h : ∀ x ∈ p.support, ∀ y ∈ p.support, G.Adj x y → c x ≠ c y) :
    c u = backColor p (c v) := by
  induction p with
  | nil => rfl
  | @cons u w v huw p ih =>
    rw [backColor, ← ih fun x hx y hy => h x (by simp [hx]) y (by simp [hy])]
    exact eq_flip (h u (by simp) w (by simp) huw)

/-- A non-bipartite graph of bounded radius around boundedly many centers has
a bounded non-bipartite witness. For each 2-color assignment on the centers,
the path parities prescribe the colors at all vertices. Include the two paths
to a violated edge, one such pair for each assignment. -/
private theorem small_nonbip {S Y : Finset V} {R : ℕ} (hd : Dom G S Y R)
    (hn : ¬ Hit G S ∅) :
    ∃ W : Finset V, W ⊆ S ∧ W.card ≤ 2^Y.card * (2*(R+1)) ∧ ¬ Hit G W ∅ := by
  classical
  choose center hc paths hp hs using (fun v : S => hd v v.property)
  let ext (a : ↥Y → Fin 2) (v : S) := backColor (paths v) (a ⟨center v, hc v⟩)
  have fail (a : ↥Y → Fin 2) : ∃ u v : S, G.Adj u v ∧ ext a u = ext a v := by
    by_contra! hok
    apply hn
    refine ⟨fun x => if hx : x ∈ S then ext a ⟨x, hx⟩ else 0, ?_⟩
    intro x hx y hy hadj _
    simpa [hx, hy] using hok (⟨x, hx⟩ : S) (⟨y, hy⟩ : S) hadj
  choose left right hedge hmono using fail
  let pt (v : S) := (paths v).support.toFinset
  have hpt (v : S) : pt v ⊆ S := by
    intro x hx
    exact hs v x (by simpa [pt] using hx)
  have hsz (v : S) : (pt v).card ≤ R+1 := by
    apply ((paths v).support.toFinset_card_le).trans
    simpa [Walk.length_support] using hp v
  let piece (a : ↥Y → Fin 2) := pt (left a) ∪ pt (right a)
  let W := Finset.univ.biUnion piece
  have hsub (a : ↥Y → Fin 2) : piece a ⊆ W := fun x hx =>
    Finset.mem_biUnion.mpr ⟨a, mem_univ _, hx⟩
  refine ⟨W, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨a, -, ha⟩ := mem_biUnion.mp hx
    rcases mem_union.mp ha with hl | hr
    · exact hpt _ hl
    · exact hpt _ hr
  · have b (a : ↥Y → Fin 2) : (piece a).card ≤ 2*(R+1) :=
      (card_union_le ..).trans (by have := hsz (left a); have := hsz (right a); omega)
    simpa [W] using card_biUnion_le_const univ piece (2*(R+1)) (fun a _ => b a)
  · intro ⟨c, h⟩
    let a : ↥Y → Fin 2 := fun y => c y
    have lift (v : S) (hv : pt v ⊆ W) : c v = ext a v := by
      apply backColor_forced
      intro x hx y hy hadj
      exact h x (hv <| by simpa [pt] using hx) y (hv <| by simpa [pt] using hy) hadj (by simp)
    have hl : pt (left a) ⊆ W := (subset_union_left (s₂ := pt (right a))).trans (hsub a)
    have hr : pt (right a) ⊆ W := (subset_union_right (s₁ := pt (left a))).trans (hsub a)
    have hw (v : S) (hm : pt v ⊆ W) : (v:V) ∈ W := hm <| by simp [pt]
    exact h _ (hw _ hl) _ (hw _ hr) (hedge a) (by simp)
      ((lift _ hl).trans ((hmono a).trans (lift _ hr).symm))

private theorem hit_delete_iff {S : Finset V} {F : Finset (Sym2 V)} :
    Hit (G.deleteEdges (↑F : Set (Sym2 V))) S ∅ ↔ Hit G S F := by
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨c, fun x hx y hy hxy hf => hc x hx y hy (deleteEdges_adj.mpr ⟨hxy, hf⟩) (by simp)⟩
  · rintro ⟨c, hc⟩
    exact ⟨c, fun x hx y hy hxy _ => hc x hx y hy (deleteEdges_adj.mp hxy).1
      (deleteEdges_adj.mp hxy).2⟩

/-- The bounded non-bipartite witness still exists with `F` exceptional edges
that no longer need to be hit. -/
private theorem small_avoiding {S X : Finset V} {R : ℕ} (hd : Dom G S X R)
    {F : Finset (Sym2 V)} (hn : ¬ Hit G S F) :
    ∃ W : Finset V, W ⊆ S ∧
      W.card ≤ 2^(X.card + 2*F.card) * (2*(R+1)) ∧ ¬ Hit G W F := by
  obtain ⟨Y, hy, hd'⟩ := dom_delete hd F
  obtain ⟨W, hw, hs, hb⟩ := small_nonbip hd' (fun h => hn (hit_delete_iff.mp h))
  refine ⟨W, hw, hs.trans ?_, fun h => hb (hit_delete_iff.mpr h)⟩
  gcongr; decide

/-- An upper bound for the number of vertices needed when one local witness
has at most `w` vertices and `j` further edge deletions are available. -/
private def treeBound (w : ℕ) : ℕ → ℕ
  | 0 => w
  | j+1 => w + w*w * treeBound w j

/-- Explicit bound for testing local repair of regions dominated at the
`t`-th scale. -/
def witBound (t : ℕ) : ℕ :=
  treeBound (2^(2*(t+1)+2*t) * (2*(rad (t+1)+1))) t

private theorem hit_mono_edges {S : Finset V} {F D : Finset (Sym2 V)} (hFD : F ⊆ D)
    (h : Hit G S F) : Hit G S D := by
  obtain ⟨c, hc⟩ := h
  exact ⟨c, fun x hx y hy hadj he => hc x hx y hy hadj (fun hm => he (hFD hm))⟩

/-- If a local test with no further edge deletions has a bounded witness,
branching on which edge of that witness is deleted handles extra deletions. -/
private theorem branch [DecidableEq V] {S : Finset V} {w k : ℕ}
    (base : ∀ F : Finset (Sym2 V), F.card ≤ k → ¬ Hit G S F →
      ∃ W : Finset V, W ⊆ S ∧ W.card ≤ w ∧ ¬ Hit G W F) :
    ∀ (j : ℕ) (F : Finset (Sym2 V)), F.card + j ≤ k →
      (¬ ∃ D : Finset (Sym2 V), D.card ≤ j ∧ Hit G S (F ∪ D)) →
      ∃ U : Finset V, U ⊆ S ∧ U.card ≤ treeBound w j ∧
        ¬ ∃ D : Finset (Sym2 V), D.card ≤ j ∧ Hit G U (F ∪ D) := by
  classical
  intro j
  induction j with
  | zero =>
    simpa [treeBound] using base
  | succ j ih =>
    intro F hj hn
    have miss : ¬ Hit G S F := fun h => hn ⟨∅, by simp, by simpa using h⟩
    obtain ⟨W, hw, hsize, hbad⟩ := base F (by omega) miss
    have child (e : Sym2 V) : ∃ U : Finset V, U ⊆ S ∧ U.card ≤ treeBound w j ∧
        ¬ ∃ D : Finset (Sym2 V), D.card ≤ j ∧ Hit G U (insert e F ∪ D) := by
      apply ih (insert e F) (by have := card_insert_le e F; omega)
      rintro ⟨D, hd, hh⟩
      refine hn ⟨insert e D, (card_insert_le ..).trans (by omega),
        hit_mono_edges ?_ hh⟩
      intro z hz; simp_all only [mem_union, mem_insert] ; tauto
    choose U hu hsz hno using child
    let allU := W ∪ W.sym2.biUnion U
    have sub₁ : W ⊆ allU := subset_union_left
    have sub₂ (e) (he : e ∈ W.sym2) : U e ⊆ allU := fun _ h =>
      mem_union_right _ (mem_biUnion.mpr ⟨e, he, h⟩)
    refine ⟨allU, ?_, ?_, ?_⟩
    · apply union_subset hw
      intro x hx
      obtain ⟨e, _, h⟩ := mem_biUnion.mp hx
      exact hu _ h
    · have hpair : W.sym2.card ≤ w*w := by
        rw [sym2_eq_image]
        exact card_image_le.trans (by simpa using Nat.mul_le_mul hsize hsize)
      exact (card_union_le ..).trans (Nat.add_le_add hsize <|
        (card_biUnion_le_const W.sym2 U _ (fun e _ => hsz e)).trans (Nat.mul_le_mul_right _ hpair))
    · rintro ⟨D, hd, c, hc⟩
      have ex : ∃ x ∈ W, ∃ y ∈ W, G.Adj x y ∧ s(x,y) ∉ F ∧ c x = c y := by
        by_contra! hok
        exact hbad ⟨c, hok⟩
      obtain ⟨x, hx, y, hy, hxy, hf, hm⟩ := ex
      let e := s(x,y)
      have heW : e ∈ W.sym2 := mk_mem_sym2_iff.mpr ⟨hx, hy⟩
      have heD : e ∈ D := by
        by_contra h
        exact hc x (sub₁ hx) y (sub₁ hy) hxy (by simpa [hf, e] using h) hm
      refine hno e ⟨D.erase e, ?_, c, ?_⟩
      · rw [card_erase_of_mem heD]; omega
      · intro u hU v hV huv habs
        apply hc _ (sub₂ e heW hU) _ (sub₂ e heW hV) huv
        simp_all only [not_or, mem_union, mem_insert, mem_erase] ; tauto

/-- To verify `Good` it suffices to hit the monochromatic edges on vertex
sets up to the universal bound `witBound t` with `t` edge deletions. -/
theorem good_of_small (G : SimpleGraph V)
    (h : ∀ t : ℕ, ∀ U : Finset V, U.card ≤ witBound t →
      ∃ F : Finset (Sym2 V), F.card ≤ t ∧ Hit G U F) : Good G := by
  classical
  intro t S X _hxSub hx hd
  let w := 2^(2*(t+1)+2*t) * (2*(rad (t+1)+1))
  have test (F : Finset (Sym2 V)) (hf : F.card ≤ t) (hn : ¬ Hit G S F) :
      ∃ W : Finset V, W ⊆ S ∧ W.card ≤ w ∧ ¬ Hit G W F := by
    obtain ⟨W, hW, hs, hb⟩ := small_avoiding hd hn
    refine ⟨W, hW, hs.trans ?_, hb⟩
    dsimp only [w]; gcongr; decide
  by_contra hn
  obtain ⟨U, _, hu, hbad⟩ := branch test t ∅ (by simp) (by simpa using hn)
  simpa using hbad (by simpa using h t U hu)

end E74
