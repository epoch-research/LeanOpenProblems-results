import Submission.StarLoad
import Submission.WireBip

/-!
# The bipartite incidence graph of ordered four-stars

An undirected atom is a *pair* of related ordered states.  Taking its endpoints
in the supports does not identify any atoms: at a fixed endpoint, projecting to
the other endpoint is a bijection with the original targets, also after filtering.
`vx` and `vy` both use the label type `A ⊕ B` (the tags do not depend on which
endpoint is viewed).  There is no private-interior label on a single such atom.
-/

namespace Erdos713.StarBip
open StarAtom WireConflict Finset Function
open scoped Classical

variable {A B : Type*}

/-- Reverse the centers and swap the two coordinates of each middle edge. -/
noncomputable def transpose (L : Links A B) : Links B A := fun v u => (L u v).image Prod.swap

@[simp] theorem mem_transpose {L : Links A B} {u y : A} {v x : B} :
    (y,x) ∈ transpose L v u ↔ (x,y) ∈ L u v := by
  constructor
  · rintro h
    obtain ⟨⟨b,a⟩, hba, h⟩ := mem_image.mp h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact hba
  · exact fun h => mem_image.mpr ⟨(x,y), h, rfl⟩

@[simp] theorem transpose_transpose (L : Links A B) : transpose (transpose L) = L := by
  funext u v; ext ⟨x,y⟩; simp

@[simp] theorem leftFiber_transpose (L : Links A B) (v : B) (u y : A) :
    leftFiber (transpose L v u) y = rightFiber (L u v) y := by ext x; simp

/-- Reversal leaves slot order untouched. -/
@[simp] theorem rel_transpose {L : Links A B} {k : ℕ} {s : State A B k} {t : State B A k} :
    Rel (transpose L) t s ↔ Rel L s t := by simp only [StarAtom.Rel, mem_transpose]; tauto

/-- Actual atoms, with one and only one atom for each related pair of states. -/
abbrev F (L : Links A B) := {st : State A B 4 × State B A 4 // Rel L st.1 st.2}

/-- Raw left/right state label sets; also defined on states off the support. -/
noncomputable def stateX (s : State A B 4) : Finset (A ⊕ B) :=
  ({s.1} : Finset A).disjSum (univ.image s.2)
noncomputable def stateY (t : State B A 4) : Finset (A ⊕ B) :=
  (univ.image t.2).disjSum ({t.1} : Finset B)

@[simp] theorem inl_mem_stateX (s : State A B 4) (a : A) :
    Sum.inl a ∈ stateX s ↔ s.1 = a := by simp [stateX, eq_comm]
@[simp] theorem inr_mem_stateX (s : State A B 4) (b : B) :
    Sum.inr b ∈ stateX s ↔ ∃ i, s.2 i = b := by simp [stateX]
@[simp] theorem inl_mem_stateY (t : State B A 4) (a : A) :
    Sum.inl a ∈ stateY t ↔ ∃ i, t.2 i = a := by simp [stateY]
@[simp] theorem inr_mem_stateY (t : State B A 4) (b : B) :
    Sum.inr b ∈ stateY t ↔ t.1 = b := by simp [stateY, eq_comm]

theorem card_stateX_le (s : State A B 4) : (stateX s).card ≤ 5 := by
  simpa only [stateX, card_disjSum, card_singleton, card_univ, Fintype.card_fin] using
    Nat.add_le_add_left (card_image_le (s := univ) (f := s.2)) 1

theorem card_stateY_le (t : State B A 4) : (stateY t).card ≤ 5 := by
  simpa only [stateY, card_disjSum, card_singleton, card_univ, Fintype.card_fin] using
    Nat.add_le_add_right (card_image_le (s := univ) (f := t.2)) 1

/-- No cross-shore hypothesis is needed for tagged labels. The only possible
collisions along an atom are a center and an opposite leaf on the *same* shore. -/
theorem disjoint_of_rel {L : Links A B}
    (hsep : ∀ u v x y, (x,y) ∈ L u v → y ≠ u ∧ x ≠ v)
    {s : State A B 4} {t : State B A 4} (h : Rel L s t) :
    Disjoint (stateX s) (stateY t) := by
  apply disjoint_left.mpr
  rintro (a | b) hx hy
  · obtain ⟨i, hi⟩ := (inl_mem_stateY ..).mp hy
    exact (hsep _ _ _ _ (h.2.2 i)).1 (hi.trans ((inl_mem_stateX ..).mp hx).symm)
  · obtain ⟨i, hi⟩ := (inr_mem_stateX ..).mp hx
    exact (hsep _ _ _ _ (h.2.2 i)).2 (hi.trans ((inr_mem_stateY ..).mp hy).symm)

variable [Fintype A] [Fintype B]

/-- Only states with at least one incident atom are vertices. -/
abbrev Left (L : Links A B) := {s : State A B 4 // (targets L s).Nonempty}
abbrev Right (L : Links A B) := Left (transpose L)

noncomputable instance instFintypeF (L : Links A B) : Fintype (F L) :=
  inferInstanceAs (Fintype {st : State A B 4 × State B A 4 // Rel L st.1 st.2})
noncomputable instance instFintypeLeft (L : Links A B) : Fintype (Left L) :=
  inferInstanceAs (Fintype {s : State A B 4 // (targets L s).Nonempty})

/-- Undirected atoms and their two endpoints, using the actual conflict-counting API. -/
noncomputable def bip (L : Links A B) : Bip (Left L) (Right L) (F L) where
  left e := ⟨e.1.1, e.1.2, mem_targets.mpr e.2⟩
  right e := ⟨e.1.2, e.1.1, mem_targets.mpr (rel_transpose.mpr e.2)⟩

@[simp] theorem left_val (L : Links A B) (e : F L) : ((bip L).left e).1 = e.1.1 := rfl
@[simp] theorem right_val (L : Links A B) (e : F L) : ((bip L).right e).1 = e.1.2 := rfl

theorem left_surjective (L : Links A B) : Surjective (bip L).left := by
  intro s; obtain ⟨t, ht⟩ := s.2
  exact ⟨⟨(s.1,t), mem_targets.mp ht⟩, Subtype.ext rfl⟩
theorem right_surjective (L : Links A B) : Surjective (bip L).right := by
  intro t; obtain ⟨s, hs⟩ := t.2
  exact ⟨⟨(s,t.1), rel_transpose.mp (mem_targets.mp hs)⟩, Subtype.ext rfl⟩

/-- The two label functions in the signatures of `Bip.inBound` / `Bip.exists_return`. -/
noncomputable abbrev vx (L : Links A B) (s : Left L) : Finset (A ⊕ B) := stateX s.1
noncomputable abbrev vy (L : Links A B) (t : Right L) : Finset (A ⊕ B) := stateY t.1

@[simp] theorem card_vx (L : Links A B) (s : Left L) : (vx L s).card = 5 := by
  obtain ⟨t, ht⟩ := s.2
  simp [vx, stateX, card_image_of_injective _ (mem_targets.mp ht).1]
@[simp] theorem card_vy (L : Links A B) (t : Right L) : (vy L t).card = 5 := by
  obtain ⟨s, hs⟩ := t.2
  simp [vy, stateY, card_image_of_injective _ (mem_targets.mp hs).1]

theorem disjoint_endpoints (L : Links A B)
    (hsep : ∀ u v x y, (x,y) ∈ L u v → y ≠ u ∧ x ≠ v) (e : F L) :
    Disjoint (vx L ((bip L).left e)) (vy L ((bip L).right e)) := disjoint_of_rel hsep e.2

/-- The same disjointness for either traversal direction in the conflict net. -/
theorem disjoint_dart (L : Links A B)
    (hsep : ∀ u v x y, (x,y) ∈ L u v → y ≠ u ∧ x ≠ v) (e : F L ⊕ F L) :
    Disjoint ((Sum.elim (vx L) (vy L)) ((bip L).net.src e))
      ((Sum.elim (vx L) (vy L)) ((bip L).net.dst e)) := by
  cases e with
  | inl m => exact disjoint_endpoints L hsep m
  | inr m => exact (disjoint_endpoints L hsep m).symm

/-- Degree transport with any further restriction on the opposite state. -/
theorem card_left_filter (L : Links A B) (s : Left L) (P : State B A 4 → Prop) [DecidablePred P]
    [Fintype (F L)] [DecidablePred fun e : F L => (bip L).left e = s ∧ P ((bip L).right e).1] :
    #(univ.filter fun e : F L => (bip L).left e = s ∧ P ((bip L).right e).1) =
      #((targets L s.1).filter P) := by
  apply card_bij (fun e _ => e.1.2)
  · intro e he
    obtain ⟨h, hp⟩ := (mem_filter.mp he).2
    exact mem_filter.mpr ⟨congrArg Subtype.val h ▸ mem_targets.mpr e.2, hp⟩
  · intro e he f hf h
    exact Subtype.ext (Prod.ext (congrArg Subtype.val ((mem_filter.mp he).2.1.trans
      (mem_filter.mp hf).2.1.symm)) h)
  · intro t ht
    obtain ⟨h, hp⟩ := mem_filter.mp ht
    exact ⟨⟨(s.1,t), mem_targets.mp h⟩, mem_filter.mpr ⟨mem_univ _, Subtype.ext rfl, hp⟩, rfl⟩

theorem card_right_filter (L : Links A B) (t : Right L) (P : State A B 4 → Prop) [DecidablePred P]
    [Fintype (F L)] [DecidablePred fun e : F L => (bip L).right e = t ∧ P ((bip L).left e).1] :
    #(univ.filter fun e : F L => (bip L).right e = t ∧ P ((bip L).left e).1) =
      #((targets (transpose L) t.1).filter P) := by
  apply card_bij (fun e _ => e.1.1)
  · intro e he
    obtain ⟨h, hp⟩ := (mem_filter.mp he).2
    exact mem_filter.mpr ⟨congrArg Subtype.val h ▸ mem_targets.mpr (rel_transpose.mpr e.2), hp⟩
  · intro e he f hf h
    exact Subtype.ext (Prod.ext h (congrArg Subtype.val ((mem_filter.mp he).2.1.trans
      (mem_filter.mp hf).2.1.symm)))
  · intro s hs
    obtain ⟨h, hp⟩ := mem_filter.mp hs
    exact ⟨⟨(s,t.1), rel_transpose.mp (mem_targets.mp h)⟩,
      mem_filter.mpr ⟨mem_univ _, Subtype.ext rfl, hp⟩, rfl⟩

/-- Degree on the original, untrimmed atom set (a natural number). -/
noncomputable abbrev degX (L : Links A B) (s : Left L) := #(univ.filter fun e : F L => (bip L).left e = s)
noncomputable abbrev degY (L : Links A B) (t : Right L) := #(univ.filter fun e : F L => (bip L).right e = t)

theorem degX_eq (L : Links A B) (s : Left L) : degX L s = #(targets L s.1) := by
  simpa using card_left_filter L s (fun _ => True)
theorem degY_eq (L : Links A B) (t : Right L) : degY L t = #(targets (transpose L) t.1) := by
  simpa using card_right_filter L t (fun _ => True)

theorem natCard_left (L : Links A B) (s : Left L) :
    Nat.card {e : F L // (bip L).left e = s} = #(targets L s.1) := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]; exact degX_eq L s
theorem natCard_right (L : Links A B) (t : Right L) :
    Nat.card {e : F L // (bip L).right e = t} = #(targets (transpose L) t.1) := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]; exact degY_eq L t

/-- `hitX` fixes the left state and tests the *right* state; `hitY` does the reverse. -/
noncomputable abbrev hitX (L : Links A B) (s : Left L) (z : A ⊕ B) :=
  #(univ.filter fun e : F L => (bip L).left e = s ∧ z ∈ vy L ((bip L).right e))
noncomputable abbrev hitY (L : Links A B) (t : Right L) (z : A ⊕ B) :=
  #(univ.filter fun e : F L => (bip L).right e = t ∧ z ∈ vx L ((bip L).left e))

/- The next four lemmas accept the caller's `univ` and filter instances.  This
matters e.g. on finite rectangle subtypes with non-classical equality decisions. -/
private theorem card_test_irrel {E : Type*} {P : E → Prop} {I J : Fintype E} {D D' : DecidablePred P} :
    #(@Finset.filter E P D (@univ E I)) = #(@Finset.filter E P D' (@univ E J)) := by
  cases Subsingleton.elim I J; cases Subsingleton.elim D D'; rfl

theorem card_eq_degX (L : Links A B) (s : Left L) [Fintype (F L)]
    [DecidablePred fun e : F L => (bip L).left e = s] :
    #(univ.filter fun e : F L => (bip L).left e = s) = degX L s := card_test_irrel
theorem card_eq_degY (L : Links A B) (t : Right L) [Fintype (F L)]
    [DecidablePred fun e : F L => (bip L).right e = t] :
    #(univ.filter fun e : F L => (bip L).right e = t) = degY L t := card_test_irrel
theorem card_eq_hitX (L : Links A B) (s : Left L) (z : A ⊕ B) [Fintype (F L)]
    [DecidablePred fun e : F L => (bip L).left e = s ∧ z ∈ vy L ((bip L).right e)] :
    #(univ.filter fun e : F L => (bip L).left e = s ∧ z ∈ vy L ((bip L).right e)) =
      hitX L s z := card_test_irrel
theorem card_eq_hitY (L : Links A B) (t : Right L) (z : A ⊕ B) [Fintype (F L)]
    [DecidablePred fun e : F L => (bip L).right e = t ∧ z ∈ vx L ((bip L).left e)] :
    #(univ.filter fun e : F L => (bip L).right e = t ∧ z ∈ vx L ((bip L).left e)) =
      hitY L t z := card_test_irrel

theorem hitX_center_eq (L : Links A B) (s : Left L) (v : B) :
    hitX L s (.inr v) = #((targets L s.1).filter fun t => t.1 = v) := by
  simpa only [hitX, vy, inr_mem_stateY] using card_left_filter L s (fun t => t.1 = v)
theorem hitX_leaf_eq (L : Links A B) (s : Left L) (a : A) :
    hitX L s (.inl a) = #((targets L s.1).filter fun t => ∃ i, t.2 i = a) := by
  simpa only [hitX, vy, inl_mem_stateY] using card_left_filter L s (fun t => ∃ i, t.2 i = a)
theorem hitY_center_eq (L : Links A B) (t : Right L) (u : A) :
    hitY L t (.inl u) = #((targets (transpose L) t.1).filter fun s => s.1 = u) := by
  simpa only [hitY, vx, inl_mem_stateX] using card_right_filter L t (fun s => s.1 = u)
theorem hitY_leaf_eq (L : Links A B) (t : Right L) (b : B) :
    hitY L t (.inr b) = #((targets (transpose L) t.1).filter fun s => ∃ i, s.2 i = b) := by
  simpa only [hitY, vx, inr_mem_stateX] using card_right_filter L t (fun s => ∃ i, s.2 i = b)

/-- With the tag known, only bounds for that particular center or leaf are needed. -/
theorem hitX_center_le (L : Links A B) (s : Left L) (v : B) {p : ℕ}
    (hp : ∀ x, (leftFiber (L s.1.1 v) x).card ≤ p) : hitX L s (.inr v) ≤ p^4 :=
  (hitX_center_eq L s v).trans_le (card_targets_center_le L s.1 v hp)
theorem hitX_leaf_le (L : Links A B) (s : Left L) (a : A) {r l d : ℕ}
    (hsplit : LeftDegreeSplit L r l) (hd : (leafCenters L s.1.1 a).card ≤ d) (hl : 3 < l) :
    hitX L s (.inl a) ≤ 4*(d*r^3 + degX L s / (l-3)) := by
  rw [hitX_leaf_eq, degX_eq]; exact card_targets_leaf_le L s.1 a hsplit hd hl
theorem hitY_center_le (L : Links A B) (t : Right L) (u : A) {p : ℕ}
    (hp : ∀ y, (leftFiber (transpose L t.1.1 u) y).card ≤ p) : hitY L t (.inl u) ≤ p^4 :=
  (hitY_center_eq L t u).trans_le (card_targets_center_le (transpose L) t.1 u hp)
theorem hitY_leaf_le (L : Links A B) (t : Right L) (b : B) {r l d : ℕ}
    (hsplit : LeftDegreeSplit (transpose L) r l) (hd : (leafCenters (transpose L) t.1.1 b).card ≤ d)
    (hl : 3 < l) : hitY L t (.inr b) ≤ 4*(d*r^3 + degY L t / (l-3)) := by
  rw [hitY_leaf_eq, degY_eq]; exact card_targets_leaf_le (transpose L) t.1 b hsplit hd hl

/-- Per-label conditional load, in the original natural degree at the fixed state.
Because the two tags are disjoint, one can use `max` rather than `+`. -/
theorem hitX_le (L : Links A B) (s : Left L) (z : A ⊕ B) {p r l d : ℕ}
    (hp : ∀ v x, (leftFiber (L s.1.1 v) x).card ≤ p)
    (hsplit : LeftDegreeSplit L r l) (hd : ∀ y, (leafCenters L s.1.1 y).card ≤ d) (hl : 3 < l) :
    hitX L s z ≤ max (p^4) (4*(d*r^3 + degX L s / (l-3))) := by
  cases z with
  | inl a => exact (hitX_leaf_le L s a hsplit (hd a) hl).trans (le_max_right ..)
  | inr v => exact (hitX_center_le L s v (hp v)).trans (le_max_left ..)

/-- Fixed right state: left fibers and leaf-center supply are taken in `transpose L`. -/
theorem hitY_le (L : Links A B) (t : Right L) (z : A ⊕ B) {p r l d : ℕ}
    (hp : ∀ u y, (leftFiber (transpose L t.1.1 u) y).card ≤ p)
    (hsplit : LeftDegreeSplit (transpose L) r l)
    (hd : ∀ x, (leafCenters (transpose L) t.1.1 x).card ≤ d) (hl : 3 < l) :
    hitY L t z ≤ max (p^4) (4*(d*r^3 + degY L t / (l-3))) := by
  cases z with
  | inl u => exact (hitY_center_le L t u (hp u)).trans (le_max_left ..)
  | inr b => exact (hitY_leaf_le L t b hsplit (hd b) hl).trans (le_max_right ..)

end Erdos713.StarBip
