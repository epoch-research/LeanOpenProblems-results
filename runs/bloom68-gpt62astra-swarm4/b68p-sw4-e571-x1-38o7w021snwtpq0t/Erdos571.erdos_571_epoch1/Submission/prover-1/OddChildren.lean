import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Tactic

/-!
# Fresh children with common rich endpoints (§§4–5)

All degrees count **distinct vertices**, in finite sets, and `rich` is an arbitrary
relation (in particular it may depend on the path abundance amplitude). Density bounds
are cross-multiplied in `ℕ`; there is no rounding loss even at height zero.

* `select_children` consumes the first-step witnesses in the graph at `v`. A request
  list with entries `some m` and `none` gives actual rooted groups of the prescribed
  sizes and naked singletons. `select_children_clean` also cleans arbitrary old
  vertices out of the tips at positive height. `select_groups` is the incidence core.
* `select_neighbors` is the ungrouped linear-scale variant at `w`.
* `Box.child` and `Box.rep` label the answer by request and layer. `Stems` certifies
  actual edges, `Box.rep_injective` proves global injectivity, and `Box.red` gives
  the complete rich relation to the final tips (not one tip set per child).

We transpose the pigeonholing: for *each row* first count the fibers containing
many of its rich candidates. Averaging picks a fresh key common to many such rows;
average repeatedly **within its fiber** on those rows. This only needs a linear
threshold on `d` and never needs a lower threshold on the number of rows.
-/

namespace Erdos571.OddChildren
open Finset
noncomputable section

variable {V : Type*} [DecidableEq V]

/-- Loss from averaging after removing forbidden values and the row's own tip. -/
def loss (K Q : ℕ) := 2 * Q * K

open Classical in
/-- A finite set of distinct values, all compatible with one and the same tip set. -/
structure Common (X Y W : Finset V) (rich : V → V → Prop) (n : ℕ) (S Z : Finset V) : Prop where
  subset : S ⊆ X
  card_eq : #S = n
  tips : Z ⊆ Y
  avoids : Disjoint S (W ∪ Z)
  red : ∀ x ∈ S, ∀ y ∈ Z, rich x y

/-- Recover layer labels in an `n`-element finset, without choosing with replacement. -/
def enumerate {S : Finset V} {n : ℕ} (card : #S = n) : Fin n ↪ V :=
  (S.equivFinOfCardEq card).symm.toEmbedding.trans (Function.Embedding.subtype _)

omit [DecidableEq V] in
theorem enumerate_mem {S : Finset V} {n : ℕ} (card : #S = n) (i : Fin n) : enumerate card i ∈ S :=
  ((S.equivFinOfCardEq card).symm i).property

open Classical in
private theorem pick_value (X Y W : Finset V) (r : V → V → Prop) [DecidableRel r] {s K Q : ℕ}
    (room : 2*Q*(#W+1) < s) (hn : Y.Nonempty) (cap : #X ≤ K*s)
    (deg : ∀ y ∈ Y, s ≤ Q * #(X.filter fun x ↦ r x y)) :
    ∃ x ∈ X, x ∉ W ∧ ∃ T ⊆ Y, #Y ≤ loss K Q * #T ∧ x ∉ T ∧ ∀ y ∈ T, r x y := by
  let safe := fun x y ↦ r x y ∧ x ∉ W ∧ x ≠ y
  have hd (y) (hy : y ∈ Y) : s ≤ 2*Q * #(X.bipartiteBelow safe y) := by
    have sub : X.filter (fun x ↦ r x y) ⊆ X.bipartiteBelow safe y ∪ insert y W := by
      intro x hx
      by_cases hw : x ∈ insert y W
      · exact mem_union_right _ hw
      · simp only [mem_insert, not_or] at hw
        exact mem_union_left _ ((mem_bipartiteBelow safe).mpr ⟨(mem_filter.mp hx).1, (mem_filter.mp hx).2, hw.2, hw.1⟩)
    have h := (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add_left (card_insert_le y W) _))
    nlinarith only [deg y hy, Nat.mul_le_mul_left Q h, room]
  have hs : 0 < s := (Nat.zero_le _).trans_lt room
  obtain ⟨y, hy⟩ := hn
  have hX : X.Nonempty := (card_pos.mp (Nat.pos_of_mul_pos_left (hs.trans_le (deg y hy)))).mono (filter_subset ..)
  obtain ⟨x, hx, best⟩ := X.exists_max_image (fun x ↦ #(Y.bipartiteAbove safe x)) hX
  let T := Y.bipartiteAbove safe x
  have frac : #Y ≤ loss K Q * #T := by
    apply Nat.le_of_mul_le_mul_left (c := s) _ hs
    calc
      s * #Y = ∑ _y ∈ Y, s := by simp [mul_comm]
      _ ≤ ∑ y ∈ Y, 2*Q * #(X.bipartiteBelow safe y) := sum_le_sum hd
      _ = 2*Q * ∑ x ∈ X, #(Y.bipartiteAbove safe x) := by
        rw [← mul_sum, sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow]
      _ ≤ 2*Q * (#X * #T) := Nat.mul_le_mul_left _ (X.sum_le_card_nsmul _ _ best)
      _ ≤ 2*Q * (K*s * #T) := by gcongr
      _ = _ := by unfold loss; ring
  obtain ⟨z, hz⟩ := card_pos.mp (Nat.pos_of_mul_pos_left ((card_pos.mpr ⟨y, hy⟩).trans_le frac))
  exact ⟨x, hx, ((mem_bipartiteAbove safe).mp hz).2.2.1, T, filter_subset .., frac,
    fun ht ↦ ((mem_bipartiteAbove safe).mp ht).2.2.2 rfl, fun _ ht ↦ ((mem_bipartiteAbove safe).mp ht).2.1⟩

open Classical in
/-- Successive averaging for `n` distinct values. Each surviving row retains its
*original* large degree to `X`. Excluding the diagonal before averaging, rather than
subtracting selected vertices from `Z` afterwards, allows even a single input row. -/
theorem common_values (X Y W : Finset V) (r : V → V → Prop) [DecidableRel r] (n : ℕ) {s K Q : ℕ}
    (room : 2*Q*(#W+n+1) < s) (hn : Y.Nonempty) (cap : #X ≤ K*s)
    (deg : ∀ y ∈ Y, s ≤ Q * #(X.filter fun x ↦ r x y)) :
    ∃ S Z, Common X Y W r n S Z ∧ #Y ≤ (loss K Q)^n * #Z := by
  induction n generalizing Y W with
  | zero => exact ⟨∅, Y, ⟨empty_subset _, card_empty, Subset.rfl, disjoint_empty_left _, by simp⟩, by simp⟩
  | succ n ih =>
    obtain ⟨x, hx, hw, T, hT, many, hxt, red⟩ := pick_value X Y W r
      ((Nat.mul_le_mul_left _ (show #W+1 ≤ #W+(n+1)+1 by omega)).trans_lt room) hn cap deg
    have room' := (Nat.mul_le_mul_left (2*Q) (show #(insert x W)+n+1 ≤ #W+(n+1)+1 by
      have := card_insert_le x W; omega)).trans_lt room
    obtain ⟨S, Z, C, frac⟩ := ih T (insert x W) room'
      (card_pos.mp (Nat.pos_of_mul_pos_left ((card_pos.mpr hn).trans_le many))) (fun y hy ↦ deg y (hT hy))
    obtain ⟨hSW, hSZ⟩ := disjoint_union_right.mp C.avoids
    obtain ⟨hxs, hW⟩ := disjoint_insert_right.mp hSW
    refine ⟨insert x S, Z, ⟨insert_subset hx C.subset, by simp [hxs, C.card_eq], C.tips.trans hT,
      disjoint_insert_left.mpr ⟨?_, disjoint_union_right.mpr ⟨hW, hSZ⟩⟩, ?_⟩, ?_⟩
    · simpa only [mem_union, not_or] using And.intro hw (fun hz ↦ hxt (C.tips hz))
    · exact (forall_mem_insert ..).mpr ⟨fun y hy ↦ red y (C.tips hy), C.red⟩
    · simpa only [pow_succ', mul_assoc] using many.trans (Nat.mul_le_mul_left _ frac)

open Classical in
/-- Scale version of `common_values`, in particular for ungrouped linear degree (`s=d`). -/
theorem select_singletons (X Y W : Finset V) (rich : V → V → Prop) [DecidableRel rich] (n : ℕ) {d h K Q η : ℕ}
    (room : 2*Q*(#W+n+1) < d) (size : d^h ≤ η * #Y) (cap : #X ≤ K*d)
    (degree : ∀ y ∈ Y, d ≤ Q * #(X.filter fun x ↦ rich x y)) :
    ∃ S Z, Common X Y W rich n S Z ∧ d^h ≤ (η * (loss K Q)^n) * #Z := by
  have hd := (Nat.zero_le _).trans_lt room
  obtain ⟨S, Z, C, frac⟩ := common_values X Y W rich n room
    (card_pos.mp (Nat.pos_of_mul_pos_left ((pow_pos hd h).trans_le size))) cap degree
  exact ⟨S, Z, C, (size.trans (Nat.mul_le_mul_left η frac)).trans_eq (mul_assoc ..).symm⟩

/-! ## Averaging twice: first over fibers, then inside a fixed fiber -/

open Classical in
/-- The assigned first-step fibers form a partition, not a family of possibly
multiply counted two-edge walks. -/
def fiber (X : Finset V) (key : V → V) (b : V) := X.filter (fun x ↦ key x = b)

open Classical in
/-- In a single row of quadratic degree there are linearly many keys of linear
local degree. `c b` counts rich choices in the assigned fiber of `b`. -/
theorem many_keys (B : Finset V) (c : V → ℕ) {K Q d : ℕ} (hK : 0 < K) (hd : 0 < d)
    (keys : #B ≤ K*d) (cap : ∀ b ∈ B, c b ≤ K*d) (mass : d^2 ≤ Q * ∑ b ∈ B, c b) :
    d ≤ loss K Q * #(B.filter fun b ↦ d ≤ loss K Q * c b) := by
  let L := loss K Q
  let H := B.filter fun b ↦ d ≤ L * c b
  have bound (b) (hb : b ∈ B) : L*c b ≤ d + if b ∈ H then L*(K*d) else 0 := by
    by_cases h : b ∈ H
    · simpa only [h, if_true] using (Nat.mul_le_mul_left L (cap b hb)).trans (Nat.le_add_left ..)
    · have low : ¬ d ≤ L*c b := fun p ↦ h (mem_filter.mpr ⟨hb, p⟩)
      simpa [h] using (not_le.mp low).le
  have room : K*d*d + K*d*d ≤ K*d*d + K*d*(L*#H) := calc
    _ = (2*K)*d^2 := by ring
    _ ≤ (2*K)*(Q * ∑ b ∈ B, c b) := Nat.mul_le_mul_left _ mass
    _ = ∑ b ∈ B, L*c b := by rw [← mul_sum]; dsimp [L, loss]; ring
    _ ≤ ∑ b ∈ B, (d + if b ∈ H then L*(K*d) else 0) := sum_le_sum bound
    _ = #B*d + #H*(L*(K*d)) := by
      rw [sum_add_distrib, sum_ite_mem, inter_eq_right.mpr (show H ⊆ B from filter_subset ..)]; simp
    _ ≤ K*d*d + #H*(L*(K*d)) := by gcongr
    _ = _ := by ring
  exact Nat.le_of_mul_le_mul_left (Nat.le_of_add_le_add_left room) (Nat.mul_pos hK hd)

/-- `none` requests a naked singleton, `some m` an actual anchor with `m`
private representatives. Arity can vary from child to child. `slots` budgets
one key per request (the auxiliary key for a naked request is forgotten). -/
def slots : List (Option ℕ) → ℕ
  | [] => 0
  | q :: qs => (q.getD 1 + 1) + slots qs

/-- Reciprocal common-tip fraction, independent of the taboo, host and abundance. -/
def groupDen (K Q : ℕ) (qs : List (Option ℕ)) := (loss K (loss K Q))^(slots qs)

theorem groupDen_pos {K Q : ℕ} (qs : List (Option ℕ)) (hK : 0 < K) (hQ : 0 < Q) :
    0 < groupDen K Q qs := by unfold groupDen loss; positivity

/-- One actual child state, before indexing its private vertices by layer. -/
structure Child (V : Type*) where
  reps : Finset V
  anchor : Option V

open Classical in
/-- All occupied vertices, including the true tooth, but no dummy vertex for a terminal. -/
def Child.foot (g : Child V) : Finset V := g.anchor.elim g.reps (fun b ↦ insert b g.reps)

/-- Compatibility with the specified request and with the original first-step map. -/
structure Fits (X B : Finset V) (key : V → V) (q : Option ℕ) (g : Child V) : Prop where
  subset : g.reps ⊆ X
  count : #g.reps = q.getD 1
  shape : g.anchor.isSome = q.isSome
  rooted : ∀ b, g.anchor = some b → b ∈ B ∧ b ∉ g.reps ∧ ∀ x ∈ g.reps, key x = b

open Classical in
/-- Matched, reconstructible children. Distinctness concerns whole footprints,
not just the representatives of different groups. -/
structure Box (X B Y W : Finset V) (key : V → V) (rich : V → V → Prop)
    (qs : List (Option ℕ)) (gs : List (Child V)) (Z : Finset V) : Prop where
  fits : List.Forall₂ (Fits X B key) qs gs
  tips : Z ⊆ Y
  separated : gs.Pairwise (fun g g' ↦ Disjoint g.foot g'.foot)
  avoids : ∀ g ∈ gs, Disjoint g.foot (W ∪ Z)
  red : ∀ g ∈ gs, ∀ x ∈ g.reps, ∀ y ∈ Z, rich x y

open Classical in
private theorem one_group (X B Y W : Finset V) (key : V → V) (r : V → V → Prop) [DecidableRel r]
    (q : Option ℕ) {K Q d : ℕ} (hK : 0 < K) (hn : Y.Nonempty)
    (room : 2 * loss K Q * (#W + (q.getD 1 + 1) + 1) < d)
    (maps : ∀ x ∈ X, key x ∈ B) (keys : #B ≤ K*d) (cap : ∀ b ∈ B, #(fiber X key b) ≤ K*d)
    (degree : ∀ y ∈ Y, d^2 ≤ Q * #(X.filter fun x ↦ r x y)) :
    ∃ g Z, Fits X B key q g ∧ #g.foot ≤ q.getD 1 + 1 ∧ Z ⊆ Y ∧ Disjoint g.foot (W ∪ Z) ∧
      (∀ x ∈ g.reps, ∀ y ∈ Z, r x y) ∧ #Y ≤ (loss K (loss K Q))^(q.getD 1 + 1) * #Z := by
  let L := loss K Q
  let c (b y : V) := #((fiber X key b).filter fun x ↦ r x y)
  let good (b y : V) := d ≤ L*c b y
  have hd := (Nat.zero_le _).trans_lt room
  have many (y) (hy : y ∈ Y) : d ≤ L * #(B.filter fun b ↦ good b y) := by
    apply many_keys B (fun b ↦ c b y) hK hd keys (fun b hb ↦ (card_filter_le ..).trans (cap b hb))
    apply (degree y hy).trans (Nat.mul_le_mul_left _ _)
    apply le_of_eq
    calc
      _ = ∑ b ∈ B, #((X.filter fun x ↦ r x y).filter fun x ↦ key x = b) :=
        card_eq_sum_card_fiberwise (fun _ hx ↦ maps _ (mem_filter.mp hx).1)
      _ = _ := by simp only [c, fiber, filter_filter, and_comm]
  obtain ⟨b, hb, fresh, T, hT, manyT, bt, localDeg⟩ := pick_value B Y W good
    ((Nat.mul_le_mul_left (2*L) (show #W+1 ≤ #W+(q.getD 1+1)+1 by omega)).trans_lt room) hn keys many
  have room' := (Nat.mul_le_mul_left (2*L) (show #(insert b W)+q.getD 1+1 ≤ #W+(q.getD 1+1)+1 by
    have := card_insert_le b W; omega)).trans_lt room
  obtain ⟨S, Z, C, frac⟩ := common_values (fiber X key b) T (insert b W) r (q.getD 1) room'
    (card_pos.mp (Nat.pos_of_mul_pos_left ((card_pos.mpr hn).trans_le manyT))) (cap b hb) localDeg
  obtain ⟨sa, sz⟩ := disjoint_union_right.mp C.avoids
  obtain ⟨bs, sw⟩ := disjoint_insert_right.mp sa
  let g : Child V := ⟨S, q.map (fun _ ↦ b)⟩
  have foot : g.foot ⊆ insert b S := by cases q <;> simp [g, Child.foot]
  have fit : Fits X B key q g := by
    refine ⟨C.subset.trans (filter_subset ..), C.card_eq, Option.isSome_map, fun a ha ↦ ?_⟩
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp ha
    exact ⟨hb, bs, fun _ hx ↦ (mem_filter.mp (C.subset hx)).2⟩
  refine ⟨g, Z, fit, (card_le_card foot).trans ((card_insert_le b S).trans_eq (by rw [C.card_eq])),
    C.tips.trans hT, disjoint_of_subset_left foot (disjoint_insert_left.mpr ⟨?_, disjoint_union_right.mpr ⟨sw, sz⟩⟩),
    C.red, ?_⟩
  · simpa only [mem_union, not_or] using And.intro fresh (notMem_mono C.tips bt)
  · simpa only [pow_succ', mul_assoc] using manyT.trans (Nat.mul_le_mul_left _ frac)

open Classical in
/-- Mixed selection retaining a positive fraction of the original `Y` (even for
`#Y = 1`). The caller supplies only fiber caps and pointwise *original* degrees.
No regularity of a left value's degree into a thinned tip set is assumed. -/
theorem common_groups (X B Y W : Finset V) (key : V → V) (r : V → V → Prop) [DecidableRel r]
    (qs : List (Option ℕ)) {K Q d : ℕ} (hK : 0 < K) (hn : Y.Nonempty)
    (room : 2 * loss K Q * (#W + slots qs + 1) < d)
    (maps : ∀ x ∈ X, key x ∈ B) (keys : #B ≤ K*d) (cap : ∀ b ∈ B, #(fiber X key b) ≤ K*d)
    (degree : ∀ y ∈ Y, d^2 ≤ Q * #(X.filter fun x ↦ r x y)) :
    ∃ gs Z, Box X B Y W key r qs gs Z ∧ #Y ≤ groupDen K Q qs * #Z := by
  induction qs generalizing Y W with
  | nil => exact ⟨[], Y, ⟨.nil, Subset.rfl, .nil, by simp, by simp⟩, by simp [groupDen, slots]⟩
  | cons q qs ih =>
    simp only [slots] at room
    obtain ⟨g, T, fit, small, hT, clean, red, many⟩ := one_group X B Y W key r q hK hn
      ((Nat.mul_le_mul_left _ (show #W+(q.getD 1+1)+1 ≤ #W+((q.getD 1+1)+slots qs)+1 by omega)).trans_lt room)
      maps keys cap degree
    have space : #(W ∪ g.foot) + slots qs + 1 ≤ #W+((q.getD 1+1)+slots qs)+1 := by
      have := card_union_le W g.foot; omega
    obtain ⟨gs, Z, C, frac⟩ := ih T (W ∪ g.foot)
      (card_pos.mp (Nat.pos_of_mul_pos_left ((card_pos.mpr hn).trans_le many)))
      ((Nat.mul_le_mul_left _ space).trans_lt room) (fun y hy ↦ degree y (hT hy))
    refine ⟨g :: gs, Z, ⟨.cons fit C.fits, C.tips.trans hT, List.pairwise_cons.mpr ⟨?_, C.separated⟩,
      List.forall_mem_cons.mpr ⟨disjoint_of_subset_right (union_subset_union_right C.tips) clean, ?_⟩,
      List.forall_mem_cons.mpr ⟨fun x hx y hy ↦ red x hx y (C.tips hy), C.red⟩⟩, ?_⟩
    · intro g' hg
      exact (disjoint_of_subset_right (subset_union_right.trans subset_union_left) (C.avoids g' hg)).symm
    · exact fun g' hg ↦ disjoint_of_subset_right (union_subset_union_left subset_union_left) (C.avoids g' hg)
    · simpa only [groupDen, slots, pow_add, mul_assoc] using many.trans (Nat.mul_le_mul_left _ frac)

open Classical in
/-- Quadratic-scale child selection. For `n` requests, take a list of length `n`.
`η * groupDen K Q qs` can be fixed before the host, `d`, taboo, or rich relation.
The fiber caps already bound `#X` by `#B * (K*d)`, so no further cap on `X` is needed. -/
theorem select_groups (X B Y W : Finset V) (key : V → V) (rich : V → V → Prop) [DecidableRel rich]
    (qs : List (Option ℕ)) {K Q d h η : ℕ} (hK : 0 < K)
    (room : 2 * loss K Q * (#W + slots qs + 1) < d) (size : d^h ≤ η * #Y)
    (maps : ∀ x ∈ X, key x ∈ B) (keys : #B ≤ K*d) (cap : ∀ b ∈ B, #(fiber X key b) ≤ K*d)
    (degree : ∀ y ∈ Y, d^2 ≤ Q * #(X.filter fun x ↦ rich x y)) :
    ∃ gs Z, Box X B Y W key rich qs gs Z ∧ d^h ≤ (η * groupDen K Q qs) * #Z := by
  have hd := (Nat.zero_le _).trans_lt room
  obtain ⟨gs, Z, C, frac⟩ := common_groups X B Y W key rich qs hK
    (card_pos.mp (Nat.pos_of_mul_pos_left ((pow_pos hd h).trans_le size))) room maps keys cap degree
  exact ⟨gs, Z, C, (size.trans (Nat.mul_le_mul_left η frac)).trans_eq (mul_assoc ..).symm⟩

/-! ## Reading out labels and applying the selection in a host graph -/

theorem Child.reps_sub_foot (g : Child V) : g.reps ⊆ g.foot := by
  classical cases g with | mk S a => cases a <;> simp [Child.foot]

theorem Child.anchor_mem_foot {g : Child V} {b : V} (hb : g.anchor = some b) : b ∈ g.foot := by
  classical simp [Child.foot, hb]

omit [DecidableEq V] in
theorem Fits.naked {X B : Finset V} {key : V → V} {g : Child V} (F : Fits X B key none g) :
    g.anchor = none ∧ ∃ x ∈ X, g.reps = {x} := by
  obtain ⟨x, hx⟩ := card_eq_one.mp F.count
  exact ⟨Option.isNone_iff_eq_none.mp (Option.isSome_eq_false_iff.mp F.shape), x,
    F.subset (hx ▸ mem_singleton_self _), hx⟩

omit [DecidableEq V] in
theorem Fits.grouped {X B : Finset V} {key : V → V} {m : ℕ} {g : Child V} (F : Fits X B key (some m) g) :
    ∃ b ∈ B, g.anchor = some b ∧ b ∉ g.reps ∧ #g.reps = m ∧ ∀ x ∈ g.reps, key x = b := by
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp F.shape
  obtain ⟨hB, fresh, allKeys⟩ := F.rooted b hb
  exact ⟨b, hB, hb, fresh, F.count, allKeys⟩

namespace Box
variable {X B Y W Z : Finset V} {key : V → V} {r : V → V → Prop}
  {qs : List (Option ℕ)} {gs : List (Child V)} (C : Box X B Y W key r qs gs Z)

/-- The child at a specified request, with no partial list indexing. -/
def child (i : Fin qs.length) : Child V := gs.get (i.cast C.fits.length_eq)

theorem child_mem (i : Fin qs.length) : C.child i ∈ gs := gs.get_mem _

theorem child_fit (i : Fin qs.length) : Fits X B key (qs.get i) (C.child i) :=
  C.fits.get i.isLt (C.fits.length_eq ▸ i.isLt)

theorem child_disjoint {i j : Fin qs.length} (hne : i ≠ j) : Disjoint (C.child i).foot (C.child j).foot := by
  obtain h | h := lt_or_gt_of_ne hne
  · exact C.separated.rel_get_of_lt ((Fin.cast_lt_cast C.fits.length_eq).mpr h)
  · exact (C.separated.rel_get_of_lt ((Fin.cast_lt_cast C.fits.length_eq).mpr h)).symm

/-- Indexed private vertices (the unique naked value when the request is `none`). -/
def rep (i : Fin qs.length) : Fin ((qs.get i).getD 1) ↪ V := enumerate (C.child_fit i).count

theorem rep_mem (i : Fin qs.length) (a : Fin ((qs.get i).getD 1)) : C.rep i a ∈ (C.child i).reps :=
  enumerate_mem _ _

/-- Global injectivity on (child,layer) labels, not just within each star. -/
theorem rep_injective : Function.Injective (fun p : (i : Fin qs.length) × Fin ((qs.get i).getD 1) ↦ C.rep p.1 p.2) := by
  rintro ⟨i, a⟩ ⟨j, b⟩ (eq : C.rep i a = C.rep j b)
  have ij : i = j := by
    by_contra ne
    exact disjoint_left.mp (C.child_disjoint ne) ((C.child i).reps_sub_foot (C.rep_mem i a))
      (eq ▸ (C.child j).reps_sub_foot (C.rep_mem j b))
  subst j
  exact congrArg (Sigma.mk i) ((C.rep i).injective eq)

theorem anchor_unique {i j : Fin qs.length} {b : V} (hi : (C.child i).anchor = some b)
    (hj : (C.child j).anchor = some b) : i = j := by
  by_contra ne
  exact disjoint_left.mp (C.child_disjoint ne) (Child.anchor_mem_foot hi) (Child.anchor_mem_foot hj)

end Box

/-- The edges certified for a true anchor really are host edges. A `none` anchor
contributes no tooth edge. -/
def Stems (G : SimpleGraph V) (v : V) (gs : List (Child V)) : Prop :=
  ∀ g ∈ gs, ∀ b, g.anchor = some b → G.Adj v b ∧ ∀ x ∈ g.reps, G.Adj b x

open Classical in
/-- **Two-step graph selection (§4).** Assign each `x ∈ X` a first neighbor `key x`
of `v` on its two-step witness. Only `v` and the *used* first neighbors need the
stated degree bound. All footprints also avoid `v`, so the selected two-edge stems
have distinct vertices. No assumptions on paths, the rest of the host, or the
richness amplitude are used. Membership in a smaller shore is inherited from `X`. -/
theorem select_children (G : SimpleGraph V) [∀ b, Fintype (G.neighborSet b)] (v : V)
    (X Y W : Finset V) (key : V → V) (rich : V → V → Prop) [DecidableRel rich]
    (qs : List (Option ℕ)) {K Q d h η : ℕ} (hK : 0 < K)
    (room : 2 * loss K Q * (#W + slots qs + 2) < d) (size : d^h ≤ η * #Y)
    (pivot_cap : G.degree v ≤ K*d)
    (first : ∀ x ∈ X, G.Adj v (key x) ∧ G.Adj (key x) x ∧ G.degree (key x) ≤ K*d)
    (degree : ∀ y ∈ Y, d^2 ≤ Q * #(X.filter fun x ↦ rich x y)) :
    ∃ gs Z, Box X (G.neighborFinset v) Y (insert v W) key rich qs gs Z ∧ Stems G v gs ∧
      d^h ≤ (η * groupDen K Q qs) * #Z := by
  have cap (b : V) : #(fiber X key b) ≤ K*d := by
    obtain he | ⟨x, hx⟩ := (fiber X key b).eq_empty_or_nonempty
    · simp [he]
    obtain ⟨hx, eq⟩ := mem_filter.mp hx
    refine (card_le_card (t := G.neighborFinset b) ?_).trans (eq ▸ (first x hx).2.2)
    intro z hz
    obtain ⟨hz, eq'⟩ := mem_filter.mp hz
    exact (G.mem_neighborFinset _ _).mpr (eq' ▸ (first z hz).2.1)
  have bound : #(insert v W) + slots qs + 1 ≤ #W + slots qs + 2 := by have := card_insert_le v W; omega
  obtain ⟨gs, Z, C, frac⟩ := select_groups X (G.neighborFinset v) Y (insert v W) key rich qs hK
    ((Nat.mul_le_mul_left _ bound).trans_lt room) size (fun x hx ↦ (G.mem_neighborFinset _ _).mpr (first x hx).1)
    pivot_cap (fun b _ ↦ cap b) degree
  refine ⟨gs, Z, C, ?_, frac⟩
  intro g hg b hb
  obtain ⟨i, rfl⟩ := List.get_of_mem hg
  have F := C.fits.get (i := i.val) (C.fits.length_eq.symm ▸ i.isLt) i.isLt
  obtain ⟨hB, _, group⟩ := F.rooted b hb
  exact ⟨(G.mem_neighborFinset _ _).mp hB, fun x hx ↦ group x hx ▸ (first x (F.subset hx)).2.1⟩

/-- If only existence of the two-step witnesses is given, assign one to each `x`.
The value at a non-candidate is immaterial. -/
theorem assign_keys (v : V) (X : Finset V) (p : V → V → Prop) (witness : ∀ x ∈ X, ∃ b, p x b) :
    ∃ key : V → V, ∀ x ∈ X, p x (key x) := by
  classical
  refine ⟨fun x ↦ if h : x ∈ X then (witness x h).choose else v, fun x hx ↦ ?_⟩
  simpa only [dif_pos hx] using (witness x hx).choose_spec

open Classical in
/-- **Critical one-step selection (§5).** The true R-tooth and all naked L children
are simply distinct values in `N(w)`. No first-step grouping hypothesis at all.
Use e.g. index zero for the true tooth and the remaining indices for the terminals. -/
theorem select_neighbors (G : SimpleGraph V) (w : V) [Fintype (G.neighborSet w)]
    (Y W : Finset V) (rich : V → V → Prop) [DecidableRel rich] (n : ℕ) {K Q d h η : ℕ}
    (room : 2*Q*(#W+n+1) < d) (size : d^h ≤ η * #Y) (cap : G.degree w ≤ K*d)
    (degree : ∀ y ∈ Y, d ≤ Q * #((G.neighborFinset w).filter fun x ↦ rich x y)) :
    ∃ (x : Fin n ↪ V) (Z : Finset V), Z ⊆ Y ∧ d^h ≤ (η * (loss K Q)^n) * #Z ∧
      ∀ i, G.Adj w (x i) ∧ x i ∉ W ∧ x i ∉ Z ∧ ∀ y ∈ Z, rich (x i) y := by
  obtain ⟨S, Z, C, frac⟩ := select_singletons (G.neighborFinset w) Y W rich n room size cap degree
  refine ⟨enumerate C.card_eq, Z, C.tips, frac, fun i ↦ ?_⟩
  have hs := enumerate_mem C.card_eq i
  have ⟨cw, cz⟩ := disjoint_union_right.mp C.avoids
  exact ⟨(G.mem_neighborFinset _ _).mp (C.subset hs), disjoint_left.mp cw hs, disjoint_left.mp cz hs, C.red _ hs⟩

open Classical in
/-- To require *tips too* to avoid an old taboo, apply the selectors to `Y \\ W`.
For `scale = d^h`, `0 < h`, the extra test is automatic once `2*η*#W ≤ d`.
At `h=0` the original tips may all be taboo; use an already clean `Y` in that case. -/
theorem prune_tips (Y W : Finset V) {scale η : ℕ} (size : scale ≤ η * #Y)
    (space : 2*η*#W ≤ scale) : scale ≤ 2*η * #(Y \ W) := by
  have cost := (Nat.mul_le_mul_left (2*η) (card_le_card (inter_subset_right (s₁ := Y) (s₂ := W)))).trans space
  rw [← card_sdiff_add_card_inter Y W, mul_add] at size
  nlinarith only [size, cost]

/-- A degree threshold uniform over all taboo sets of size at most `w`. Only the
threshold, not the output density denominator, depends on that bound. -/
def threshold (K Q η w : ℕ) (qs : List (Option ℕ)) :=
  max (2 * loss K Q * (w + slots qs + 2) + 1) (2*η*(w+1))

open Classical in
/-- Ordinary positive-height graph form: even if `Y` meets old footprints, both
children **and retained tips** avoid `insert v W`. The same constants work for
all `rich` and all `h > 0`. For initially clean tips no height condition is
needed; use `select_children` and `Box.tips`. -/
theorem select_children_clean (G : SimpleGraph V) [∀ b, Fintype (G.neighborSet b)] (v : V)
    (X Y W : Finset V) (key : V → V) (rich : V → V → Prop) [DecidableRel rich]
    (qs : List (Option ℕ)) {K Q d h η w : ℕ} (hK : 0 < K) (hh : 0 < h) (taboo : #W ≤ w)
    (large : threshold K Q η w qs ≤ d) (size : d^h ≤ η * #Y) (pivot_cap : G.degree v ≤ K*d)
    (first : ∀ x ∈ X, G.Adj v (key x) ∧ G.Adj (key x) x ∧ G.degree (key x) ≤ K*d)
    (degree : ∀ y ∈ Y, d^2 ≤ Q * #(X.filter fun x ↦ rich x y)) :
    ∃ gs Z, Box X (G.neighborFinset v) Y (insert v W) key rich qs gs Z ∧ Stems G v gs ∧
      Disjoint Z (insert v W) ∧ d^h ≤ (2*η * groupDen K Q qs) * #Z := by
  obtain ⟨room, space⟩ := max_le_iff.mp large
  have bound := (card_insert_le v W).trans (Nat.add_le_add_right taboo 1)
  have mass := prune_tips Y (insert v W) size (((Nat.mul_le_mul_left (2*η) bound).trans space).trans (Nat.le_pow hh))
  obtain ⟨gs, Z, C, stems, frac⟩ := select_children G v X (Y \ insert v W) W key rich qs hK
    ((Nat.mul_le_mul_left _ (show #W+slots qs+2 ≤ w+slots qs+2 by omega)).trans_lt room) mass
    pivot_cap first (fun y hy ↦ degree y (sdiff_subset hy))
  exact ⟨gs, Z, {C with tips := C.tips.trans sdiff_subset}, stems, disjoint_of_subset_left C.tips sdiff_disjoint, frac⟩

end
end Erdos571.OddChildren
