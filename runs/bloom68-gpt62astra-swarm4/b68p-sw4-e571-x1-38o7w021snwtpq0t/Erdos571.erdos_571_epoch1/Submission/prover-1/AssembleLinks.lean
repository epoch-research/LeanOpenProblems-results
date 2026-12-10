import Submission.PathKernel
import Submission.LinkSystem

/-!
# Assembling simple links with prescribed prefixes

Interface for tail constructions: a `PrefixSystem G g src r` has fields `tail`,
`start`, `fresh`, `sep` as below. Its tips are `(P.tail e).finish`; positive
positions include the tip if `r > 0`, but impose no restrictions if `r = 0`.

`assemble_doubleRich` returns a `LinkSystem` of length `r+j+j`. Its witness
version `assemble_doubleRich_extending` preserves the given coordinates and
visits each center at `r+j`. `assemble_singleRich_withSuffix` joins two
possibly trivial prefix systems by one rich path per edge.

The packing argument never enumerates the host: only the labels, edges,
and the coordinates of the chosen paths need to be finite.
-/

namespace Erdos571.SP
open SimpleGraph Finset Function
variable {V W E : Type*} {G : SimpleGraph V}

/-- Prefixes may share a labelled starting vertex. Every positive position,
including the finish, is fresh relative to labels and to other prefixes. -/
structure PrefixSystem (G : SimpleGraph V) (g : W ↪ V) (src : E → W) (r : ℕ) where
  tail : E → Path G r
  start : ∀ e, (tail e).start = g (src e)
  fresh : ∀ e (i : Fin (r+1)), 0 < i.val → ∀ w, (tail e).val i ≠ g w
  sep : ∀ ⦃a b : E⦄, a ≠ b → ∀ (i l : Fin (r+1)), 0 < i.val → 0 < l.val →
    (tail a).val i ≠ (tail b).val l

/-- All vertices of a labelled path, including both ends. -/
def Path.vertices {k : ℕ} (p : Path G k) : Finset V := univ.map p.val

/-- All vertices strictly after the start (in particular the finish if `k > 0`). -/
def Path.afterStart {k : ℕ} (p : Path G k) : Finset V :=
  (univ.filter (fun i : Fin (k+1) => 0 < i.val)).map p.val

@[simp] theorem Path.mem_vertices {k : ℕ} (p : Path G k) (v : V) :
    v ∈ p.vertices ↔ ∃ i, p.val i = v := by simp [Path.vertices]

@[simp] theorem Path.mem_afterStart {k : ℕ} (p : Path G k) (v : V) :
    v ∈ p.afterStart ↔ ∃ i : Fin (k+1), 0 < i.val ∧ p.val i = v := by
  simp [Path.afterStart]

@[simp] theorem Path.card_vertices {k : ℕ} (p : Path G k) : p.vertices.card = k+1 := by
  simp [Path.vertices]

theorem Path.afterStart_subset_vertices {k : ℕ} (p : Path G k) : p.afterStart ⊆ p.vertices := by
  intro v hv
  obtain ⟨i, _, hi⟩ := (p.mem_afterStart _).mp hv
  exact (p.mem_vertices _).mpr ⟨i, hi⟩

theorem Path.eq_start_or_afterStart {k : ℕ} {p : Path G k} {v : V} (hv : v ∈ p.vertices) :
    v = p.start ∨ v ∈ p.afterStart := by
  obtain ⟨i, rfl⟩ := (p.mem_vertices _).mp hv
  by_cases h : 0 < i.val
  · exact Or.inr ((p.mem_afterStart _).mpr ⟨i, h, rfl⟩)
  · have : i = 0 := Fin.ext (by change i.val = 0; omega)
    exact Or.inl (congrArg p.val this)

theorem Path.eq_finish_or_inside {k : ℕ} {p : Path G k} {v : V} (hv : v ∈ p.afterStart) :
    v = p.finish ∨ v ∈ p.inside := by
  obtain ⟨i, hi, rfl⟩ := (p.mem_afterStart _).mp hv
  by_cases h : i.val < k
  · exact Or.inr ((p.mem_inside _).mpr ⟨i, hi, h, rfl⟩)
  · have : i = Fin.last k := Fin.ext (by change i.val = k; omega)
    exact Or.inl (congrArg p.val this)

theorem Path.start_notMem_afterStart {k : ℕ} (p : Path G k) : p.start ∉ p.afterStart := by
  intro hv
  obtain ⟨i, hi, h⟩ := (p.mem_afterStart _).mp hv
  have : i = 0 := p.val.injective h
  simp [this] at hi

private def spliceAt {r s : ℕ} (p : Path G r) (q : Path G s) (t : Fin (r+s+1)) : V :=
  if h : t.val ≤ r then p.val ⟨t.val, by omega⟩ else q.val ⟨t.val-r, by omega⟩

private theorem spliceAt_left {r s : ℕ} (p : Path G r) (q : Path G s) (t : Fin (r+s+1))
    (ht : t.val ≤ r) : spliceAt p q t = p.val ⟨t.val, by omega⟩ := by
  simp only [spliceAt, dif_pos ht]

private theorem spliceAt_right {r s : ℕ} (p : Path G r) (q : Path G s) (hh : p.finish = q.start)
    (t : Fin (r+s+1)) (ht : r ≤ t.val) : spliceAt p q t = q.val ⟨t.val-r, by omega⟩ := by
  by_cases h : t.val ≤ r
  · rw [spliceAt_left _ _ _ h]
    have h₁ : (⟨t.val, by omega⟩ : Fin (r+1)) = Fin.last r := Fin.ext (by change t.val = r; omega)
    have h₂ : (⟨t.val-r, by omega⟩ : Fin (s+1)) = 0 := Fin.ext (by change t.val-r = 0; omega)
    rw [h₁, h₂]; exact hh
  · simp only [spliceAt, dif_neg h]

/-- Glue at one common endpoint. The disjointness hypothesis excludes precisely
intersections with strictly positive positions of the second path. -/
def Path.append {r s : ℕ} (p : Path G r) (q : Path G s) (hh : p.finish = q.start)
    (hd : Disjoint p.vertices q.afterStart) : Path G (r+s) := by
  refine ⟨⟨spliceAt p q, ?_⟩, ?_⟩
  · have cross (a b : Fin (r+s+1)) (ha : a.val ≤ r) (hb : r < b.val) :
        spliceAt p q a ≠ spliceAt p q b := by
      rw [spliceAt_left _ _ _ ha, spliceAt_right _ _ hh _ hb.le]
      intro h
      exact disjoint_left.mp hd ((p.mem_vertices _).mpr ⟨_, h⟩)
        ((q.mem_afterStart _).mpr ⟨⟨b.val-r, by omega⟩, by dsimp; omega, rfl⟩)
    intro a b he
    by_cases ha : a.val ≤ r <;> by_cases hb : b.val ≤ r
    · rw [spliceAt_left _ _ _ ha, spliceAt_left _ _ _ hb] at he
      exact Fin.ext (congrArg (Fin.val (n:=r+1)) (p.val.injective he))
    · exact False.elim (cross a b ha (by omega) he)
    · exact False.elim (cross b a hb (by omega) he.symm)
    · rw [spliceAt_right _ _ hh _ (by omega), spliceAt_right _ _ hh _ (by omega)] at he
      have h : a.val-r = b.val-r := congrArg Fin.val (q.val.injective he)
      exact Fin.ext (by omega)
  · intro t
    change G.Adj (spliceAt p q t.castSucc) (spliceAt p q t.succ)
    by_cases ht : t.val < r
    · rw [spliceAt_left _ _ _ ht.le, spliceAt_left _ _ _ (by change t.val+1 ≤ r; omega)]
      exact p.property ⟨t.val, ht⟩
    · rw [spliceAt_right _ _ hh _ (by change r ≤ t.val; omega),
        spliceAt_right _ _ hh _ (by change r ≤ t.val+1; omega)]
      let i : Fin s := ⟨t.val-r, by omega⟩
      have h : (⟨t.succ.val-r, by change t.val+1-r < s+1; omega⟩ : Fin (s+1)) = i.succ :=
        Fin.ext (by change t.val+1-r = t.val-r+1; omega)
      rw [h]
      exact q.property i

section Append
variable {r s : ℕ} (p : Path G r) (q : Path G s) (hh : p.finish = q.start)
    (hd : Disjoint p.vertices q.afterStart)

/-- Left coordinates survive concatenation, including the junction. -/
theorem Path.append_left (t : Fin (r+s+1)) (ht : t.val ≤ r) :
    (p.append q hh hd).val t = p.val ⟨t.val, by omega⟩ := spliceAt_left _ _ _ ht

/-- Right coordinates survive concatenation, also at the junction. -/
theorem Path.append_right (t : Fin (r+s+1)) (ht : r ≤ t.val) :
    (p.append q hh hd).val t = q.val ⟨t.val-r, by omega⟩ := spliceAt_right _ _ hh _ ht

@[simp] theorem Path.append_start : (p.append q hh hd).start = p.start :=
  p.append_left q hh hd 0 (Nat.zero_le _)

@[simp] theorem Path.append_finish : (p.append q hh hd).finish = q.finish := by
  unfold Path.finish
  rw [p.append_right q hh hd _ (by simp)]
  exact congrArg q.val (Fin.ext (by simp))

/-- On an interior of the splice, the junction can be assigned to the left piece. -/
theorem Path.inside_append_left {v : V} (hv : v ∈ (p.append q hh hd).inside) :
    v ∈ p.afterStart ∨ v ∈ q.inside := by
  obtain ⟨i, hi, hi', rfl⟩ := (Path.mem_inside ..).mp hv
  by_cases h : i.val ≤ r
  · rw [p.append_left q hh hd _ h]
    exact Or.inl ((p.mem_afterStart _).mpr ⟨_, hi, rfl⟩)
  · rw [p.append_right q hh hd _ (by omega)]
    exact Or.inr ((q.mem_inside _).mpr ⟨⟨i.val-r, by omega⟩, by dsimp; omega, by dsimp; omega, rfl⟩)

/-- Alternatively the junction can be assigned to the right piece, viewed from the finish. -/
theorem Path.inside_append_right {v : V} (hv : v ∈ (p.append q hh hd).inside) :
    v ∈ p.inside ∨ v ∈ q.reverse.afterStart := by
  obtain ⟨i, hi, hi', rfl⟩ := (Path.mem_inside ..).mp hv
  by_cases h : i.val < r
  · rw [p.append_left q hh hd _ h.le]
    exact Or.inl ((p.mem_inside _).mpr ⟨_, hi, h, rfl⟩)
  · rw [p.append_right q hh hd _ (by omega)]
    let a : Fin (s+1) := ⟨i.val-r, by omega⟩
    exact Or.inr ((q.reverse.mem_afterStart _).mpr ⟨a.rev, by simp only [Fin.val_rev]; dsimp [a]; omega,
      by simp [a]⟩)
end Append

/-- A family of links with arbitrary prescribed ends: the interiors are pairwise
separated and also disjoint from one static forbidden set. -/
structure PackedPaths (G : SimpleGraph V) (x y : E → V) (j : ℕ) (S : Finset V) where
  path : E → Path G j
  start : ∀ e, (path e).start = x e
  finish : ∀ e, (path e).finish = y e
  free : ∀ e, Disjoint (path e).inside S
  sep : ∀ ⦃a b⦄, a ≠ b → Disjoint (path a).inside (path b).inside

theorem Path.Avoids.disjoint_inside {j : ℕ} {p : Path G j} {S : Finset V} (h : p.Avoids S) :
    Disjoint p.inside S := by
  refine disjoint_left.mpr ?_
  intro v hv
  rcases (p.mem_inside _).mp hv with ⟨i, hi, hi', rfl⟩
  exact h i hi hi'

theorem Path.card_inside_le {j : ℕ} (p : Path G j) : p.inside.card ≤ j+1 := by
  classical
  simp only [Path.inside, card_map]
  simpa using card_filter_le univ (fun i : Fin (j+1) => 0 < i.val ∧ i.val < j)

/-- Greedy simultaneous use of richness. No condition on the equality patterns
of the ends, nor a finiteness assumption on the host vertex type, is required. -/
theorem packRich [Fintype E] {x y : E → V} {j A : ℕ} (S : Finset V)
    (hA : S.card + Fintype.card E * (j+1) ≤ A) (hr : ∀ e, Rich G j A (x e) (y e)) :
    Nonempty (PackedPaths G x y j S) := by
  classical
  have partialPack (s : Finset E) : ∃ p : E → Path G j,
      (∀ e ∈ s, (p e).start = x e ∧ (p e).finish = y e ∧ Disjoint (p e).inside S) ∧
      (∀ a ∈ s, ∀ b ∈ s, a ≠ b → Disjoint (p a).inside (p b).inside) := by
    induction s using Finset.induction_on with
    | empty =>
      exact ⟨fun e => (hr e ∅ (by simp)).choose, by simp⟩
    | @insert a s ha ih =>
      obtain ⟨p, hp, hsep⟩ := ih
      let T := S ∪ s.biUnion fun b => (p b).inside
      have hs : (s.biUnion fun b => (p b).inside).card ≤ Fintype.card E * (j+1) :=
        (card_biUnion_le_card_mul _ _ _ (fun b _ => (p b).card_inside_le)).trans
          (Nat.mul_le_mul_right _ s.card_le_univ)
      have hT : T.card ≤ A := (card_union_le _ _).trans ((Nat.add_le_add_left hs _).trans hA)
      obtain ⟨q, hq₁, hq₂, hq₃⟩ := hr a T hT
      have hd := disjoint_union_right.mp hq₃.disjoint_inside
      have d (b) (hb : b ∈ s) : Disjoint q.inside (p b).inside :=
        hd.2.mono_right (fun _ h => mem_biUnion.mpr ⟨b, hb, h⟩)
      refine ⟨Function.update p a q, ?_, ?_⟩
      · intro e he
        rcases mem_insert.mp he with rfl | he
        · simpa using And.intro hq₁ (And.intro hq₂ hd.1)
        · simpa only [Function.update_of_ne (ne_of_mem_of_not_mem he ha)] using hp e he
      · intro b hb c hc hbc
        rcases mem_insert.mp hb with rfl | hbs
        · rcases mem_insert.mp hc with rfl | hcs
          · exact (hbc rfl).elim
          · simpa only [Function.update_self, Function.update_of_ne hbc.symm] using d c hcs
        · rcases mem_insert.mp hc with rfl | hcs
          · simpa only [Function.update_self, Function.update_of_ne hbc] using (d b hbs).symm
          · simpa only [Function.update_of_ne (ne_of_mem_of_not_mem hbs ha),
                Function.update_of_ne (ne_of_mem_of_not_mem hcs ha)] using hsep b hbs c hcs hbc
  obtain ⟨p, hp, hs⟩ := partialPack univ
  exact ⟨⟨p, fun e => (hp e (mem_univ _)).1, fun e => (hp e (mem_univ _)).2.1,
    fun e => (hp e (mem_univ _)).2.2, fun {a b} h => hs a (mem_univ _) b (mem_univ _) h⟩⟩

/-- Adjacent windows in one path meet at their common boundary. -/
theorem Path.subpath_junction {k : ℕ} (p : Path G k) (a r s : ℕ) (h : a+r+s ≤ k) :
    (p.subpath a r (by omega)).finish = (p.subpath (a+r) s h).start := rfl

/-- No vertex of a left window occurs strictly after the start of the adjacent right window. -/
theorem Path.subpath_disjoint_afterStart {k : ℕ} (p : Path G k) (a r s : ℕ) (h : a+r+s ≤ k) :
    Disjoint (p.subpath a r (by omega)).vertices (p.subpath (a+r) s h).afterStart := by
  refine disjoint_left.mpr ?_
  intro v hv hv'
  obtain ⟨i, rfl⟩ := (Path.mem_vertices ..).mp hv
  obtain ⟨t, ht, he⟩ := (Path.mem_afterStart ..).mp hv'
  have hh := congrArg Fin.val (p.val.injective he)
  change a+r+t.val = a+i.val at hh
  omega

/-- Gluing two consecutive subpaths recovers the single window of the sum length. -/
theorem Path.append_subpath {k : ℕ} (p : Path G k) (a r s : ℕ) (h : a+r+s ≤ k) :
    (p.subpath a r (by omega)).append (p.subpath (a+r) s h) (p.subpath_junction a r s h)
      (p.subpath_disjoint_afterStart a r s h) = p.subpath a (r+s) (by omega) := by
  apply Path.ext
  intro i
  by_cases hi : i.val ≤ r
  · rw [Path.append_left _ _ _ _ _ hi]
    rfl
  · rw [Path.append_right _ _ _ _ _ (by omega)]
    apply congrArg p.val
    apply Fin.ext
    change a+r+(i.val-r) = a+i.val
    omega

/-- The trivial zero-edge path at a specified vertex. -/
def Path.nil (G : SimpleGraph V) (v : V) : Path G 0 :=
  ⟨⟨fun _ => v, fun i t _ => Fin.ext (by omega)⟩, fun i => i.elim0⟩

/-- An empty tail at every original source; repeated sources are allowed. -/
def PrefixSystem.nil (G : SimpleGraph V) (g : W ↪ V) (src : E → W) : PrefixSystem G g src 0 where
  tail e := Path.nil G (g (src e))
  start _ := rfl
  fresh _ i hi := by omega
  sep _ i _ hi := by omega

/-- Coordinate-preserving inclusion as an initial path, including both its endpoints. -/
def Path.IsPrefix {r k : ℕ} (p : Path G r) (q : Path G k) : Prop :=
  ∀ i, ∃ t : Fin (k+1), t.val = i.val ∧ q.val t = p.val i

theorem Path.IsPrefix.trans {r j k : ℕ} {p : Path G r} {q : Path G j} {v : Path G k}
    (hp : p.IsPrefix q) (hq : q.IsPrefix v) : p.IsPrefix v := by
  intro i
  obtain ⟨t, ht, ht'⟩ := hp i
  obtain ⟨u, hu, hu'⟩ := hq t
  exact ⟨u, hu.trans ht, hu'.trans ht'⟩

theorem Path.IsPrefix.apply_eq {r k : ℕ} {p : Path G r} {q : Path G k}
    (h : p.IsPrefix q) (i : Fin (r+1)) (t : Fin (k+1)) (hit : i.val = t.val) :
    q.val t = p.val i := by
  obtain ⟨u, hu, he⟩ := h i
  rwa [show u = t from Fin.ext (hu.trans hit)] at he

theorem Path.isPrefix_append {r s : ℕ} (p : Path G r) (q : Path G s) (hh : p.finish = q.start)
    (hd : Disjoint p.vertices q.afterStart) : p.IsPrefix (p.append q hh hd) :=
  fun i => ⟨⟨i.val, by omega⟩, rfl, p.append_left q hh hd _ (by change i.val ≤ r; omega)⟩

section Prefix
variable {g : W ↪ V} {src dst : E → W} {r j A : ℕ} (P : PrefixSystem G g src r)

theorem PrefixSystem.afterStart_sep {a b : E} (hab : a ≠ b) :
    Disjoint (P.tail a).afterStart (P.tail b).afterStart := by
  refine disjoint_left.mpr ?_
  intro v ha hb
  rcases (Path.mem_afterStart ..).mp ha with ⟨i, hi, rfl⟩
  rcases (Path.mem_afterStart ..).mp hb with ⟨l, hl, he⟩
  exact P.sep hab i l hi hl he.symm

theorem PrefixSystem.disjoint_labels [Fintype W] (e : E) :
    Disjoint (P.tail e).afterStart (univ.map g) := by
  refine disjoint_left.mpr ?_
  intro v hv hw
  rcases (Path.mem_afterStart ..).mp hv with ⟨i, hi, rfl⟩
  rcases mem_map.mp hw with ⟨w, _, he⟩
  exact P.fresh e i hi w he.symm

theorem PrefixSystem.label_notMem_of_ne {e : E} {w : W} (hne : src e ≠ w) :
    g w ∉ (P.tail e).vertices := by
  intro hv
  rcases Path.eq_start_or_afterStart hv with he | hp
  · exact hne (g.injective (he.trans (P.start e)).symm)
  · obtain ⟨i, hi, h⟩ := (Path.mem_afterStart ..).mp hp
    exact P.fresh e i hi w h

/-- Attach rich links to all tips, reserving `S` and *all* vertices on all the
old tails during the greedy choices. The right endpoints need only be absent
from their own tails; they may themselves lie in the static taboo `S`. -/
theorem PrefixSystem.joinRich [Fintype E] (y : E → V) (S : Finset V)
    (hS : ∀ e, Disjoint (P.tail e).afterStart S) (hY : ∀ e, y e ∉ (P.tail e).vertices)
    (hA : S.card + Fintype.card E * (r+1) + Fintype.card E * (j+1) ≤ A)
    (hr : ∀ e, Rich G j A (P.tail e).finish (y e)) :
    ∃ B : PackedPaths G (fun e => g (src e)) y (r+j) S, ∀ e, (P.tail e).IsPrefix (B.path e) := by
  classical
  let T := S ∪ univ.biUnion fun e => (P.tail e).vertices
  have hcard : (univ.biUnion fun e => (P.tail e).vertices).card ≤ Fintype.card E * (r+1) := by
    simpa only [card_univ] using
      card_biUnion_le_card_mul (univ : Finset E) (fun e => (P.tail e).vertices) (r+1)
        (fun e _ => (P.tail e).card_vertices.le)
  have hT : T.card + Fintype.card E * (j+1) ≤ A :=
    (Nat.add_le_add_right ((card_union_le _ _).trans (Nat.add_le_add_left hcard _)) _).trans hA
  obtain ⟨Q⟩ := packRich T hT hr
  have d (a b : E) : Disjoint (Q.path a).inside (P.tail b).vertices :=
    (Q.free a).mono_right fun _ hv => mem_union_right _ (mem_biUnion.mpr ⟨b, mem_univ _, hv⟩)
  have dp (a b : E) : Disjoint (Q.path a).inside (P.tail b).afterStart :=
    (d a b).mono_right (P.tail b).afterStart_subset_vertices
  have hd (e : E) : Disjoint (P.tail e).vertices (Q.path e).afterStart := by
    refine disjoint_left.mpr ?_
    intro v hv hv'
    rcases Path.eq_finish_or_inside hv' with he | hi
    · exact hY e ((he.trans (Q.finish e)) ▸ hv)
    · exact disjoint_left.mp (d e e) hi hv
  let p (e : E) := (P.tail e).append (Q.path e) (Q.start e).symm (hd e)
  have hsub (e : E) : (p e).inside ⊆ (P.tail e).afterStart ∪ (Q.path e).inside :=
    fun _ hv => mem_union.mpr (Path.inside_append_left _ _ _ _ hv)
  refine ⟨{ path := p, start := fun e => (Path.append_start ..).trans (P.start e),
            finish := fun e => (Path.append_finish ..).trans (Q.finish e),
            free := ?_, sep := ?_ }, fun e => (P.tail e).isPrefix_append (Q.path e) (Q.start e).symm (hd e)⟩
  · intro e
    exact (disjoint_union_left.mpr ⟨hS e, (Q.free e).mono_right subset_union_left⟩).mono_left (hsub e)
  · intro a b hab
    exact (disjoint_union_left.mpr
      ⟨disjoint_union_right.mpr ⟨P.afterStart_sep hab, (dp b a).symm⟩,
       disjoint_union_right.mpr ⟨dp a b, Q.sep hab⟩⟩).mono (hsub a) (hsub b)
end Prefix

/-- Interior-only criterion for the disjointness required by `Path.append`.
The endpoint hypotheses prevent a new endpoint from repeating an old vertex;
without them disjoint interiors alone do not guarantee a simple concatenation. -/
theorem Path.disjoint_for_append {r s : ℕ} {p : Path G r} {q : Path G s} (hh : p.finish = q.start)
    (hends : p.start ≠ q.finish) (h₁ : p.start ∉ q.inside) (h₂ : q.finish ∉ p.inside)
    (hd : Disjoint p.inside q.inside) : Disjoint p.vertices q.afterStart := by
  refine disjoint_left.mpr ?_
  intro v hp hq
  have hne : v ≠ p.finish := fun he => q.start_notMem_afterStart ((he.trans hh) ▸ hq)
  have hp' : v = p.start ∨ v ∈ p.inside :=
    (Path.eq_start_or_afterStart hp).imp_right fun hv => (Path.eq_finish_or_inside hv).resolve_left hne
  rcases hp' with hp | hp <;> rcases Path.eq_finish_or_inside hq with hq | hq
  · exact hends (hp.symm.trans hq)
  · exact h₁ (hp ▸ hq)
  · exact h₂ (hq ▸ hp)
  · exact disjoint_left.mp hd hp hq

@[simp] theorem Path.nil_start (v : V) : (Path.nil G v).start = v := rfl
@[simp] theorem Path.nil_finish (v : V) : (Path.nil G v).finish = v := rfl
@[simp] theorem PrefixSystem.nil_tail (g : W ↪ V) (src : E → W) (e : E) :
    ((PrefixSystem.nil G g src).tail e) = Path.nil G (g (src e)) := rfl
@[simp] theorem Path.nil_afterStart (v : V) : (Path.nil G v).afterStart = ∅ := by
  ext w
  simp only [Path.mem_afterStart, notMem_empty, iff_false, not_exists, not_and]
  intro i hi; omega

/-- Convert packed paths ending at distinct fresh labels to prefixes. Including
the new right ends in the taboo makes them safe for subsequent extensions. -/
def PackedPaths.toPrefix {g : W ↪ V} {src : E → W} {m : E ↪ V} {k : ℕ} {S : Finset V}
    (B : PackedPaths G (fun e => g (src e)) m k S)
    (hg : ∀ w, g w ∈ S) (hm : ∀ e, m e ∈ S) (hmg : ∀ e w, m e ≠ g w) :
    PrefixSystem G g src k where
  tail := B.path
  start := B.start
  fresh e i hi w he := by
    have hpos := ((B.path e).mem_afterStart (g w)).mpr ⟨i, hi, he⟩
    rcases Path.eq_finish_or_inside hpos with hh | hh
    · exact hmg e w (hh.trans (B.finish e)).symm
    · exact disjoint_left.mp (B.free e) hh (hg w)
  sep {a b} hab i l hi hl he := by
    have ha := ((B.path a).mem_afterStart _).mpr ⟨i, hi, he⟩
    have hb := ((B.path b).mem_afterStart _).mpr ⟨l, hl, rfl⟩
    rcases Path.eq_finish_or_inside ha with ha | ha <;> rcases Path.eq_finish_or_inside hb with hb | hb
    · exact hab (m.injective (((ha.trans (B.finish a)).symm).trans (hb.trans (B.finish b))))
    · exact disjoint_left.mp (B.free b) hb ((ha.trans (B.finish a)).symm ▸ hm a)
    · exact disjoint_left.mp (B.free a) ha ((hb.trans (B.finish b)).symm ▸ hm b)
    · exact disjoint_left.mp (B.sep hab) ha hb

section Assemble
variable [Fintype W] [Fintype E] {g : W ↪ V} {src dst : E → W} {r j A : ℕ}

/-- Attach rich paths from the tips to an injective family of fresh endpoints.
The result can again be used as a prefix system. -/
theorem PrefixSystem.extendRich (P : PrefixSystem G g src r) (m : E ↪ V)
    (hmg : ∀ e w, m e ≠ g w)
    (hmp : ∀ e a (i : Fin (r+1)), 0 < i.val → m e ≠ (P.tail a).val i)
    (hA : Fintype.card W + Fintype.card E * (r+j+3) ≤ A)
    (hr : ∀ e, Rich G j A (P.tail e).finish (m e)) :
    ∃ Q : PrefixSystem G g src (r+j), (∀ e, (Q.tail e).finish = m e) ∧
      ∀ e, (P.tail e).IsPrefix (Q.tail e) := by
  classical
  let S := univ.map g ∪ univ.map m
  have hc (e a : E) : m e ∉ (P.tail a).vertices := by
    intro hv
    rcases Path.eq_start_or_afterStart hv with he | hp
    · exact hmg e _ (he.trans (P.start a))
    · rcases (Path.mem_afterStart ..).mp hp with ⟨i, hi, he⟩
      exact hmp e a i hi he.symm
  have hS (e) : Disjoint (P.tail e).afterStart S := by
    apply disjoint_union_right.mpr
    refine ⟨P.disjoint_labels e, disjoint_left.mpr ?_⟩
    intro v hv hm
    obtain ⟨a, _, rfl⟩ := mem_map.mp hm
    exact hc a e ((P.tail e).afterStart_subset_vertices hv)
  have hcard : S.card ≤ Fintype.card W + Fintype.card E := by
    simpa only [card_map, card_univ] using card_union_le (univ.map g) (univ.map m)
  have hA' : S.card + Fintype.card E * (r+1) + Fintype.card E * (j+1) ≤ A := calc
    _ ≤ (Fintype.card W + Fintype.card E) + Fintype.card E * (r+1) + Fintype.card E * (j+1) := by gcongr
    _ = Fintype.card W + Fintype.card E * (r+j+3) := by ring
    _ ≤ A := hA
  obtain ⟨B, hB⟩ := P.joinRich m S hS (fun e => hc e e) hA' hr
  exact ⟨B.toPrefix (fun w => mem_union_left _ (mem_map_of_mem g (mem_univ w)))
      (fun e => mem_union_right _ (mem_map_of_mem m (mem_univ e))) hmg, B.finish, hB⟩

/-- Close all prescribed prefixes with one rich link each, retaining the prefixes coordinatewise. -/
theorem assemble_singleRich_extending (P : PrefixSystem G g src r) (hne : ∀ e, src e ≠ dst e)
    (hA : Fintype.card W + Fintype.card E * (r+j+2) ≤ A)
    (hr : ∀ e, Rich G j A (P.tail e).finish (g (dst e))) :
    ∃ L : LinkSystem G g src dst (r+j), ∀ e, (P.tail e).IsPrefix (L.path e) := by
  have hA' : (univ.map g).card + Fintype.card E * (r+1) + Fintype.card E * (j+1) ≤ A := by
    simp only [card_map, card_univ]
    convert hA using 1
    ring
  obtain ⟨B, hB⟩ := P.joinRich (fun e => g (dst e)) (univ.map g) P.disjoint_labels
    (fun e => P.label_notMem_of_ne (hne e)) hA' hr
  exact ⟨⟨B.path, B.start, B.finish,
    fun e w he => disjoint_left.mp (B.free e) he (mem_map_of_mem g (mem_univ w)), B.sep⟩, hB⟩

/-- The one-rich-link specialization, with no suffix. -/
theorem assemble_singleRich (P : PrefixSystem G g src r) (hne : ∀ e, src e ≠ dst e)
    (hA : Fintype.card W + Fintype.card E * (r+j+2) ≤ A)
    (hr : ∀ e, Rich G j A (P.tail e).finish (g (dst e))) :
    Nonempty (LinkSystem G g src dst (r+j)) :=
  let ⟨L, _⟩ := assemble_singleRich_extending P hne hA hr; ⟨L⟩

/-- Complete each prefix through its specified fresh center, using two rich links.
This version also certifies that no prefix was changed and the center occurs at `r+j`. -/
theorem assemble_doubleRich_extending (P : PrefixSystem G g src r) (m : E ↪ V)
    (hne : ∀ e, src e ≠ dst e) (hmg : ∀ e w, m e ≠ g w)
    (hmp : ∀ e a (i : Fin (r+1)), 0 < i.val → m e ≠ (P.tail a).val i)
    (hA : Fintype.card W + Fintype.card E * (r+2*j+4) ≤ A)
    (hr₁ : ∀ e, Rich G j A (P.tail e).finish (m e))
    (hr₂ : ∀ e, Rich G j A (m e) (g (dst e))) :
    ∃ L : LinkSystem G g src dst (r+j+j), (∀ e, (P.tail e).IsPrefix (L.path e)) ∧
      ∀ e, (L.path e).val ⟨r+j, by omega⟩ = m e := by
  have hA₁ : Fintype.card W + Fintype.card E * (r+j+3) ≤ A :=
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega : r+j+3 ≤ r+2*j+4)) _).trans hA
  have hA₂ : Fintype.card W + Fintype.card E * ((r+j)+j+2) ≤ A :=
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega : (r+j)+j+2 ≤ r+2*j+4)) _).trans hA
  obtain ⟨Q, hm, hPQ⟩ := P.extendRich m hmg hmp hA₁ hr₁
  obtain ⟨L, hQL⟩ := assemble_singleRich_extending Q hne hA₂ (fun e => by rw [hm]; exact hr₂ e)
  exact ⟨L, fun e => (hPQ e).trans (hQL e),
    fun e => ((hQL e).apply_eq (Fin.last (r+j)) _ rfl).trans (hm e)⟩

/-- Assemble links of length `r+j+j`. The taboo budget depends only on the two
label cardinalities and the lengths, not on the host graph. -/
theorem assemble_doubleRich (P : PrefixSystem G g src r) (m : E ↪ V)
    (hne : ∀ e, src e ≠ dst e) (hmg : ∀ e w, m e ≠ g w)
    (hmp : ∀ e a (i : Fin (r+1)), 0 < i.val → m e ≠ (P.tail a).val i)
    (hA : Fintype.card W + Fintype.card E * (r+2*j+4) ≤ A)
    (hr₁ : ∀ e, Rich G j A (P.tail e).finish (m e))
    (hr₂ : ∀ e, Rich G j A (m e) (g (dst e))) :
    Nonempty (LinkSystem G g src dst (r+j+j)) :=
  let ⟨L, _⟩ := assemble_doubleRich_extending P m hne hmg hmp hA hr₁ hr₂; ⟨L⟩
end Assemble

@[simp] theorem Path.reverse_vertices {k : ℕ} (p : Path G k) : p.reverse.vertices = p.vertices := by
  ext v
  simp only [Path.mem_vertices]
  exact ⟨fun ⟨i, h⟩ => ⟨i.rev, h⟩, fun ⟨i, h⟩ => ⟨i.rev, by simpa using h⟩⟩

theorem Path.isPrefix_reverse_append {r s : ℕ} (p : Path G r) (q : Path G s) (hh : p.finish = q.start)
    (hd : Disjoint p.vertices q.afterStart) : q.reverse.IsPrefix (p.append q hh hd).reverse := by
  intro i
  let t : Fin (r+s+1) := ⟨i.val, by omega⟩
  refine ⟨t, rfl, ?_⟩
  simp only [Path.reverse_apply]
  rw [p.append_right q hh hd _ (by simp only [Fin.val_rev]; dsimp [t]; omega)]
  apply congrArg q.val
  apply Fin.ext
  change (r+s+1-(i.val+1))-r = s+1-(i.val+1)
  omega

section Suffix
variable [Fintype W] [Fintype E] {g : W ↪ V} {src dst : E → W} {r s j A : ℕ}

/-- Join two prescribed, non-overlapping tail systems tip-to-tip using one rich
link per index. The destination tails are traversed backwards. This orientation
allows the same `PrefixSystem` API at both ends, and either length may be zero. -/
theorem assemble_singleRich_withSuffix_extending (P : PrefixSystem G g src r) (Q : PrefixSystem G g dst s)
    (hne : ∀ e, src e ≠ dst e)
    (hcross : ∀ a b, Disjoint (P.tail a).afterStart (Q.tail b).afterStart)
    (hA : Fintype.card W + Fintype.card E * (r+s+j+3) ≤ A)
    (hr : ∀ e, Rich G j A (P.tail e).finish (Q.tail e).finish) :
    ∃ L : LinkSystem G g src dst (r+j+s), (∀ e, (P.tail e).IsPrefix (L.path e)) ∧
      ∀ e, (Q.tail e).IsPrefix (L.path e).reverse := by
  classical
  let S := univ.map g ∪ univ.biUnion fun e => (Q.tail e).afterStart
  have hPL (e) : Disjoint (P.tail e).afterStart S := by
    refine disjoint_union_right.mpr ⟨P.disjoint_labels e, disjoint_left.mpr ?_⟩
    intro v hv hu
    obtain ⟨b, _, h⟩ := mem_biUnion.mp hu
    exact disjoint_left.mp (hcross e b) hv h
  have hY (e) : (Q.tail e).finish ∉ (P.tail e).vertices := by
    have hv : (Q.tail e).finish ∈ (Q.tail e).vertices := (Path.mem_vertices ..).mpr ⟨Fin.last s, rfl⟩
    rcases Path.eq_start_or_afterStart hv with he | hQ
    · rw [he, Q.start e]; exact P.label_notMem_of_ne (hne e)
    · intro h
      rcases Path.eq_start_or_afterStart h with he | hP
      · exact disjoint_left.mp (Q.disjoint_labels e) hQ (by rw [he, P.start e]; exact mem_map_of_mem g (mem_univ _))
      · exact disjoint_left.mp (hcross e e) hP hQ
  have hqs : (univ.biUnion fun e => (Q.tail e).afterStart).card ≤ Fintype.card E * (s+1) := by
    simpa only [card_univ] using card_biUnion_le_card_mul (univ : Finset E) _ (s+1) (fun e _ =>
      (card_le_card (Q.tail e).afterStart_subset_vertices).trans_eq (Q.tail e).card_vertices)
  have hcard : S.card ≤ Fintype.card W + Fintype.card E * (s+1) :=
    (card_union_le _ _).trans (Nat.add_le_add (by simp) hqs)
  have hA' : S.card + Fintype.card E * (r+1) + Fintype.card E * (j+1) ≤ A := calc
    _ ≤ (Fintype.card W + Fintype.card E * (s+1)) + Fintype.card E * (r+1) + Fintype.card E * (j+1) := by gcongr
    _ = Fintype.card W + Fintype.card E * (r+s+j+3) := by ring
    _ ≤ A := hA
  obtain ⟨B, hPB⟩ := P.joinRich (fun e => (Q.tail e).finish) S hPL hY hA' hr
  have dL (a) : Disjoint (B.path a).inside (univ.map g) := (B.free a).mono_right subset_union_left
  have dQ (a b) : Disjoint (B.path a).inside (Q.tail b).afterStart :=
    (B.free a).mono_right (fun _ hv => mem_union_right _ (mem_biUnion.mpr ⟨b, mem_univ _, hv⟩))
  have hh (e) : (B.path e).finish = (Q.tail e).reverse.start := (B.finish e).trans (Q.tail e).reverse_start.symm
  have hd (e) : Disjoint (B.path e).vertices (Q.tail e).reverse.afterStart := by
    refine disjoint_left.mpr ?_
    intro v hp hq
    have hq' : v ∈ (Q.tail e).vertices := by
      simpa only [Path.reverse_vertices] using (Q.tail e).reverse.afterStart_subset_vertices hq
    rcases Path.eq_start_or_afterStart hp with he | hp
    · exact Q.label_notMem_of_ne (hne e).symm (he.trans (B.start e) ▸ hq')
    · rcases Path.eq_finish_or_inside hp with he | hp
      · exact (Q.tail e).reverse.start_notMem_afterStart ((he.trans (hh e)) ▸ hq)
      · rcases Path.eq_start_or_afterStart hq' with he | hq'
        · exact disjoint_left.mp (dL e) hp (by rw [he, Q.start e]; exact mem_map_of_mem g (mem_univ _))
        · exact disjoint_left.mp (dQ e e) hp hq'
  let p (e : E) := (B.path e).append (Q.tail e).reverse (hh e) (hd e)
  have hsub (e) : (p e).inside ⊆ (B.path e).inside ∪ (Q.tail e).afterStart := by
    intro v hv
    apply mem_union.mpr
    simpa only [Path.reverse_reverse] using Path.inside_append_right (B.path e) (Q.tail e).reverse (hh e) (hd e) hv
  have hlast (e) : (Q.tail e).IsPrefix (p e).reverse := by
    simpa only [Path.reverse_reverse] using
      Path.isPrefix_reverse_append (B.path e) (Q.tail e).reverse (hh e) (hd e)
  refine ⟨{ path := p, start := fun e => (Path.append_start ..).trans (B.start e),
            finish := fun e => (Path.append_finish ..).trans ((Path.reverse_finish _).trans (Q.start e)),
            fresh := ?_, sep := ?_ }, fun e => (hPB e).trans ((B.path e).isPrefix_append _ (hh e) (hd e)), hlast⟩
  · intro e w hv
    exact disjoint_left.mp (disjoint_union_left.mpr ⟨dL e, Q.disjoint_labels e⟩) (hsub e hv)
      (mem_map_of_mem g (mem_univ w))
  · intro a b hab
    exact (disjoint_union_left.mpr
      ⟨disjoint_union_right.mpr ⟨B.sep hab, dQ a b⟩,
       disjoint_union_right.mpr ⟨(dQ b a).symm, Q.afterStart_sep hab⟩⟩).mono (hsub a) (hsub b)

/-- Existence-only interface for the optional-suffix construction. -/
theorem assemble_singleRich_withSuffix (P : PrefixSystem G g src r) (Q : PrefixSystem G g dst s)
    (hne : ∀ e, src e ≠ dst e)
    (hcross : ∀ a b, Disjoint (P.tail a).afterStart (Q.tail b).afterStart)
    (hA : Fintype.card W + Fintype.card E * (r+s+j+3) ≤ A)
    (hr : ∀ e, Rich G j A (P.tail e).finish (Q.tail e).finish) :
    Nonempty (LinkSystem G g src dst (r+j+s)) :=
  let ⟨L, _⟩ := assemble_singleRich_withSuffix_extending P Q hne hcross hA hr; ⟨L⟩
end Suffix

section
variable {g : W ↪ V} {src dst : E → W} {r j A : ℕ}

/-- Two rich links with no prescribed prefix. No hypotheses about path coordinates are needed. -/
theorem assemble_doubleRich_nil [Fintype W] [Fintype E] (m : E ↪ V)
    (hne : ∀ e, src e ≠ dst e) (hmg : ∀ e w, m e ≠ g w)
    (hA : Fintype.card W + Fintype.card E * (2*j+4) ≤ A)
    (hr₁ : ∀ e, Rich G j A (g (src e)) (m e)) (hr₂ : ∀ e, Rich G j A (m e) (g (dst e))) :
    Nonempty (LinkSystem G g src dst (j+j)) := by
  simpa only [Nat.zero_add] using assemble_doubleRich (PrefixSystem.nil G g src) m hne hmg
    (fun _ _ i hi => by omega) (by simpa only [Nat.zero_add] using hA) hr₁ hr₂

/-- Form of `assemble_doubleRich` using mere finiteness and `Nat.card`. -/
theorem assemble_doubleRich_of_finite [Finite W] [Finite E] (P : PrefixSystem G g src r) (m : E ↪ V)
    (hne : ∀ e, src e ≠ dst e) (hmg : ∀ e w, m e ≠ g w)
    (hmp : ∀ e a (i : Fin (r+1)), 0 < i.val → m e ≠ (P.tail a).val i)
    (hA : Nat.card W + Nat.card E * (r+2*j+4) ≤ A)
    (hr₁ : ∀ e, Rich G j A (P.tail e).finish (m e)) (hr₂ : ∀ e, Rich G j A (m e) (g (dst e))) :
    Nonempty (LinkSystem G g src dst (r+j+j)) := by
  let _ := Fintype.ofFinite W
  let _ := Fintype.ofFinite E
  exact assemble_doubleRich P m hne hmg hmp (by simpa only [Nat.card_eq_fintype_card] using hA) hr₁ hr₂

end

end Erdos571.SP
