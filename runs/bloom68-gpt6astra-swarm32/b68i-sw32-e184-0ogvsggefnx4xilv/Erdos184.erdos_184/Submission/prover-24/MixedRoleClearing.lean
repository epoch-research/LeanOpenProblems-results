import Submission.RainbowPathLift

/-!
# Removing endpoint/internal-label collisions

A finite label-frequency bound pays for deleting every token whose internal label
meets a specified terminal set.  After this deletion the existing set-rainbow
forest theorem applies without requiring a globally disjoint endpoint/interior
partition, or properness of the label sets.  The results are finite auxiliary
lemmas; they do not assume any graph-decomposition conjecture.
-/

namespace MixedRoleFilter

open SimpleGraph

variable {E C V : Type*}

open scoped Classical in
/-- The number of tokens meeting a forbidden label set is bounded by the sum of
its label frequencies.  A token with several forbidden labels is counted only
once on the left. -/
theorem card_meeting_le_sum (S : Finset E) (L : E → Finset C) (T : Finset C) :
    (S.filter (fun e => ¬ Disjoint (L e) T)).card ≤
      ∑ a ∈ T, (S.filter (fun e => a ∈ L e)).card := by
  classical
  have hsub : S.filter (fun e => ¬ Disjoint (L e) T) ⊆
      T.biUnion (fun a => S.filter (fun e => a ∈ L e)) := by
    intro e he
    obtain ⟨he, hbad⟩ := Finset.mem_filter.mp he
    obtain ⟨a, ha, haT⟩ := Finset.not_disjoint_iff.mp hbad
    exact Finset.mem_biUnion.mpr ⟨a, haT, Finset.mem_filter.mpr ⟨he, ha⟩⟩
  exact (Finset.card_le_card hsub).trans Finset.card_biUnion_le

open scoped Classical in
/-- Uniform-frequency version of the collision deletion bound. -/
theorem card_meeting_le_mul (S : Finset E) (L : E → Finset C) (T : Finset C)
    (M : ℕ) (hfreq : ∀ a ∈ T, (S.filter (fun e => a ∈ L e)).card ≤ M) :
    (S.filter (fun e => ¬ Disjoint (L e) T)).card ≤ T.card * M := by
  classical
  calc
    _ ≤ ∑ a ∈ T, (S.filter (fun e => a ∈ L e)).card :=
      card_meeting_le_sum S L T
    _ ≤ ∑ _a ∈ T, M := Finset.sum_le_sum hfreq
    _ = T.card * M := by simp

open scoped Classical in
/-- Deleting the colliding tokens loses at most `|T| * M` tokens. -/
theorem card_le_card_avoiding_add (S : Finset E) (L : E → Finset C) (T : Finset C)
    (M : ℕ) (hfreq : ∀ a ∈ T, (S.filter (fun e => a ∈ L e)).card ≤ M) :
    S.card ≤ (S.filter (fun e => Disjoint (L e) T)).card + T.card * M := by
  classical
  have hpart := Finset.card_filter_add_card_filter_not
    (s := S) (fun e => Disjoint (L e) T)
  have hbad := card_meeting_le_mul S L T M hfreq
  omega

/-- Keep exactly the graph edges whose label sets avoid `T`. -/
def avoiding (G : SimpleGraph V) (L : Sym2 V → Finset C) (T : Finset C) :
    SimpleGraph V where
  Adj u v := G.Adj u v ∧ Disjoint (L s(u, v)) T
  symm := ⟨by
    intro u v h
    exact ⟨h.1.symm, by simpa only [Sym2.eq_swap] using h.2⟩⟩
  loopless := ⟨by
    intro v h
    exact h.1.ne rfl⟩

@[simp]
theorem avoiding_adj (G : SimpleGraph V) (L : Sym2 V → Finset C) (T : Finset C)
    (u v : V) : (avoiding G L T).Adj u v ↔ G.Adj u v ∧ Disjoint (L s(u, v)) T :=
  Iff.rfl

theorem avoiding_le (G : SimpleGraph V) (L : Sym2 V → Finset C) (T : Finset C) :
    avoiding G L T ≤ G := fun _ _ h => h.1

@[simp]
theorem mem_avoiding_edgeSet (G : SimpleGraph V) (L : Sym2 V → Finset C)
    (T : Finset C) (e : Sym2 V) :
    e ∈ (avoiding G L T).edgeSet ↔ e ∈ G.edgeSet ∧ Disjoint (L e) T := by
  induction e using Sym2.inductionOn with
  | _ u v => rfl

open scoped Classical in
@[simp]
theorem avoiding_edgeFinset [Fintype V] (G : SimpleGraph V)
    (L : Sym2 V → Finset C) (T : Finset C) :
    (avoiding G L T).edgeFinset = G.edgeFinset.filter (fun e => Disjoint (L e) T) := by
  classical
  ext e
  simp only [mem_edgeFinset, Finset.mem_filter, mem_avoiding_edgeSet]

open scoped Classical in
/-- Exact finite-graph collision deletion budget. -/
theorem edge_card_le_avoiding_add [Fintype V] (G : SimpleGraph V)
    (L : Sym2 V → Finset C) (T : Finset C) (M : ℕ)
    (hfreq : ∀ a ∈ T, (G.edgeFinset.filter (fun e => a ∈ L e)).card ≤ M) :
    G.edgeFinset.card ≤ (avoiding G L T).edgeFinset.card + T.card * M := by
  rw [avoiding_edgeFinset]
  exact card_le_card_avoiding_add G.edgeFinset L T M hfreq

open scoped Classical in
/-- Filtering cannot increase any individual label frequency. -/
theorem avoiding_frequency_le [Fintype V] (G : SimpleGraph V)
    (L : Sym2 V → Finset C) (T : Finset C) (a : C) :
    ((avoiding G L T).edgeFinset.filter (fun e => a ∈ L e)).card ≤
      (G.edgeFinset.filter (fun e => a ∈ L e)).card := by
  classical
  apply Finset.card_le_card
  exact Finset.filter_subset_filter _ (edgeFinset_mono (avoiding_le G L T))

open scoped Classical in
/-- Actual set-rainbow extraction after paying for mixed endpoint/label roles.
This theorem invokes the proved forest bound, not an assumed extremal oracle. -/
theorem exists_long_cycle_avoiding [Fintype V] (G : SimpleGraph V)
    (L : Sym2 V → Finset C) (T : Finset C) {s M ell : ℕ}
    (hell : 3 ≤ ell)
    (hnonempty : ∀ e ∈ G.edgeFinset, (L e).Nonempty)
    (hsize : ∀ e ∈ G.edgeFinset, (L e).card ≤ s)
    (hfreq : ∀ a, (G.edgeFinset.filter (fun e => a ∈ L e)).card ≤ M)
    (hdense : (s * M + ell - 3) * (Fintype.card V - 1) + T.card * M <
      G.edgeFinset.card) :
    ∃ n, ell ≤ n ∧ LongRainbow.SetRainbowCycle (avoiding G L T) L n := by
  classical
  have hsub := edgeFinset_mono (avoiding_le G L T)
  apply LongRainbow.exists_long_set_rainbow_cycle (avoiding G L T) L hell
    (fun e he => hnonempty e (hsub he)) (fun e he => hsize e (hsub he))
    (fun a => (avoiding_frequency_le G L T a).trans (hfreq a))
  have hbudget := edge_card_le_avoiding_add G L T M (fun a _ => hfreq a)
  omega

/-- Passing to the collision-free graph provides the global terminal-avoidance
condition required by the genuine path-lifting API. -/
def pathRepresentation (G : SimpleGraph V) (H : SimpleGraph E)
    (f : V → E) (L : Sym2 V → Finset E) (T : Finset E)
    (hf : Function.Injective f) (hrange : ∀ v, f v ∈ T)
    (path : ∀ {u v}, G.Adj u v → H.Walk (f u) (f v))
    (hpath : ∀ {u v} (h : G.Adj u v), (path h).IsPath)
    (hinternal : ∀ {u v} (h : G.Adj u v) {x}, x ∈ (path h).support →
      x ≠ f u → x ≠ f v → x ∈ L s(u, v)) :
    LongRainbow.PathRepresentation (avoiding G L T) H f L where
  injective := hf
  path h := path h.1
  isPath h := hpath h.1
  internal_mem h := hinternal h.1
  labels_avoid := by
    intro e he x hx hxr
    obtain ⟨v, rfl⟩ := hxr
    exact (Finset.disjoint_left.mp ((mem_avoiding_edgeSet G L T e).mp he).2)
      hx (hrange v)

open scoped Classical in
/-- A complete occupied rectangle, with overlapping lists allowed, already has
quadratically many graph edges.  Only the first list is used in the degree sum. -/
theorem rectangle_card_bound [Fintype V] (G : SimpleGraph V) (A B : Finset V)
    (hoccupied : ∀ a ∈ A, ∀ b ∈ B, a ≠ b → G.Adj a b) :
    A.card * (B.card - 1) ≤ 2 * G.edgeFinset.card := by
  classical
  have hdegree : ∀ a ∈ A, B.card - 1 ≤ G.degree a := by
    intro a ha
    have hsub : B.erase a ⊆ G.neighborFinset a := by
      intro b hb
      obtain ⟨hne, hb⟩ := Finset.mem_erase.mp hb
      exact (G.mem_neighborFinset a b).mpr (hoccupied a ha b hb hne.symm)
    have hcard := Finset.card_le_card hsub
    rw [G.card_neighborFinset_eq_degree] at hcard
    have hB : B.card ≤ (B.erase a).card + 1 := by
      by_cases haB : a ∈ B
      · exact (Finset.card_erase_add_one haB).ge
      · simp [Finset.erase_eq_of_notMem haB]
    omega
  calc
    A.card * (B.card - 1) = ∑ _a ∈ A, (B.card - 1) := by simp
    _ ≤ ∑ a ∈ A, G.degree a := Finset.sum_le_sum hdegree
    _ ≤ ∑ a, G.degree a := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ A) (by intros; omega)
    _ = 2 * G.edgeFinset.card := G.sum_degrees_eq_twice_card_edges


open scoped Classical in
/-- Explicit convenient constants for an occupied rectangle.  The terminal
lists may overlap.  In applications one first restricts to the union of two
`64 * M`-element lists, which ensures both support bounds. -/
theorem exists_long_cycle_of_occupied_rectangle [Fintype V]
    (G : SimpleGraph V) (L : Sym2 V → Finset C) (T : Finset C)
    (A B : Finset V) {M : ℕ} (hM : 3 ≤ M)
    (hV : Fintype.card V ≤ 128 * M) (hT : T.card ≤ 128 * M)
    (hA : 64 * M ≤ A.card) (hB : 64 * M ≤ B.card)
    (hoccupied : ∀ a ∈ A, ∀ b ∈ B, a ≠ b → G.Adj a b)
    (hnonempty : ∀ e ∈ G.edgeFinset, (L e).Nonempty)
    (hsize : ∀ e ∈ G.edgeFinset, (L e).card ≤ 3)
    (hfreq : ∀ a, (G.edgeFinset.filter (fun e => a ∈ L e)).card ≤ M) :
    ∃ n, M ≤ n ∧ LongRainbow.SetRainbowCycle (avoiding G L T) L n := by
  classical
  apply exists_long_cycle_avoiding G L T hM hnonempty hsize hfreq
  have hrect := rectangle_card_bound G A B hoccupied
  have hbound : (3 * M + M - 3) * (Fintype.card V - 1) + T.card * M ≤
      640 * M ^ 2 := by
    have h₁ : 3 * M + M - 3 ≤ 4 * M := by omega
    have h₂ : Fintype.card V - 1 ≤ 128 * M := by omega
    have hprod := Nat.mul_le_mul h₁ h₂
    have hTprod := Nat.mul_le_mul_right M hT
    nlinarith
  have hB' : 64 * M - 1 ≤ B.card - 1 := Nat.sub_le_sub_right hB 1
  have hlow := (Nat.mul_le_mul hA hB').trans hrect
  have hsub : 64 * M - 1 + 1 = 64 * M := by omega
  have hdense : 640 * M ^ 2 < G.edgeFinset.card := by nlinarith
  exact hbound.trans_lt hdense

/-- A filtered set-rainbow cycle remains a set-rainbow cycle in the original
graph, with explicit avoidance at every cyclic edge. -/
theorem cycle_in_original {G : SimpleGraph V} {L : Sym2 V → Finset C}
    {T : Finset C} {n : ℕ}
    (h : LongRainbow.SetRainbowCycle (avoiding G L T) L n) :
    LongRainbow.SetRainbowCycle G L n ∧
      ∃ q : Fin n → V, Function.Injective q ∧
        (∀ i, G.Adj (q i) (q (finRotate n i))) ∧
        (Pairwise fun i j => Disjoint (L s(q i, q (finRotate n i)))
          (L s(q j, q (finRotate n j)))) ∧
        ∀ i, Disjoint (L s(q i, q (finRotate n i))) T := by
  obtain ⟨hn, q, hq, ha, hr⟩ := h
  exact ⟨⟨hn, q, hq, fun i => (ha i).1, hr⟩,
    q, hq, (fun i => (ha i).1), hr, fun i => (ha i).2⟩


/-- Pull labels back to the actual finite terminal subtype. -/
def terminalLabels (L : Sym2 V → Finset C) (T : Finset V) :
    Sym2 T → Finset C := fun e => L (Sym2.map Subtype.val e)

@[simp]
theorem terminalLabels_pair (L : Sym2 V → Finset C) (T : Finset V) (u v : T) :
    terminalLabels L T s(u, v) = L s(u.val, v.val) := rfl

/-- Membership in an induced edge set maps to ambient edge membership. -/
theorem induced_edge_mem (G : SimpleGraph V) (T : Finset V) {e : Sym2 T}
    (he : e ∈ (G.induce (T : Set V)).edgeSet) :
    Sym2.map Subtype.val e ∈ G.edgeSet := by
  induction e using Sym2.inductionOn with
  | _ u v => exact he

open scoped Classical in
/-- An induced candidate graph inherits ambient label frequencies by an
injective map of actual unordered edges. -/
theorem induced_frequency_le [Fintype V] (G : SimpleGraph V)
    (L : Sym2 V → Finset C) (T : Finset V) (a : C) :
    ((G.induce (T : Set V)).edgeFinset.filter
      (fun e => a ∈ terminalLabels L T e)).card ≤
      (G.edgeFinset.filter (fun e => a ∈ L e)).card := by
  classical
  apply Finset.card_le_card_of_injOn (Sym2.map Subtype.val)
  · intro e he
    obtain ⟨he, ha⟩ := Finset.mem_filter.mp he
    exact Finset.mem_filter.mpr
      ⟨mem_edgeFinset.mpr (induced_edge_mem G T (mem_edgeFinset.mp he)), ha⟩
  · intro e _ e' _ heq
    exact Sym2.map.injective Subtype.val_injective heq

/-- The temporary collision-free candidate graph on actual terminal vertices. -/
def terminalGraph (G : SimpleGraph V) (L : Sym2 V → Finset V) (T : Finset V) :
    SimpleGraph T := avoiding (G.induce (T : Set V)) (terminalLabels L T) T

@[simp]
theorem terminalGraph_adj (G : SimpleGraph V) (L : Sym2 V → Finset V)
    (T : Finset V) (u v : T) :
    (terminalGraph G L T).Adj u v ↔
      G.Adj u.val v.val ∧ Disjoint (L s(u.val, v.val)) T := Iff.rfl

open scoped Classical in
/-- Complete mixed-role occupied-list extraction, directly on ambient original
vertices.  The only hypotheses are real graph-edge occupancy, label bounds, and
exact list sizes; no separate density or label-filter oracle is assumed. -/
theorem exists_long_terminal_cycle [Fintype V]
    (G : SimpleGraph V) (L : Sym2 V → Finset V) (A B : Finset V)
    {M : ℕ} (hM : 3 ≤ M) (hA : A.card = 64 * M) (hB : B.card = 64 * M)
    (hoccupied : ∀ a ∈ A, ∀ b ∈ B, a ≠ b → G.Adj a b)
    (hnonempty : ∀ e ∈ G.edgeFinset, (L e).Nonempty)
    (hsize : ∀ e ∈ G.edgeFinset, (L e).card ≤ 3)
    (hfreq : ∀ a, (G.edgeFinset.filter (fun e => a ∈ L e)).card ≤ M) :
    ∃ n, M ≤ n ∧ LongRainbow.SetRainbowCycle
      (terminalGraph G L (A ∪ B)) (terminalLabels L (A ∪ B)) n := by
  classical
  let T := A ∪ B
  let A' : Finset T := A.subtype (fun v => v ∈ T)
  let B' : Finset T := B.subtype (fun v => v ∈ T)
  have hAT : A ⊆ T := Finset.subset_union_left
  have hBT : B ⊆ T := Finset.subset_union_right
  have hAc : A'.card = 64 * M := by
    dsimp [A']
    rw [Finset.card_subtype, Finset.filter_eq_self.mpr hAT]
    exact hA
  have hBc : B'.card = 64 * M := by
    dsimp [B']
    rw [Finset.card_subtype, Finset.filter_eq_self.mpr hBT]
    exact hB
  have hTc : T.card ≤ 128 * M := by
    have hc := Finset.card_union_le A B
    dsimp [T]
    omega
  have hmap : ∀ e ∈ (G.induce (T : Set V)).edgeFinset,
      Sym2.map Subtype.val e ∈ G.edgeFinset := by
    intro e he
    exact mem_edgeFinset.mpr (induced_edge_mem G T (mem_edgeFinset.mp he))
  apply exists_long_cycle_of_occupied_rectangle
    (G.induce (T : Set V)) (terminalLabels L T) T A' B' hM
    (by simpa using hTc) hTc hAc.ge hBc.ge
  · intro a ha b hb hab
    apply hoccupied a.val ?_ b.val ?_ (fun he => hab (Subtype.ext he))
    · simpa [A'] using ha
    · simpa [B'] using hb
  · intro e he
    exact hnonempty _ (hmap e he)
  · intro e he
    exact hsize _ (hmap e he)
  · intro a
    exact (induced_frequency_le G L T a).trans (hfreq a)

/-- The filtered actual-terminal graph has a genuine path representation in an
original graph whenever the stored ambient tokens are individually simple.
This discharges the global label/terminal separation needed for cycle lifting. -/
def terminalPathRepresentation (G H : SimpleGraph V)
    (L : Sym2 V → Finset V) (T : Finset V)
    (path : ∀ {u v}, G.Adj u v → H.Walk u v)
    (hpath : ∀ {u v} (h : G.Adj u v), (path h).IsPath)
    (hinternal : ∀ {u v} (h : G.Adj u v) {x}, x ∈ (path h).support →
      x ≠ u → x ≠ v → x ∈ L s(u, v)) :
    LongRainbow.PathRepresentation (terminalGraph G L T) H
      Subtype.val (terminalLabels L T) :=
  pathRepresentation (G.induce (T : Set V)) H Subtype.val (terminalLabels L T) T
    Subtype.val_injective (fun v => v.property) (fun h => path h)
    (fun h => hpath h) (fun h => hinternal h)


/-- Keep only occupied nonloop pairs across two possibly overlapping lists.
Restricting to this graph ensures that every edge of a clearing cycle can be
used as the insertion pair of the incoming token. -/
def rectangle (G : SimpleGraph V) (A B : Finset V) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ ((u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A))
  symm := ⟨by
    rintro u v ⟨h, hAB | hBA⟩
    · exact ⟨h.symm, Or.inr ⟨hAB.2, hAB.1⟩⟩
    · exact ⟨h.symm, Or.inl ⟨hBA.2, hBA.1⟩⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

@[simp]
theorem rectangle_adj (G : SimpleGraph V) (A B : Finset V) (u v : V) :
    (rectangle G A B).Adj u v ↔
      G.Adj u v ∧ ((u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A)) := Iff.rfl

theorem rectangle_le (G : SimpleGraph V) (A B : Finset V) : rectangle G A B ≤ G :=
  fun _ _ h => h.1

open scoped Classical in
/-- Complete clearing theorem for lists of at least `64 * M` fresh endpoints.
The resulting cycle lies entirely in the admissible rectangle, and has no
endpoint/internal-label collision. -/
theorem exists_clearing_cycle [Fintype V]
    (G : SimpleGraph V) (L : Sym2 V → Finset V) (A B : Finset V)
    {M : ℕ} (hM : 3 ≤ M) (hA : 64 * M ≤ A.card) (hB : 64 * M ≤ B.card)
    (hoccupied : ∀ a ∈ A, ∀ b ∈ B, a ≠ b → G.Adj a b)
    (hnonempty : ∀ e ∈ G.edgeFinset, (L e).Nonempty)
    (hsize : ∀ e ∈ G.edgeFinset, (L e).card ≤ 3)
    (hfreq : ∀ a, (G.edgeFinset.filter (fun e => a ∈ L e)).card ≤ M) :
    ∃ A' ⊆ A, ∃ B' ⊆ B, A'.card = 64 * M ∧ B'.card = 64 * M ∧
      ∃ n, M ≤ n ∧ LongRainbow.SetRainbowCycle
        (terminalGraph (rectangle G A' B') L (A' ∪ B'))
        (terminalLabels L (A' ∪ B')) n := by
  classical
  obtain ⟨A', hA'A, hA'⟩ := Finset.exists_subset_card_eq hA
  obtain ⟨B', hB'B, hB'⟩ := Finset.exists_subset_card_eq hB
  refine ⟨A', hA'A, B', hB'B, hA', hB', ?_⟩
  have hsub := edgeFinset_mono (rectangle_le G A' B')
  apply exists_long_terminal_cycle (rectangle G A' B') L A' B' hM hA' hB'
  · intro a ha b hb hab
    exact ⟨hoccupied a (hA'A ha) b (hB'B hb) hab, Or.inl ⟨ha, hb⟩⟩
  · intro e he
    exact hnonempty e (hsub he)
  · intro e he
    exact hsize e (hsub he)
  · intro a
    exact (Finset.card_le_card (Finset.filter_subset_filter _ hsub)).trans (hfreq a)

open scoped Classical in
/-- The occupied-list theorem with an actual original simple-cycle lift and
EXACT old-token edge union.  It neither assumes global endpoint/interior
separation nor replaces a closed trail by a purported simple cycle. -/
theorem exists_clearing_lift [Fintype V]
    (G H : SimpleGraph V) (L : Sym2 V → Finset V) (A B : Finset V)
    {M : ℕ} (hM : 3 ≤ M) (hA : 64 * M ≤ A.card) (hB : 64 * M ≤ B.card)
    (hoccupied : ∀ a ∈ A, ∀ b ∈ B, a ≠ b → G.Adj a b)
    (hnonempty : ∀ e ∈ G.edgeFinset, (L e).Nonempty)
    (hsize : ∀ e ∈ G.edgeFinset, (L e).card ≤ 3)
    (hfreq : ∀ a, (G.edgeFinset.filter (fun e => a ∈ L e)).card ≤ M)
    (path : ∀ {u v}, G.Adj u v → H.Walk u v)
    (hpath : ∀ {u v} (h : G.Adj u v), (path h).IsPath)
    (hinternal : ∀ {u v} (h : G.Adj u v) {x}, x ∈ (path h).support →
      x ≠ u → x ≠ v → x ∈ L s(u, v)) :
    ∃ n, M ≤ n ∧ ∃ q : Fin n → V, Function.Injective q ∧
      ∃ ha : ∀ i, G.Adj (q i) (q (finRotate n i)),
        (∀ i, (q i ∈ A ∧ q (finRotate n i) ∈ B) ∨
          (q i ∈ B ∧ q (finRotate n i) ∈ A)) ∧
        ∃ v, ∃ p : H.Walk v v, p.IsCycle ∧
          p.length = ∑ i, (path (ha i)).length ∧ n ≤ p.length ∧
          p.edgeSet = ⋃ i, (path (ha i)).edgeSet := by
  classical
  obtain ⟨A', hA'A, B', hB'B, _hA', _hB', n, hn, hc⟩ :=
    exists_clearing_cycle G L A B hM hA hB hoccupied hnonempty hsize hfreq
  let R := terminalPathRepresentation (rectangle G A' B') H L (A' ∪ B')
    (fun h => path h.1) (fun h => hpath h.1) (fun h => hinternal h.1)
  obtain ⟨q, ha, v, p, hq, hp, hlen, hlenge, hedge, _hverts⟩ := hc.exists_lift R
  refine ⟨n, hn, (fun i => (q i).val), Subtype.val_injective.comp hq,
    (fun i => (ha i).1.1), ?_, v, p, hp, hlen, hlenge, hedge⟩
  intro i
  rcases (ha i).1.2 with h | h
  · exact Or.inl ⟨hA'A h.1, hB'B h.2⟩
  · exact Or.inr ⟨hB'B h.1, hA'A h.2⟩

end MixedRoleFilter
