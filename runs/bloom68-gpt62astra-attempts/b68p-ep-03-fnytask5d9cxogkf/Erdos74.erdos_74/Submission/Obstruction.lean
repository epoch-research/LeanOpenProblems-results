import FormalConjecturesUtil

/-!
# Local bipartizations and four-colorability

We construct a diverging budget `witness` for which the finite-subgraph deletion
bound `DeletionBound G witness` forces `G` to be four-colorable. The two main steps are:

* `repair`: if every subgraph on at most `2 * certBudget L k` vertices can be
  repaired with `k` deletions, then some single deletion of at most `k` edges
  repairs every edge set of size at most `L` simultaneously.
* `color_of_local`: apply the simultaneous deletions at a sequence of scales. In
  each component, use expanding neighborhoods of their endpoints to form layers.
  Each layer is bipartite, and alternating palettes between layers suffices.
-/

open SimpleGraph Filter

namespace Erdos74.Obstruction

/-- Number of ground elements in the branching-tree certificate. -/
def certBudget (L : ℕ) : ℕ → ℕ
  | 0 => L
  | k + 1 => L + L * certBudget L k

/-- A family of bounded-size sets that defeats every k-element hitting set already does so on
one bounded finite subset of the ground set. No finiteness of the ambient family is needed. -/
theorem finite_certificate {α : Type*} (L k : ℕ) (P : Finset α → Prop)
    (hL : ∀ A, P A → A.card ≤ L)
    (hbad : ∀ D : Finset α, D.card ≤ k → ∃ A, P A ∧ Disjoint A D) :
    ∃ U : Finset α, U.card ≤ certBudget L k ∧
      ∀ D : Finset α, D.card ≤ k → ∃ A, P A ∧ A ⊆ U ∧ Disjoint A D := by
  classical
  induction k generalizing P with
  | zero =>
    obtain ⟨A, hA, _⟩ := hbad ∅ (by simp)
    refine ⟨A, hL A hA, ?_⟩
    intro D hD
    have hz : D = ∅ := Finset.card_eq_zero.mp (by omega)
    exact ⟨A, hA, le_rfl, by simp [hz]⟩
  | succ k ih =>
    obtain ⟨A, hA, _⟩ := hbad ∅ (by simp)
    have child (e : α) := ih (fun B => P B ∧ e ∉ B) (fun B hB => hL B hB.1) (by
      intro D hD
      obtain ⟨B, hB, hd⟩ := hbad (insert e D) ((Finset.card_insert_le e D).trans (by omega))
      rw [Finset.disjoint_insert_right] at hd
      exact ⟨B, ⟨hB, hd.1⟩, hd.2⟩)
    choose U hU hw using child
    refine ⟨A ∪ A.biUnion U, ?_, ?_⟩
    · calc
        _ ≤ A.card + (A.biUnion U).card := Finset.card_union_le _ _
        _ ≤ L + ∑ x ∈ A, (U x).card := Nat.add_le_add (hL A hA) Finset.card_biUnion_le
        _ ≤ L + ∑ _x ∈ A, certBudget L k := Nat.add_le_add_left (Finset.sum_le_sum (fun x _ => hU x)) _
        _ ≤ certBudget L (k + 1) := by simp [certBudget, Nat.mul_le_mul_right _ (hL A hA)]
    · intro D hD
      by_cases hd : Disjoint A D
      · exact ⟨A, hA, Finset.subset_union_left, hd⟩
      · obtain ⟨e, hea, hed⟩ := Finset.not_disjoint_iff.mp hd
        obtain ⟨B, ⟨hB, heB⟩, hBU, hBD⟩ := hw e (D.erase e) (by rw [Finset.card_erase_of_mem hed]; omega)
        refine ⟨B, hB, ?_, ?_⟩
        · intro b hb
          exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨e, hea, hBU hb⟩)
        · rw [← Finset.insert_erase hed, Finset.disjoint_insert_right]
          exact ⟨heB, hBD⟩

variable {V W : Type*}

/-- The vertices incident to the indicated finite set of unordered pairs. -/
noncomputable def ends (E : Finset (Sym2 V)) : Finset V := by
  classical
  exact E.biUnion Sym2.toFinset

lemma mem_ends {E : Finset (Sym2 V)} {u v : V} (h : s(u, v) ∈ E) : u ∈ ends E := by
  classical
  exact Finset.mem_biUnion.mpr ⟨_, h, by simp⟩

lemma card_ends (E : Finset (Sym2 V)) : (ends E).card ≤ E.card * 2 := by
  classical
  apply Finset.card_biUnion_le_card_mul
  intro a _
  induction a using Sym2.ind with
  | h u v =>
    simpa [Sym2.toFinset_mk_eq] using Finset.card_insert_le u ({v} : Finset V)

/-- A walk of length at most `r` from `v` reaches the set of centers `S`. -/
def Near (G : SimpleGraph V) (S : Finset V) (r : ℕ) (v : V) : Prop :=
  ∃ t ∈ S, ∃ p : G.Walk v t, p.length ≤ r

lemma near_self (G : SimpleGraph V) {S : Finset V} {v : V} (h : v ∈ S) (r : ℕ) : Near G S r v :=
  ⟨v, h, Walk.nil, Nat.zero_le _⟩

lemma near_adj {G : SimpleGraph V} {S T : Finset V} {r : ℕ} {u v : V}
    (h : Near G S r u) (hs : S ⊆ T) (huv : G.Adj u v) : Near G T (r + 1) v := by
  obtain ⟨t, ht, p, hp⟩ := h
  exact ⟨t, hs ht, p.cons huv.symm, by simpa using Nat.succ_le_succ hp⟩

/-- Stop at the first deleted edge: its near endpoint is already a center. -/

lemma cut_walk {G : SimpleGraph V} {E : Finset (Sym2 V)} {S : Finset V}
    (hS : ends E ⊆ S) {v t : V} (p : G.Walk v t) (ht : t ∈ S) :
    Near (G.deleteEdges E) S p.length v := by
  induction p with
  | nil => exact near_self _ ht _
  | @cons v u t hvu q ih =>
    by_cases he : s(v, u) ∈ E
    · exact near_self _ (hS (mem_ends he)) _
    · obtain ⟨a, ha, q', hq'⟩ := ih ht
      exact ⟨a, ha, q'.cons (show (G.deleteEdges E).Adj v u from SimpleGraph.deleteEdges_adj.mpr ⟨hvu, he⟩), by simpa using Nat.succ_le_succ hq'⟩

lemma near_cut {G : SimpleGraph V} {E : Finset (Sym2 V)} {S : Finset V} {v : V} {r : ℕ}
    (hS : ends E ⊆ S) (h : Near G S r v) : Near (G.deleteEdges E) S r v := by
  obtain ⟨t, ht, p, hp⟩ := h
  obtain ⟨a, ha, q, hq⟩ := cut_walk hS p ht
  exact ⟨a, ha, q, hq.trans hp⟩

/-- Every finite edge set up to a given size gives a bipartite graph. -/
def Local (Q : SimpleGraph V) (L : ℕ) : Prop := ∀ F : Finset (Sym2 V),
  F.card ≤ L → (F : Set (Sym2 V)) ⊆ Q.edgeSet → (fromEdgeSet (F : Set (Sym2 V))).IsBipartite

/-- Propagate a bit along a walk of the indicated length. -/
def carry (b : Bool) (n : ℕ) : Bool := if Even n then b else !b

lemma carry_eq {Q : SimpleGraph V} {u v : V} (c : Q.Coloring Bool) (p : Q.Walk u v) :
    carry (c v) p.length = c u := by
  have h := c.even_length_iff_congr p
  cases hu : c u <;> cases hv : c v <;> simp_all [carry]

/-- Suppose every vertex of `H` maps within radius `r` of one of `S` in `Q`. Assign
bits to the centers and propagate them along a chosen walk for each vertex. If
all assignments failed, one failed edge and its two walks per assignment would
give a small nonbipartite edge set in `Q`. -/

lemma anchored {Q : SimpleGraph V} {H : SimpleGraph W} {L r : ℕ} (hQ : Local Q L)
    (S : Finset V) (a : W → V) (he : ∀ {u v}, H.Adj u v → Q.Adj (a u) (a v))
    (hr : ∀ v, ∃ t ∈ S, ∃ p : Q.Walk (a v) t, p.length ≤ r)
    (hL : 2 ^ S.card * (2 * r + 1) ≤ L) : H.IsBipartite := by
  classical
  choose t ht p hp using hr
  let bit (c : S → Bool) (v : W) := carry (c ⟨t v, ht v⟩) (p v).length
  by_contra hn
  have bad (c : S → Bool) : ∃ x y, H.Adj x y ∧ bit c x = bit c y := by
    by_contra! h
    exact hn ⟨H.recolorOfEquiv finTwoEquiv.symm (Coloring.mk (bit c) (fun {u v} => h u v))⟩
  choose x y hxy heq using bad
  let A (c : S → Bool) : Finset (Sym2 V) :=
    insert s(a (x c), a (y c)) ((p (x c)).edges.toFinset ∪ (p (y c)).edges.toFinset)
  have sizeA (c : S → Bool) : (A c).card ≤ 2 * r + 1 := by
    have h1 := (Finset.card_insert_le s(a (x c), a (y c)) ((p (x c)).edges.toFinset ∪ (p (y c)).edges.toFinset))
    have h2 := Finset.card_union_le (p (x c)).edges.toFinset (p (y c)).edges.toFinset
    have hx : (p (x c)).edges.toFinset.card ≤ r := (List.toFinset_card_le _).trans (by simpa only [Walk.length_edges] using hp (x c))
    have hy : (p (y c)).edges.toFinset.card ≤ r := (List.toFinset_card_le _).trans (by simpa only [Walk.length_edges] using hp (y c))
    dsimp [A]
    omega
  have goodA (c : S → Bool) : (A c : Set _) ⊆ Q.edgeSet := by
    intro e ha
    rcases Finset.mem_insert.mp ha with rfl | h
    · exact he (hxy c)
    · rcases Finset.mem_union.mp h with h | h
      · exact (p (x c)).edges_subset_edgeSet (List.mem_toFinset.mp h)
      · exact (p (y c)).edges_subset_edgeSet (List.mem_toFinset.mp h)
  let U := Finset.univ.biUnion A
  have AU (c) : A c ⊆ U := fun _ hm => Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ _, hm⟩
  have hU : U.card ≤ L := calc
    _ ≤ (Finset.univ : Finset (S → Bool)).card * (2 * r + 1) := Finset.card_biUnion_le_card_mul _ _ _ (fun c _ => sizeA c)
    _ ≤ L := by simpa using hL
  have subU : (U : Set _) ⊆ Q.edgeSet := by
    intro e he
    obtain ⟨c, _, h⟩ := Finset.mem_biUnion.mp he
    exact goodA c h
  let J := fromEdgeSet (↑U : Set (Sym2 V))
  let C : J.Coloring Bool := J.recolorOfEquiv finTwoEquiv (hQ U hU subU).some
  let c : S → Bool := fun s => C s.val
  have pcolor (v : W) (h : (p v).edges.toFinset ⊆ U) : bit c v = C (a v) := by
    have hle : ∀ e ∈ (p v).edges, e ∈ J.edgeSet := by
      intro e he
      rw [edgeSet_fromEdgeSet]
      exact ⟨h (List.mem_toFinset.mpr he), Q.not_isDiag_of_mem_edgeSet ((p v).edges_subset_edgeSet he)⟩
    simpa [bit, c] using carry_eq C ((p v).transfer J hle)
  have hx := pcolor (x c) (Finset.subset_union_left.trans ((Finset.subset_insert ..).trans (AU c)))
  have hy := pcolor (y c) (Finset.subset_union_right.trans ((Finset.subset_insert ..).trans (AU c)))
  apply C.valid ((fromEdgeSet_adj _).mpr ⟨AU c (Finset.mem_insert_self ..), (he (hxy c)).ne⟩)
  exact hx.symm.trans ((heq c).trans hy)

/-- Bipartite layers, each adjacent only to itself and adjacent layers, suffice for four colors. -/
theorem four_colorable_of_layers {α : Type*} (G : SimpleGraph α) (a : α → ℕ)
    (near : ∀ {u v}, G.Adj u v → a u ≤ a v + 1 ∧ a v ≤ a u + 1)
    (hb : ∀ i, (G.induce {v | a v = i}).IsBipartite) : G.Colorable 4 := by
  classical
  let c (i : ℕ) := (hb i).some
  let b (v : α) (i : ℕ) : Fin 2 := if h : a v = i then c i ⟨v, h⟩ else 0
  use fun v => Fin.ofNat 4 (2 * (a v % 2) + (b v (a v)).val)
  intro u v huv he
  have h := congrArg Fin.val he
  change (2 * (a u % 2) + (b u (a u)).val) % 4 = (2 * (a v % 2) + (b v (a v)).val) % 4 at h
  have hn := near huv
  have hu := (b u (a u)).isLt
  have hv := (b v (a v)).isLt
  have ha : a u = a v := by omega
  have hh : b u (a u) = b v (a v) := Fin.ext (by omega)
  have hne := (c (a v)).valid (show (G.induce {x | a x = a v}).Adj ⟨u, ha⟩ ⟨v, rfl⟩ from huv)
  apply hne
  simpa [b, ha] using hh

/-- The finite-subgraph edge deletion bound, expressed with actual finite deletion sets. -/
def DeletionBound (G : SimpleGraph V) (f : ℕ → ℕ) : Prop :=
  ∀ A : G.Subgraph, A.verts.Finite → ∃ E : Finset (Sym2 V),
    E.card ≤ f A.verts.ncard ∧ (A.deleteEdges (E : Set (Sym2 V))).coe.IsBipartite

/-- A small deletion set simultaneously repairs every edge subgraph up to a prescribed size. -/
theorem repair {G : SimpleGraph V} {f : ℕ → ℕ}
    (h : DeletionBound G f) (L k : ℕ)
    (hs : ∀ n ≤ 2 * certBudget L k, f n ≤ k) :
    ∃ D : Finset (Sym2 V), D.card ≤ k ∧ Local (G.deleteEdges D) L := by
  classical
  let P (F : Finset (Sym2 V)) := F.card ≤ L ∧ (F : Set _) ⊆ G.edgeSet ∧
    ¬ (fromEdgeSet (F : Set (Sym2 V))).IsBipartite
  by_contra hn
  have nohit (D : Finset (Sym2 V)) (hd : D.card ≤ k) : ∃ F, P F ∧ Disjoint F D := by
    have nloc : ¬ Local (G.deleteEdges D) L := fun ht => hn ⟨D, hd, ht⟩
    simp only [Local, not_forall] at nloc
    obtain ⟨F, hF, hFG, hb⟩ := nloc
    rw [edgeSet_deleteEdges] at hFG
    exact ⟨F, ⟨hF, fun _ he => (hFG he).1, hb⟩, Finset.disjoint_left.mpr fun _ he => (hFG he).2⟩
  -- Realize the finite certificate inside one induced subgraph of bounded order.
  obtain ⟨U, hU, badU⟩ := finite_certificate L k P (fun _ hF => hF.1) nohit
  let A := (⊤ : G.Subgraph).induce (ends U : Set V)
  have hbnd : A.verts.ncard ≤ 2 * certBudget L k := calc
    A.verts.ncard = (ends U).card := Set.ncard_coe_finset _
    _ ≤ U.card * 2 := card_ends U
    _ ≤ 2 * certBudget L k := by omega
  obtain ⟨D, hD, hbip⟩ := h A (ends U).finite_toSet
  obtain ⟨F, ⟨_, hFG, hbad⟩, hFU, hdis⟩ := badU D (hD.trans (hs _ hbnd))
  apply hbad
  let C := hbip.some
  let col (v : V) : Fin 2 := if hv : v ∈ ends U then C ⟨v, hv⟩ else 0
  use col
  intro v w hvw
  have he := ((fromEdgeSet_adj _).mp hvw).1
  have hv := mem_ends (hFU he)
  have hw := mem_ends (show s(w, v) ∈ U from by rw [Sym2.eq_swap]; exact hFU he)
  have hnD := Finset.disjoint_left.mp hdis he
  have hc := C.valid (show (A.deleteEdges D).coe.Adj ⟨v, hv⟩ ⟨w, hw⟩ from ⟨⟨hv, hw, hFG he⟩, hnD⟩)
  simpa [col, hv, hw] using hc

/-- A bound on the number of centers at level `i`. -/
def cap (i : ℕ) := (i + 2) * ((i + 2) * 2) + 1

/-- How many surviving edges suffice to test the `i`-th layer for bipartiteness. -/
def edgeScale (i : ℕ) := 2 ^ cap i * (2 * i + 1)

/-- Include a root of the component, and all deletion endpoints up to scale `i + 1`. -/
noncomputable def seeds (D : ℕ → Finset (Sym2 V)) (x : V) (i : ℕ) : Finset V := by
  classical
  exact insert x ((Finset.range (i + 2)).biUnion fun j => ends (D j))

lemma mem_seeds (D : ℕ → Finset (Sym2 V)) (x : V) (i : ℕ) : x ∈ seeds D x i := by
  classical
  simp [seeds]

lemma ends_seeds (D : ℕ → Finset (Sym2 V)) (x : V) {i j : ℕ} (hj : j < i + 2) : ends (D j) ⊆ seeds D x i := by
  classical
  exact fun v hv => Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hj, hv⟩)

lemma inc_seeds (D : ℕ → Finset (Sym2 V)) (x : V) (i : ℕ) : seeds D x i ⊆ seeds D x (i + 1) := by
  classical
  intro v h
  rcases Finset.mem_insert.mp h with rfl | h
  · exact mem_seeds ..
  · obtain ⟨j, hj, hv⟩ := Finset.mem_biUnion.mp h
    exact ends_seeds D x (by have := Finset.mem_range.mp hj; omega) hv

lemma card_seeds (D : ℕ → Finset (Sym2 V)) (hd : ∀ j, (D j).card ≤ j) (x : V) (i : ℕ) :
    (seeds D x i).card ≤ cap i := by
  classical
  apply (Finset.card_insert_le ..).trans (Nat.succ_le_succ ?_)
  refine (Finset.card_biUnion_le_card_mul _ _ ((i + 2) * 2) ?_).trans_eq (by simp)
  intro j hj
  apply (card_ends _).trans
  exact Nat.mul_le_mul_right _ ((hd j).trans (Finset.mem_range.mp hj).le)

/-- Uniform local approximate bipartiteness on the chosen scales yields a single four-coloring. -/
theorem color_of_local (G : SimpleGraph V) (D : ℕ → Finset (Sym2 V)) (hd : ∀ i, (D i).card ≤ i)
    (hloc : ∀ i, Local (G.deleteEdges (D i)) (edgeScale i)) : G.Colorable 4 := by
  classical
  apply colorable_iff_forall_connectedComponent.mpr
  intro C
  obtain ⟨x, hx⟩ := C.nonempty_supp
  let S := seeds D x
  have reach (v : C) : ∃ i, Near G (S i) i v.val := by
    obtain ⟨p⟩ := C.reachable_of_mem_supp v.property hx
    exact ⟨p.length, x, mem_seeds D x _, p, le_rfl⟩
  -- First level whose neighborhood contains the vertex.
  let a (v : C) := Nat.find (reach v)
  have hat (v : C) : Near G (S (a v)) (a v) v.val := Nat.find_spec (reach v)
  have below (v : C) {i} (hi : Near G (S i) i v.val) : a v ≤ i := Nat.find_min' (reach v) hi
  have step {v w : C} (h : C.toSimpleGraph.Adj v w) : a w ≤ a v + 1 :=
    below w (near_adj (hat v) (inc_seeds D x _) h)
  apply four_colorable_of_layers _ a (fun h => ⟨step h.symm, step h⟩)
  intro i
  let M := {v : C | a v = i}
  apply anchored (r := i) (hloc i) (S i) (fun v : M => v.val.val) ?_ ?_ ?_
  · -- A deleted edge would have put its endpoints in an earlier layer.
    intro v w hvw
    change G.Adj v.val.val w.val.val at hvw
    apply deleteEdges_adj.mpr ⟨hvw, ?_⟩
    intro he
    have he' : s(v.val.val, w.val.val) ∈ D i := he
    cases i with
    | zero =>
      have hz : D 0 = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (hd 0))
      simp [hz] at he'
    | succ j =>
      have early := below v.val (near_self G (ends_seeds D x (show j + 1 < j + 2 by omega) (mem_ends he')) j)
      have eqv : a v.val = j + 1 := v.property
      omega
  · intro v
    have eqv : a v.val = i := v.property
    exact near_cut (ends_seeds D x (show i < i + 2 by omega)) (eqv ▸ hat v.val)
  · exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (card_seeds D hd x i))

/-- A single diverging profile small enough on any specified sequence of initial segments. -/
noncomputable def slow (N : ℕ → ℕ) (n : ℕ) := Nat.find (show ∃ k, n ≤ k + N k from ⟨n, by omega⟩)

lemma slow_le {N : ℕ → ℕ} {n k : ℕ} (h : n ≤ N k) : slow N n ≤ k := Nat.find_min' _ (by omega)

lemma tends_slow (N : ℕ → ℕ) : Tendsto (slow N) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro b
  let t := (Finset.range b).sup (fun k => k + N k)
  refine ⟨t + 1, ?_⟩
  intro n hn
  by_contra! h
  have hmem : slow N n ∈ Finset.range b := Finset.mem_range.mpr h
  have hle : slow N n + N (slow N n) ≤ t := Finset.le_sup (f := fun k => k + N k) hmem
  have hval : n ≤ slow N n + N (slow N n) := Nat.find_spec (p := fun k => n ≤ k + N k) _
  omega

/-- The vertex threshold for the repair at scale `k`. -/
def threshold (k : ℕ) := 2 * certBudget (edgeScale k) k

noncomputable def witness : ℕ → ℕ := slow threshold

lemma witness_tendsto : Tendsto witness atTop atTop := tends_slow threshold

theorem four_colorable (G : SimpleGraph V) (hf : DeletionBound G witness) : G.Colorable 4 := by
  have hD (i : ℕ) := repair hf (edgeScale i) i (fun _ hn => slow_le (N := threshold) hn)
  choose D hd hl using hD
  exact color_of_local G D hd hl

end Erdos74.Obstruction
