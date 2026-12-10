import FormalConjecturesUtil

/-!
# Local book locking, pruning, and the ordered-wedge test

All thresholds refer to codegrees in the *current* graph. A book consists of a
spine and fourteen internally vertex-disjoint alternate paths of length three.
All counts are finite; a wedge has a distinguished first neighbor and two
*distinct* endpoints. Rich-witness mass is counted by wedges, not by squares.
-/

noncomputable section
namespace E713.CapLock
open Finset

variable {V : Type*} [DecidableEq V]

/-- Interior vertices of an oriented alternate path. -/
def ends (p : V × V) : Finset V := {p.1, p.2}

lemma ends_card_le (p : V × V) : (ends p).card ≤ 2 := card_le_two

/-- First interior adjacent to the root; second adjacent to the hub. -/
def Page (G : SimpleGraph V) (r u : V) (p : V × V) : Prop :=
  G.Adj r p.1 ∧ G.Adj p.1 p.2 ∧ G.Adj p.2 u ∧ r ∉ ends p ∧ u ∉ ends p

/-- An uninduced central-edge book, rooted at the first spine endpoint. -/
structure Book (G : SimpleGraph V) (r : V) where
  hub : V
  pages : Finset (V × V)
  spine : G.Adj r hub
  page : ∀ p ∈ pages, Page G r hub p
  apart : (pages : Set (V × V)).PairwiseDisjoint ends
  card : pages.card = 14

/-- The 29 labels to be avoided by another book at the same root. -/
def Book.offRoot {G : SimpleGraph V} {r : V} (b : Book G r) : Finset V :=
  insert b.hub (b.pages.biUnion ends)

lemma Book.card_offRoot_le {G : SimpleGraph V} {r : V} (b : Book G r) : b.offRoot.card ≤ 29 := by
  have h := card_biUnion_le_card_mul b.pages ends 2 (fun p _ => ends_card_le p)
  have := card_insert_le b.hub (b.pages.biUnion ends)
  rw [b.card] at h
  unfold offRoot
  omega

lemma Book.root_notMem {G : SimpleGraph V} {r : V} (b : Book G r) : r ∉ b.offRoot := by
  simp only [offRoot, mem_insert, mem_biUnion, not_or, not_exists, not_and]
  exact ⟨b.spine.ne, fun p hp => (b.page p hp).2.2.2.1⟩

/-- View a book of a subgraph in the larger graph, on identical labels. -/
def Book.mono {G H : SimpleGraph V} {r : V} (b : Book H r) (hle : H ≤ G) : Book G r where
  hub := b.hub
  pages := b.pages
  spine := hle b.spine
  page p hp := by rcases b.page p hp with ⟨a,c,d,h⟩; exact ⟨hle a, hle c, hle d, h⟩
  apart := b.apart
  card := b.card

variable [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

def common (v z : V) : Finset V := G.neighborFinset v ∩ G.neighborFinset z

def codeg (v z : V) : ℕ := (common G v z).card

@[simp] lemma mem_common {v z x : V} : x ∈ common G v z ↔ G.Adj v x ∧ G.Adj z x := by
  simp [common]

lemma codeg_comm (v z : V) : codeg G v z = codeg G z v := by simp [codeg, common, inter_comm]

def Close (K : ℕ) (v z : V) : Prop := v ≠ z ∧ K ≤ codeg G v z

instance closeDecidableRel (K : ℕ) : DecidableRel (Close G K) :=
  fun v z => inferInstanceAs (Decidable (v ≠ z ∧ K ≤ codeg G v z))

lemma close_comm {K : ℕ} {v z : V} : Close G K v z ↔ Close G K z v := by
  rw [Close, Close, codeg_comm G v z, ne_comm]

lemma Close.mono {H : SimpleGraph V} [DecidableRel H.Adj] (hle : H ≤ G) {K : ℕ} {v z : V}
    (h : Close H K v z) : Close G K v z :=
by
  refine ⟨h.1, h.2.trans (card_le_card ?_)⟩
  intro x hx
  exact (mem_common G).mpr ⟨hle ((mem_common H).mp hx).1, hle ((mem_common H).mp hx).2⟩

def M (K : ℕ) (v x : V) : Finset V := (G.neighborFinset x).filter (Close G K v)

def capacity (K : ℕ) (v x : V) : ℕ := 1 + (M G K v x).card

@[simp] lemma mem_M {K : ℕ} {v x z : V} : z ∈ M G K v x ↔ G.Adj x z ∧ Close G K v z := by
  simp [M]

/-- No close pair admits a rooted central book avoiding its protected mate. -/
def Locked (K : ℕ) : Prop := ∀ r s, Close G K r s → ∀ b : Book G r, s ∈ b.offRoot

theorem Locked.mono {H : SimpleGraph V} [DecidableRel H.Adj] {K : ℕ} (h : Locked G K)
    (hle : H ≤ G) : Locked H K := fun r s hc b => h r s (hc.mono G hle) (b.mono hle)

omit [Fintype V] in
/-- Greedy distinct representatives outside a fixed reserve. At a step we avoid
only `reserve` and the representatives already chosen, not whole paths. -/
private lemma pick_representatives (s reserve : Finset V) (pool : V → Finset V)
    (h : ∀ z ∈ s, reserve.card + s.card ≤ (pool z).card) :
    ∃ f : V → V, (∀ z ∈ s, f z ∈ pool z ∧ f z ∉ reserve) ∧ Set.InjOn f (↑s) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨id, by simp, by simp⟩
  | @insert z s hz ih =>
    rw [card_insert_of_notMem hz] at h
    obtain ⟨f, hf, hinj⟩ := ih (fun t ht => Nat.le_trans (by omega) (h t (mem_insert_of_mem ht)))
    obtain ⟨y, hy, hy'⟩ := exists_mem_notMem_of_card_lt_card (s := reserve ∪ s.image f) (t := pool z)
      (by have := h z (mem_insert_self ..); have := card_union_le reserve (s.image f)
          have := card_image_le (s := s) (f := f); omega)
    rw [mem_union, not_or] at hy'
    let g := Function.update f z y
    refine ⟨g, ?_, ?_⟩
    · intro t ht
      rcases mem_insert.mp ht with rfl | ht
      · simpa [g] using And.intro hy hy'.1
      · simpa [g, Function.update_of_ne (ne_of_mem_of_not_mem ht hz)] using hf t ht
    · intro t ht t' ht' heq
      by_cases ht0 : t = z
      · subst t
        by_contra hne
        have h' := (mem_insert.mp ht').resolve_left (Ne.symm hne)
        have hh : y = f t' := by simpa [g, Function.update_of_ne (Ne.symm hne)] using heq
        exact hy'.2 (hh ▸ mem_image_of_mem f h')
      · have ht1 := (mem_insert.mp ht).resolve_left ht0
        by_cases ht0' : t' = z
        · subst t'
          have hh : f t = y := by simpa [g, Function.update_of_ne ht0] using heq
          exact (hy'.2 (hh ▸ mem_image_of_mem f ht1)).elim
        · exact hinj ht1 ((mem_insert.mp ht').resolve_left ht0') (by
            simpa [g, Function.update_of_ne ht0, Function.update_of_ne ht0'] using heq)

/-- Realize fourteen prescribed distinct mate labels as pages while avoiding
`s`. The fixed reserve has size at most 17; at most 13 more labels have been
chosen when the next representative is selected. -/
theorem book_of_mates {K : ℕ} (hK : 31 ≤ K) {r x s : V} (hrx : G.Adj r x) (hsx : s ≠ x)
    (S : Finset V) (hS : S ⊆ M G K r x ∪ M G K x r) (hs : s ∉ S) (hc : S.card = 14) :
    ∃ b : Book G r, b.hub = x ∧ s ∉ b.offRoot := by
  let R := insert r (insert x (insert s S))
  have hRc : R.card ≤ 17 := by
    have := card_insert_le r (insert x (insert s S)); have := card_insert_le x (insert s S)
    have := card_insert_le s S; dsimp [R]; omega
  let pool z := if z ∈ M G K r x then common G r z else common G x z
  have hzmem (z) (hz : z ∈ S) := mem_union.mp (hS hz)
  have hpool (z) (hz : z ∈ S) : K ≤ (pool z).card := by
    dsimp only [pool]; split_ifs with hm
    · exact ((mem_M G).mp hm).2.2
    · exact ((mem_M G).mp ((hzmem z hz).resolve_left hm)).2.2
  obtain ⟨f, hf, hinj⟩ := pick_representatives S R pool (fun z hz => by have := hpool z hz; omega)
  let path z := if z ∈ M G K r x then (f z, z) else (z, f z)
  have he (z) : ends (path z) = {z, f z} := by
    dsimp [path]; split_ifs <;> simp [ends, pair_comm]
  have hfree (z) (hz : z ∈ S) : f z ≠ r ∧ f z ≠ x ∧ f z ≠ s ∧ f z ∉ S := by
    simpa [R] using (hf z hz).2
  have hzx (z) (hz : z ∈ S) : z ≠ r ∧ z ≠ x := by
    rcases hzmem z hz with h | h
    · obtain ⟨ha, hb⟩ := (mem_M G).mp h
      exact ⟨hb.1.symm, ha.ne.symm⟩
    · obtain ⟨ha, hb⟩ := (mem_M G).mp h
      exact ⟨ha.ne.symm, hb.1.symm⟩
  have hpage (z) (hz : z ∈ S) : Page G r x (path z) := by
    have hno (t) (ht : z ≠ t) (ht' : f z ≠ t) : t ∉ ends (path z) := by
      rw [he]; simp [ht.symm, ht'.symm]
    have ho := And.intro (hno r (hzx z hz).1 (hfree z hz).1) (hno x (hzx z hz).2 (hfree z hz).2.1)
    have hp := (hf z hz).1
    by_cases hm : z ∈ M G K r x
    · obtain ⟨a,b⟩ : G.Adj r (f z) ∧ G.Adj z (f z) := by simpa only [pool, if_pos hm, mem_common] using hp
      have hz := ((mem_M G).mp hm).1
      exact ⟨by simpa only [path, if_pos hm] using a, by simpa only [path, if_pos hm] using b.symm,
        by simpa only [path, if_pos hm] using hz.symm, ho⟩
    · obtain ⟨a,b⟩ : G.Adj x (f z) ∧ G.Adj z (f z) := by simpa only [pool, if_neg hm, mem_common] using hp
      have h := ((mem_M G).mp ((hzmem z hz).resolve_left hm)).1
      exact ⟨by simpa only [path, if_neg hm] using h, by simpa only [path, if_neg hm] using b, by simpa only [path, if_neg hm] using a.symm, ho⟩
  have hd {z w : V} (hz : z ∈ S) (hw : w ∈ S) (hn : z ≠ w) : Disjoint (ends (path z)) (ends (path w)) := by
    rw [he, he, disjoint_left]
    intro t ht ht'
    rcases mem_insert.mp ht with rfl | ht <;> rcases mem_insert.mp ht' with h | h
    · exact hn h
    · exact (hfree w hw).2.2.2 (mem_singleton.mp h ▸ hz)
    · exact (hfree z hz).2.2.2 ((mem_singleton.mp ht) ▸ h.symm ▸ hw)
    · exact hn (hinj hz hw ((mem_singleton.mp ht).symm.trans (mem_singleton.mp h)))
  have hpathinj : Set.InjOn path ↑S := by
    intro z hz w hw heq
    by_contra hn
    have hm : z ∈ ends (path z) := by simp [he]
    exact disjoint_left.mp (hd hz hw hn) hm (heq ▸ hm)
  let b : Book G r := {
    hub := x, pages := S.image path, spine := hrx
    page := by rintro _ hp; obtain ⟨z,hz,rfl⟩ := mem_image.mp hp; exact hpage z hz
    apart := by
      rintro _ hp _ hq hn
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hp; obtain ⟨w,hw,rfl⟩ := mem_image.mp hq
      exact hd hz hw (fun h => hn (congrArg path h))
    card := (card_image_of_injOn hpathinj).trans hc }
  refine ⟨b, rfl, fun h => ?_⟩
  rcases mem_insert.mp h with h | h
  · exact hsx h
  · obtain ⟨p,hp,hsp⟩ := mem_biUnion.mp h
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hp
    rw [he] at hsp
    rcases mem_insert.mp hsp with rfl | hsp
    · exact hs hz
    · exact (hfree z hz).2.2.1 (mem_singleton.mp hsp).symm

private lemma not_large_with_mate {K : ℕ} (hk : 31 ≤ K) (hl : Locked G K) {r x s : V}
    (hrx : G.Adj r x) (hs : s ∈ M G K r x) (hc : 14 < (M G K r x ∪ M G K x r).card) : False := by
  let t := M G K r x ∪ M G K x r
  have hst : s ∈ t := mem_union_left _ hs
  have he : 14 ≤ (t.erase s).card := by rw [card_erase_of_mem hst]; dsimp [t]; omega
  obtain ⟨S,hS,hcard⟩ := exists_subset_card_eq he
  obtain ⟨b,_,hb⟩ := book_of_mates G hk hrx ((mem_M G).mp hs).1.ne.symm S
    (hS.trans (erase_subset ..)) (fun hs' => notMem_erase _ _ (hS hs')) hcard
  exact hb (hl r s ((mem_M G).mp hs).2 b)

/-- Union, not sum: before pruning the two mate sets may overlap. -/
theorem mates_union_le {K : ℕ} (hK : 31 ≤ K) (hl : Locked G K) {v x : V} (hvx : G.Adj v x) :
    (M G K v x ∪ M G K x v).card ≤ 14 := by
  by_contra! h
  obtain ⟨s,hs⟩ := card_pos.mp (Nat.zero_lt_of_lt h)
  rcases mem_union.mp hs with hs | hs
  · exact not_large_with_mate G hK hl hvx hs h
  · exact not_large_with_mate G hK hl hvx.symm hs (by rwa [union_comm])

/-- Close mates without imposing an incidence with a second vertex. -/
def closeSet (K : ℕ) (v : V) : Finset V := univ.filter (Close G K v)

@[simp] lemma mem_closeSet {K : ℕ} {v z : V} : z ∈ closeSet G K v ↔ Close G K v z := by
  simp [closeSet]

theorem closeMass_eq (K : ℕ) (v : V) :
    ∑ z ∈ closeSet G K v, codeg G v z = ∑ x ∈ G.neighborFinset v, (M G K v x).card := by
  have h1 (z : V) : common G v z = (G.neighborFinset v).filter (fun x => G.Adj x z) := by
    ext x; simp [G.adj_comm]
  have h2 (x : V) : M G K v x = (closeSet G K v).filter (G.Adj x) := by ext; simp [and_comm]
  simp only [codeg, h1, h2, card_filter]; rw [sum_comm]

theorem closeMass_le {K : ℕ} (hK : 31 ≤ K) (hl : Locked G K) (v : V) :
    ∑ z ∈ closeSet G K v, codeg G v z ≤ 14 * G.degree v := by
  rw [closeMass_eq]
  calc
    _ ≤ ∑ _ ∈ G.neighborFinset v, 14 := by
      apply sum_le_sum; intro x hx
      exact (card_le_card subset_union_left).trans (mates_union_le G hK hl ((G.mem_neighborFinset ..).mp hx))
    _ = _ := by simp [mul_comm]

theorem closeSet_cost {K : ℕ} (hK : 31 ≤ K) (hl : Locked G K) (v : V) :
    K * (closeSet G K v).card ≤ 14 * G.degree v := calc
  _ = ∑ _ ∈ closeSet G K v, K := by simp [mul_comm]
  _ ≤ ∑ z ∈ closeSet G K v, codeg G v z := sum_le_sum (fun _ hz => ((mem_closeSet G).mp hz).2)
  _ ≤ _ := closeMass_le G hK hl v

/-- Exactly the adjacent pairs close *before* deletion. -/
def closeEdges (K : ℕ) : SimpleGraph V where
  Adj v x := G.Adj v x ∧ Close G K v x
  symm.symm _ _ h := ⟨h.1.symm, (close_comm G).mp h.2⟩
  loopless.irrefl _ h := G.irrefl h.1

instance closeEdgesDecidableRel (K : ℕ) : DecidableRel (closeEdges G K).Adj :=
  fun _ _ => inferInstanceAs (Decidable (_ ∧ Close G K _ _))

def prune (K : ℕ) : SimpleGraph V := G \ closeEdges G K

instance pruneDecidableRel (K : ℕ) : DecidableRel (prune G K).Adj :=
  inferInstanceAs (DecidableRel (G \ closeEdges G K).Adj)

@[simp] lemma prune_adj {K : ℕ} {v x : V} : (prune G K).Adj v x ↔ G.Adj v x ∧ ¬ Close G K v x := by
  change (_ ∧ ¬ (_ ∧ _)) ↔ _; tauto

lemma prune_le (K : ℕ) : prune G K ≤ G := fun _ _ h => ((prune_adj G).mp h).1

lemma prune_locked {K : ℕ} (hl : Locked G K) : Locked (prune G K) K := hl.mono G (prune_le G K)

theorem prune_not_close {K : ℕ} {v x : V} (h : (prune G K).Adj v x) : ¬ Close (prune G K) K v x :=
  fun hc => ((prune_adj G).mp h).2 (hc.mono G (prune_le G K))

theorem mates_disjoint {K : ℕ} (hc : ∀ v x, G.Adj v x → ¬ Close G K v x) (v x : V) :
    Disjoint (M G K v x) (M G K x v) := by
  intro t ht ht' z hz
  exact (hc _ _ ((mem_M G).mp (ht' hz)).1 ((mem_M G).mp (ht hz)).2).elim

/-- In a graph with adjacent close pairs already deleted the raw union bound
becomes a sum bound. Positivity is unconditional (even off edges). -/
theorem capacity_pair_le {K : ℕ} (hK : 31 ≤ K) (hl : Locked G K)
    (hc : ∀ v x, G.Adj v x → ¬ Close G K v x) {v x : V} (h : G.Adj v x) :
    capacity G K v x + capacity G K x v ≤ 16 := by
  have h' := mates_union_le G hK hl h
  rw [card_union_of_disjoint (mates_disjoint G hc v x)] at h'
  unfold capacity; omega

theorem prune_capacity_le {K : ℕ} (hK : 31 ≤ K) (hl : Locked G K) {v x : V} (h : (prune G K).Adj v x) :
    capacity (prune G K) K v x + capacity (prune G K) K x v ≤ 16 :=
  capacity_pair_le _ hK (prune_locked G hl) (fun _ _ => prune_not_close G) h

lemma capacity_pos (K : ℕ) (v x : V) : 1 ≤ capacity G K v x := by unfold capacity; omega

/-- Actual number of *unordered* deleted edges, with no slack from orientation. -/
theorem prune_edge_loss (K : ℕ) : G.edgeFinset.card - (prune G K).edgeFinset.card = (closeEdges G K).edgeFinset.card := by
  have h : closeEdges G K ≤ G := fun _ _ h => h.1
  have hs := SimpleGraph.edgeFinset_mono h
  have he : (prune G K).edgeFinset = G.edgeFinset \ (closeEdges G K).edgeFinset := by
    ext ⟨⟨v,x⟩⟩; simp only [mem_sdiff, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]; rfl
  rw [he, card_sdiff_of_subset hs]
  have := card_le_card hs; omega

theorem prune_cost {K : ℕ} (hK : 31 ≤ K) (hl : Locked G K) :
    K * (G.edgeFinset.card - (prune G K).edgeFinset.card) ≤ 7 * ∑ v, G.degree v := by
  rw [prune_edge_loss]
  have h (v : V) : (closeEdges G K).degree v ≤ (closeSet G K v).card := by
    apply card_le_card
    intro x hx
    exact (mem_closeSet G).mpr (((closeEdges G K).mem_neighborFinset ..).mp hx).2
  have hs := sum_le_sum (s := (univ : Finset V)) (fun v _ =>
    (Nat.mul_le_mul_left K (h v)).trans (closeSet_cost G hK hl v))
  simp only [← mul_sum, SimpleGraph.sum_degrees_eq_twice_card_edges] at hs
  rw [G.sum_degrees_eq_twice_card_edges]
  nlinarith only [hs]

/-- Center first; the whole common neighborhood is tested, not just its size. -/
def Pass (K : ℕ) (v x w : V) : Prop :=
  ¬ Close G K x w ∧ ∀ z ∈ common G x w, z ≠ v → Close G K v z

theorem pass_subset {K : ℕ} {v x w : V} (hp : Pass G K v x w) :
    common G x w ⊆ insert v (M G K v x) := by
  intro z hz; by_cases h : z = v
  · exact mem_insert.mpr (.inl h)
  · exact mem_insert_of_mem ((mem_M G).mpr ⟨((mem_common G).mp hz).1, hp.2 z hz h⟩)

lemma root_notMem_M (K : ℕ) (v x : V) : v ∉ M G K v x := fun h => ((mem_M G).mp h).2.1 rfl

lemma card_insert_M (K : ℕ) (v x : V) : (insert v (M G K v x)).card = capacity G K v x := by
  rw [card_insert_of_notMem (root_notMem_M G K v x), capacity, add_comm]

theorem pass_codeg_le {K : ℕ} {v x w : V} (hp : Pass G K v x w) : codeg G x w ≤ capacity G K v x :=
  (card_le_card (pass_subset G hp)).trans_eq (card_insert_M G K v x)

theorem common_eq_of_pass_eq {K : ℕ} {v x w : V} (hp : Pass G K v x w) (he : codeg G x w = capacity G K v x) :
    common G x w = insert v (M G K v x) :=
  eq_of_subset_of_card_le (pass_subset G hp) (by rw [card_insert_M, ← he]; rfl)

/- From poor roots to blockers. -/

/-- Packing of `m` objects with pairwise disjoint footprints. No finiteness of
its record type is necessary. -/
def Packed {ι : Type*} (ok : ι → Prop) (foot : ι → Finset V) (m : ℕ) : Prop :=
  ∃ p : Finset ι, p.card = m ∧ (∀ i ∈ p, ok i) ∧ (p : Set ι).PairwiseDisjoint foot

omit [Fintype V] in
/-- Either there are `m+1` disjoint objects, or `m*c` vertices meet all objects.
We only require nonempty footprints of size at most `c` for admissible objects. -/
theorem packed_or_blocker {ι : Type*} (ok : ι → Prop) (foot : ι → Finset V) (m c : ℕ)
    (hn : ∀ i, ok i → (foot i).Nonempty) (hc : ∀ i, ok i → (foot i).card ≤ c) :
    Packed ok foot (m+1) ∨ ∃ A : Finset V, A.card ≤ m*c ∧ ∀ i, ok i → ¬ Disjoint (foot i) A := by
  classical
  by_cases h : ∃ A : Finset V, A.card ≤ m*c ∧ ∀ i, ok i → ¬ Disjoint (foot i) A
  · exact .inr h
  left
  have supply (A : Finset V) (hA : A.card ≤ m*c) : ∃ i, ok i ∧ Disjoint (foot i) A := by
    by_contra! h'; exact h ⟨A, hA, h'⟩
  suffices hrec : ∀ k ≤ m+1, Packed ok foot k from hrec _ le_rfl
  intro k
  induction k with
  | zero => intro _; exact ⟨∅, rfl, by simp, by simp⟩
  | succ k ih =>
    intro hkm
    obtain ⟨p,hp,hok,hd⟩ := ih (by omega)
    have hsize := card_biUnion_le_card_mul p foot c (fun i hi => hc i (hok i hi))
    rw [hp] at hsize
    obtain ⟨i,hi,hdis⟩ := supply _ (hsize.trans (Nat.mul_le_mul_right c (by omega)))
    obtain ⟨x,hx⟩ := hn i hi
    have hnip : i ∉ p := fun hip => disjoint_left.mp hdis hx (mem_biUnion.mpr ⟨i,hip,hx⟩)
    refine ⟨insert i p, by rw [card_insert_of_notMem hnip, hp], ?_, ?_⟩
    · intro j hj; rcases mem_insert.mp hj with rfl | hj
      · exact hi
      · exact hok _ hj
    · rw [coe_insert]; apply hd.insert_of_notMem hnip; intro j hj
      exact disjoint_left.mpr (fun _ hz hz' => disjoint_left.mp hdis hz (mem_biUnion.mpr ⟨j,hj,hz'⟩))

/-- At least 1815 distinct books disjoint off their common root (equivalently,
one can choose exactly 1815). This is recomputed in the graph being tested. -/
def Rich (r : V) : Prop := Packed (fun _ : Book G r => True) Book.offRoot 1815

omit [Fintype V] [DecidableRel G.Adj] in
/-- A poor root has a bounded set of labels meeting every book. -/
theorem poor_cover {r : V} (hp : ¬ Rich G r) :
    ∃ A : Finset V, A.card ≤ 1814 * 29 ∧ ∀ b : Book G r, ¬ Disjoint b.offRoot A := by
  rcases packed_or_blocker (fun _ : Book G r => True) Book.offRoot 1814 29
    (fun b _ => ⟨b.hub, mem_insert_self ..⟩) (fun b _ => b.card_offRoot_le) with h | ⟨A,hc,ha⟩
  · exact (hp h).elim
  · exact ⟨A,hc,fun b => ha b trivial⟩

omit [Fintype V] [DecidableRel G.Adj] in
/-- Except when the hub itself meets the book cover, 26 further interior labels
suffice to hit all alternate paths not already hit. -/
theorem page_blocker {r u : V} (hru : G.Adj r u) (A : Finset V)
    (hA : ∀ b : Book G r, ¬ Disjoint b.offRoot A) (hu : u ∉ A) :
    ∃ B : Finset V, B.card ≤ 26 ∧ ∀ p, Page G r u p → Disjoint (ends p) A → ¬ Disjoint (ends p) B := by
  rcases packed_or_blocker (fun p => Page G r u p ∧ Disjoint (ends p) A) ends 13 2
    (fun p _ => ⟨p.1, mem_insert_self ..⟩) (fun p _ => ends_card_le p) with h | ⟨B,hc,hb⟩
  · obtain ⟨P,hc,hp,hd⟩ := h
    let b : Book G r := ⟨u, P, hru, fun p h => (hp p h).1, hd, hc⟩
    exfalso; apply hA b
    apply disjoint_insert_left.mpr ⟨hu, ?_⟩
    apply disjoint_left.mpr; intro z hz
    obtain ⟨p,hp',hz'⟩ := mem_biUnion.mp hz
    exact disjoint_left.mp (hp p hp').2 hz'
  · exact ⟨B,hc,fun p h h' => hb p ⟨h,h'⟩⟩

/-- Abstract interface also usable when bounded blockers come from a different
packing theorem. `a` bounds exceptional incident hubs, `b` the number of
interior blockers on each remaining incident edge. -/
def HasBlockers (r : V) (a b : ℕ) : Prop :=
  ∃ A : Finset V, A.card ≤ a ∧ ∀ u, G.Adj r u → u ∉ A → ∃ B : Finset V,
    B.card ≤ b ∧ ∀ p, Page G r u p → p.1 ∈ B ∨ p.2 ∈ B

omit [Fintype V] [DecidableRel G.Adj] in
theorem poor_blockers {r : V} (hp : ¬ Rich G r) : HasBlockers G r (1814*29) (1814*29+26) := by
  obtain ⟨A,hAc,hA⟩ := poor_cover G hp
  refine ⟨A,hAc,?_⟩
  intro u hru hu; obtain ⟨B,hBc,hB⟩ := page_blocker G hru A hA hu
  refine ⟨A ∪ B, (card_union_le ..).trans (Nat.add_le_add hAc hBc), ?_⟩
  intro p hpage
  have hh : ¬ Disjoint (ends p) (A ∪ B) := by
    rw [disjoint_union_right]; exact fun h => (hB p hpage h.1) h.2
  obtain ⟨z,hz,hz'⟩ := not_disjoint_iff.mp hh
  rcases mem_insert.mp hz with rfl | hz
  · exact .inl hz'
  · exact .inr (mem_singleton.mp hz ▸ hz')

/- Counting oriented far-far squares. -/

/-- Ordered cyclically starting at `r`. Both diagonals are nondegenerate and
have codegree strictly below the threshold. -/
structure FarSquare (K : ℕ) (r u b c : V) : Prop where
  ru : G.Adj r u
  ub : G.Adj u b
  bc : G.Adj b c
  cr : G.Adj c r
  rb_ne : r ≠ b
  uc_ne : u ≠ c
  rb_lt : codeg G r b < K
  uc_lt : codeg G u c < K

lemma FarSquare.rot {K : ℕ} {r u b c : V} (h : FarSquare G K r u b c) : FarSquare G K u b c r :=
  ⟨h.ub,h.bc,h.cr,h.ru,h.uc_ne,h.rb_ne.symm,h.uc_lt, by rw [codeg_comm]; exact h.rb_lt⟩

lemma FarSquare.page {K : ℕ} {r u b c : V} (h : FarSquare G K r u b c) : Page G r u (c,b) :=
  ⟨h.cr.symm, h.bc.symm, h.ub.symm, by simp [ends, h.cr.symm.ne, h.rb_ne], by simp [ends, h.uc_ne, h.ub.ne]⟩

open scoped Classical in
/-- `b,c` in this order complete the fixed oriented edge `r,u` to a far square. -/
def farRow (K : ℕ) (r u : V) : Finset (V × V) := univ.filter fun p => FarSquare G K r u p.1 p.2

@[simp] lemma mem_farRow {K : ℕ} {r u b c : V} : (b,c) ∈ farRow G K r u ↔ FarSquare G K r u b c := by
  simp [farRow]

private def smallCommon (K : ℕ) (r b : V) : Finset V := if codeg G r b < K then common G r b else ∅

private lemma smallCommon_card (K : ℕ) (r b : V) : (smallCommon G K r b).card ≤ K := by
  unfold smallCommon; split_ifs with h
  · exact h.le
  · simp

private lemma FarSquare.mem_pools {K : ℕ} {r u b c : V} (h : FarSquare G K r u b c) :
    c ∈ smallCommon G K r b ∧ b ∈ smallCommon G K u c := by
  simp only [smallCommon, if_pos h.rb_lt, if_pos h.uc_lt, mem_common]
  exact ⟨⟨h.cr.symm,h.bc⟩,h.ub,h.bc.symm⟩

private def firstSlice (K : ℕ) (r : V) (B : Finset V) : Finset (V × V) :=
  B.biUnion fun b => (smallCommon G K r b).image (b, ·)

private def lastSlice (K : ℕ) (u : V) (B : Finset V) : Finset (V × V) :=
  B.biUnion fun c => (smallCommon G K u c).image (·, c)

private lemma firstSlice_card (K : ℕ) (r : V) (B : Finset V) : (firstSlice G K r B).card ≤ B.card*K :=
  card_biUnion_le_card_mul _ _ _ (fun a _ => card_image_le.trans (smallCommon_card G K r a))

private lemma lastSlice_card (K : ℕ) (u : V) (B : Finset V) : (lastSlice G K u B).card ≤ B.card*K :=
  card_biUnion_le_card_mul _ _ _ (fun a _ => card_image_le.trans (smallCommon_card G K u a))

private lemma mem_lastSlice {K : ℕ} {r u b c : V} (h : FarSquare G K r u b c) {B : Finset V} (hc : c ∈ B) :
    (b,c) ∈ lastSlice G K u B := mem_biUnion.mpr ⟨c,hc,mem_image_of_mem (·, c) (h.mem_pools G).2⟩

private lemma mem_firstSlice {K : ℕ} {r u b c : V} (h : FarSquare G K r u b c) {B : Finset V} (hb : b ∈ B) :
    (b,c) ∈ firstSlice G K r B := mem_biUnion.mpr ⟨b,hb,mem_image_of_mem (b, ·) (h.mem_pools G).1⟩

/-- For each interior blocker use at most `K` possibilities in each of the two
orientations; no degree multiplier is needed here. -/
theorem farRow_blocked (K : ℕ) (r u : V) (B : Finset V)
    (hB : ∀ p, Page G r u p → p.1 ∈ B ∨ p.2 ∈ B) : (farRow G K r u).card ≤ 2 * B.card * K := by
  have h : farRow G K r u ⊆ firstSlice G K r B ∪ lastSlice G K u B := by
    rintro ⟨b,c⟩ h
    have hs := (mem_farRow G).mp h
    rcases hB _ (hs.page G) with h | h
    · exact mem_union_right _ (mem_lastSlice G hs h)
    · exact mem_union_left _ (mem_firstSlice G hs h)
  calc
    _ ≤ _ := card_le_card h
    _ ≤ _ := card_union_le ..
    _ ≤ _ := Nat.add_le_add (firstSlice_card G K r B) (lastSlice_card G K u B)
    _ = _ := by ring

/-- An exceptional hub: first choose the neighbor of `r` and then use the far
diagonal. This costs `degree r * K`, **not** `Δ²*K`. -/
theorem farRow_crude (K : ℕ) (r u : V) : (farRow G K r u).card ≤ G.degree r * K := by
  apply (card_le_card (t := lastSlice G K u (G.neighborFinset r)) ?_).trans (lastSlice_card G K u _)
  rintro ⟨b,c⟩ h
  have hs := (mem_farRow G).mp h
  exact mem_lastSlice G hs ((G.mem_neighborFinset r c).mpr hs.cr.symm)

theorem farRows_of_blockers (K : ℕ) {r : V} {a b : ℕ} (h : HasBlockers G r a b) :
    ∑ u ∈ G.neighborFinset r, (farRow G K r u).card ≤ (a+2*b)*K*G.degree r := by
  obtain ⟨A,hA,hB⟩ := h
  have hrow (u) (hu : u ∈ G.neighborFinset r) : (farRow G K r u).card ≤
      2*b*K + if u ∈ A then G.degree r * K else 0 := by
    split_ifs with he
    · exact (farRow_crude G K r u).trans (Nat.le_add_left ..)
    · obtain ⟨B,hBc,hB⟩ := hB u ((G.mem_neighborFinset ..).mp hu) he
      simpa only [Nat.add_zero] using (farRow_blocked G K r u B hB).trans
        (Nat.mul_le_mul_right K (Nat.mul_le_mul_left 2 hBc))
  have hexc : ((G.neighborFinset r).filter (· ∈ A)).card ≤ a :=
    (card_le_card (fun _ hx => (mem_filter.mp hx).2 : (G.neighborFinset r).filter (· ∈ A) ⊆ A)).trans hA
  calc
    _ ≤ _ := sum_le_sum hrow
    _ = G.degree r*(2*b*K) + ((G.neighborFinset r).filter (· ∈ A)).card * (G.degree r*K) := by
      rw [sum_add_distrib, ← sum_filter]; simp
    _ ≤ G.degree r*(2*b*K) + a*(G.degree r*K) := Nat.add_le_add_left (Nat.mul_le_mul_right _ hexc) _
    _ = _ := by ring

open scoped Classical in
/-- All far squares whose **first** label is outside `U`. Orientations are
retained so a cyclic rotation, not an identification, later chooses this label. -/
def poorSquares (K : ℕ) (U : V → Prop) : Finset (V × V × V × V) :=
  univ.filter fun q => ¬ U q.1 ∧ FarSquare G K q.1 q.2.1 q.2.2.1 q.2.2.2

@[simp] lemma mem_poorSquares {K : ℕ} {U : V → Prop} {r u b c : V} :
    (r,u,b,c) ∈ poorSquares G K U ↔ ¬ U r ∧ FarSquare G K r u b c := by simp [poorSquares]

theorem poorSquares_card_le (K : ℕ) (U : V → Prop) {a b : ℕ} (hb : ∀ r, ¬ U r → HasBlockers G r a b) :
    (poorSquares G K U).card ≤ (a+2*b)*K*(∑ r, G.degree r) := by
  classical
  rw [poorSquares, card_filter, Fintype.sum_prod_type, mul_sum]
  apply sum_le_sum; intro r _
  by_cases hr : U r
  · simp [hr]
  · calc
      _ = ∑ u ∈ G.neighborFinset r, (farRow G K r u).card := by
        rw [Fintype.sum_prod_type, G.neighborFinset_eq_filter, sum_filter]
        simp only [farRow, card_filter, hr, not_false_eq_true, true_and]
        apply sum_congr rfl; intro u _
        by_cases he : G.Adj r u
        · rw [if_pos he]
        · have hf (p : V × V) : ¬ FarSquare G K r u p.1 p.2 := fun t => he t.ru
          simp [he,hf]
      _ ≤ _ := farRows_of_blockers G K (hb r hr)

open scoped Classical in
/-- Ordered wedges `(v,x,w)`: center `v`, first neighbor `x`, second neighbor
`w`; endpoints must differ. The test `P` uses the same argument order. -/
def wedgeSet (P : V → V → V → Prop) : Finset (V × V × V) :=
  univ.filter fun q => G.Adj q.1 q.2.1 ∧ G.Adj q.1 q.2.2 ∧ q.2.1 ≠ q.2.2 ∧ P q.1 q.2.1 q.2.2

@[simp] lemma mem_wedgeSet {P : V → V → V → Prop} {v x w : V} :
    (v,x,w) ∈ wedgeSet G P ↔ G.Adj v x ∧ G.Adj v w ∧ x ≠ w ∧ P v x w := by simp [wedgeSet]

open scoped Classical in
private lemma wedgeSet_card_univ (P : V → V → V → Prop) : (wedgeSet G P).card =
    ∑ v, ∑ x, ∑ w, if G.Adj v x ∧ G.Adj v w ∧ x ≠ w ∧ P v x w then 1 else 0 := by
  simp only [wedgeSet, card_filter, Fintype.sum_prod_type]

open scoped Classical in
theorem wedgeSet_card_by_center (P : V → V → V → Prop) : (wedgeSet G P).card =
    ∑ v, ∑ x ∈ G.neighborFinset v, ∑ w ∈ (G.neighborFinset v).erase x, if P v x w then 1 else 0 := by
  have he (v x : V) : (G.neighborFinset v).erase x = univ.filter (fun w => G.Adj v w ∧ x ≠ w) := by
    ext w; simp [ne_comm, and_comm]
  rw [wedgeSet_card_univ]
  simp only [he]
  simp only [G.neighborFinset_eq_filter, sum_filter]
  apply sum_congr rfl; intro v _; apply sum_congr rfl; intro x _
  by_cases hx : G.Adj v x
  · simp only [hx, true_and, if_true]; apply sum_congr rfl; intro w _; split_ifs <;> tauto
  · simp [hx]

open scoped Classical in
theorem wedgeSet_card_by_ends (P : V → V → V → Prop) : (wedgeSet G P).card =
    ∑ x, ∑ w ∈ univ.erase x, ((common G x w).filter (fun v => P v x w)).card := by
  have he (x : V) : univ.erase x = univ.filter (fun w => x ≠ w) := by ext w; simp [ne_comm]
  have hN (x w : V) : common G x w = univ.filter (fun v => G.Adj v x ∧ G.Adj v w) := by ext v; simp [G.adj_comm]
  rw [wedgeSet_card_univ, sum_comm]
  apply sum_congr rfl; intro x _
  rw [sum_comm, he, sum_filter]
  apply sum_congr rfl; intro w _
  by_cases hn : x = w
  · simp [hn]
  · rw [if_pos hn]
    simp only [hN, card_filter, sum_filter]
    apply sum_congr rfl; intro v _; split_ifs <;> tauto

/-- Close endpoint wedges incur only the locked close-codegree mass. -/
theorem closeWedges_le {K : ℕ} (hK : 31 ≤ K) (hl : Locked G K) :
    (wedgeSet G (fun _ x w => Close G K x w)).card ≤ 14*(∑ v, G.degree v) := by
  rw [wedgeSet_card_by_ends, mul_sum]
  apply sum_le_sum; intro x _
  apply le_trans _ (closeMass_le G hK hl x)
  have he : univ.erase x = univ.filter (fun w => x ≠ w) := by ext w; simp [ne_comm]
  simp only [he, closeSet, sum_filter]
  apply sum_le_sum; intro w _
  by_cases h : Close G K x w
  · simp [h, h.1, codeg]
  · simp [h]

open scoped Classical in
/-- Endpoint common neighbors restricted to a prescribed set of rich witnesses. -/
def richCommon (U : V → Prop) (x w : V) : Finset V := (common G x w).filter U

def RichWedge (U : V → Prop) (v x w : V) : Prop := U v ∧ 2 ≤ (richCommon G U x w).card

/-- Each *ordered* pair with at least two rich common neighbors contributes its
rich codegree, not its number of pairs of common neighbors. -/
def richWedgeMass (U : V → Prop) : ℕ :=
  ∑ x, ∑ w ∈ univ.erase x, if 2 ≤ (richCommon G U x w).card then (richCommon G U x w).card else 0

lemma richWedgeMass_eq (U : V → Prop) : (wedgeSet G (RichWedge G U)).card = richWedgeMass G U := by
  classical
  rw [wedgeSet_card_by_ends, richWedgeMass]; apply sum_congr rfl; intro x _; apply sum_congr rfl; intro w _
  by_cases h : 2 ≤ (richCommon G U x w).card
  · simp only [RichWedge, h, and_true, if_true]; rfl
  · simp [RichWedge, h]

/-- The two wedges centered on the *witness diagonal*. If the center is rich
and a second witness is rich we charge the wedge once to rich mass. Otherwise
one of these two vertices is poor; rotate by zero or two steps. No rotation at
an endpoint is necessary (even if that endpoint happens to be poor). -/
def witnessCorners (q : V × V × V × V) : Finset (V × V × V) :=
  {(q.1,q.2.1,q.2.2.2), (q.2.2.1,q.2.2.2,q.2.1)}

private lemma rich_of_two {K : ℕ} {U : V → Prop} {v x z w : V} (h : FarSquare G K v x z w)
    (hv : U v) (hz : U z) : RichWedge G U v x w := by
  classical
  have h1 : v ∈ richCommon G U x w := mem_filter.mpr ⟨(mem_common G).mpr ⟨h.ru.symm,h.cr⟩,hv⟩
  have h2 : z ∈ richCommon G U x w := mem_filter.mpr ⟨(mem_common G).mpr ⟨h.ub,h.bc.symm⟩,hz⟩
  exact ⟨hv, calc
    2 = ({v,z} : Finset V).card := by simp [h.rb_ne]
    _ ≤ _ := card_le_card (insert_subset h1 (singleton_subset_iff.mpr h2))⟩

/-- The charging decomposition is an inclusion of sets of ordered wedges. In
particular there is **no** factor counting squares with all-rich witnesses. -/
theorem failure_cover (K : ℕ) (U : V → Prop) :
    wedgeSet G (fun v x w => ¬ Pass G K v x w) ⊆
      (wedgeSet G (fun _ x w => Close G K x w) ∪ wedgeSet G (RichWedge G U)) ∪
        (poorSquares G K U).biUnion witnessCorners := by
  rintro ⟨v,x,w⟩ hm
  obtain ⟨hvx,hvw,hxw,hp⟩ := (mem_wedgeSet G).mp hm
  by_cases h : Close G K x w
  · exact mem_union_left _ (mem_union_left _ ((mem_wedgeSet G).mpr ⟨hvx,hvw,hxw,h⟩))
  have hnot : ¬ ∀ z ∈ common G x w, z ≠ v → Close G K v z := fun ht => hp ⟨h,ht⟩
  push Not at hnot
  obtain ⟨z,hz,hn,hz'⟩ := hnot
  obtain ⟨hxz,hwz⟩ := (mem_common G).mp hz
  have hs : FarSquare G K v x z w := ⟨hvx,hxz,hwz.symm,hvw.symm,hn.symm,hxw,
    lt_of_not_ge (fun hc => hz' ⟨hn.symm,hc⟩), lt_of_not_ge (fun hc => h ⟨hxw,hc⟩)⟩
  by_cases hv : U v
  · by_cases hu : U z
    · exact mem_union_left _ (mem_union_right _ ((mem_wedgeSet G).mpr ⟨hvx,hvw,hxw,rich_of_two G hs hv hu⟩))
    · exact mem_union_right _ (mem_biUnion.mpr ⟨(z,w,v,x), (mem_poorSquares G).mpr ⟨hu,(hs.rot G).rot G⟩,
        by simp [witnessCorners]⟩)
  · exact mem_union_right _ (mem_biUnion.mpr ⟨(v,x,z,w), (mem_poorSquares G).mpr ⟨hv,hs⟩, mem_insert_self ..⟩)

/-- The number of failures of the full structural test. -/
def failCount (K : ℕ) : ℕ := (wedgeSet G (fun v x w => ¬ Pass G K v x w)).card

/-- Quantitative wedge test for arbitrary rich/poor markers with supplied
blockers. This needs no assumption on the maximum degree. -/
theorem failCount_of_blockers {K : ℕ} (hK : 31 ≤ K) (hl : Locked G K) (U : V → Prop) {a b : ℕ}
    (hb : ∀ r, ¬ U r → HasBlockers G r a b) :
    failCount G K ≤ 14*(∑ v, G.degree v) + (2*(a+2*b))*K*(∑ v, G.degree v) + richWedgeMass G U := by
  let C := wedgeSet G (fun _ x w => Close G K x w)
  let R := wedgeSet G (RichWedge G U)
  let Q := poorSquares G K U
  let D := ∑ v, G.degree v
  have h1 : (Q.biUnion witnessCorners).card ≤ Q.card*2 := card_biUnion_le_card_mul _ _ _ (fun _ _ => card_le_two)
  have h2 : R.card = richWedgeMass G U := richWedgeMass_eq G U
  calc
    _ ≤ ((C ∪ R) ∪ Q.biUnion witnessCorners).card := card_le_card (failure_cover G K U)
    _ ≤ (C.card+R.card) + Q.card*2 := (card_union_le ..).trans (Nat.add_le_add (card_union_le ..) h1)
    _ ≤ (14*D + richWedgeMass G U) + ((a+2*b)*K*D)*2 := Nat.add_le_add
      (Nat.add_le_add (closeWedges_le G hK hl) h2.le) (Nat.mul_le_mul_right 2 (poorSquares_card_le G K U hb))
    _ = _ := by dsimp [D]; ring

/-- Finite form of the locked-host wedge bound, using actual 1815-book
richness, with all orientations included. `315740 = 2*(52606 + 2*52632)`.
For a cap `Δ`, the term proportional to `K` is at most `315740*n*K*Δ`. -/
theorem failCount_le {K : ℕ} (hK : 31 ≤ K) (hl : Locked G K) :
    failCount G K ≤ 14*(∑ v, G.degree v) + 315740*K*(∑ v, G.degree v) + richWedgeMass G (Rich G) :=
  failCount_of_blockers G hK hl (Rich G) (fun _ => poor_blockers G)

/-- In particular this bounds the weaker capacity test as well as failure of
closeness of an extra witness. `Pass` additionally rejects close endpoints. -/
theorem badWedgeCount_le {K : ℕ} (hK : 31 ≤ K) (hl : Locked G K) :
    (wedgeSet G (fun v x w => capacity G K v x < codeg G x w ∨
      ∃ z ∈ common G x w, z ≠ v ∧ ¬ Close G K v z)).card ≤
      14*(∑ v, G.degree v) + 315740*K*(∑ v, G.degree v) + richWedgeMass G (Rich G) := by
  apply le_trans _ (failCount_le G hK hl)
  apply card_le_card; rintro ⟨v,x,w⟩ hw
  obtain ⟨h1,h2,h3,h4⟩ := (mem_wedgeSet G).mp hw
  refine (mem_wedgeSet G).mpr ⟨h1,h2,h3,fun hpass => ?_⟩
  rcases h4 with hc | ⟨z,hz,hne,hn⟩
  · exact (not_lt_of_ge (pass_codeg_le G hpass)) hc
  · exact hn (hpass.2 z hz hne)

theorem failCount_le_of_degree_cap {K Δ : ℕ} (hK : 31 ≤ K) (hl : Locked G K) (hd : ∀ v, G.degree v ≤ Δ) :
    failCount G K ≤ 14*(∑ v, G.degree v) + 315740*(Fintype.card V)*K*Δ + richWedgeMass G (Rich G) := by
  apply (failCount_le G hK hl).trans
  have hsum : (∑ v, G.degree v) ≤ Fintype.card V * Δ := by simpa using sum_le_sum (s := univ) (fun v _ => hd v)
  have h := Nat.mul_le_mul_left (315740*K) hsum
  rw [show 315740*K*(Fintype.card V*Δ) = 315740*Fintype.card V*K*Δ by ring] at h
  omega

/- Attachment, isolation and monotonicity interfaces. No incidence-planting
or package-packing assertion is required in this module. -/

omit [Fintype V] [DecidableRel G.Adj] in
/-- Number the pages to obtain the `Fin 14` labels of an indexed template. -/
def Book.pageAt {r : V} (b : Book G r) : Fin 14 ≃ ↥b.pages :=
  (Fintype.equivFinOfCardEq (by simpa using b.card : Fintype.card ↥b.pages = 14)).symm

omit [Fintype V] [DecidableRel G.Adj] in
theorem Book.card_offRoot {r : V} (b : Book G r) : b.offRoot.card = 29 := by
  have hn : b.hub ∉ b.pages.biUnion ends := by
    intro h; obtain ⟨p,hp,h'⟩ := mem_biUnion.mp h; exact (b.page p hp).2.2.2.2 h'
  have he (p) (hp : p ∈ b.pages) : (ends p).card = 2 := by simp [ends, (b.page p hp).2.1.ne]
  rw [offRoot, card_insert_of_notMem hn, card_biUnion b.apart, sum_congr rfl he]; simp [b.card]

omit [Fintype V] [DecidableRel G.Adj] in
/-- A rich root can supply a fresh book against any reserve of at most 1814
labels, irrespective of whether the reserve contains the root. -/
theorem Rich.avoids {r : V} (h : Rich G r) (A : Finset V) (hA : A.card < 1815) :
    ∃ b : Book G r, Disjoint b.offRoot A := by
  obtain ⟨P,hP,_,hd⟩ := h
  by_contra! hh
  have hchoose (i : ↥P) := not_disjoint_iff.mp (hh i.val)
  choose f hf hfA using hchoose
  let g (i : ↥P) : ↥A := ⟨f i, hfA i⟩
  have hinj : Function.Injective g := by
    intro i j he
    apply Subtype.ext
    by_contra hn
    exact disjoint_left.mp (hd i.property j.property hn) (hf i) (show f i ∈ j.val.offRoot from
      (show f i = f j from congrArg Subtype.val he) ▸ hf j)
  have := Fintype.card_le_of_injective g hinj
  simp only [Fintype.card_coe, hP] at this; omega

/-- This is an adapter for a package packing whose lock gives an isolated
vertex in every original block. The block reserves both spine endpoints, all
page interiors **and** the protected mate. -/
structure Protected (K : ℕ) where
  root : V
  mate : V
  book : Book G root
  close : Close G K root mate
  avoids : mate ∉ book.offRoot

def Protected.block {K : ℕ} (p : Protected G K) : Finset V := insert p.root (insert p.mate p.book.offRoot)

lemma Protected.card_block {K : ℕ} (p : Protected G K) : (p.block G).card = 31 := by
  have hn : p.root ∉ insert p.mate p.book.offRoot := by simp [p.close.1, p.book.root_notMem]
  rw [block, card_insert_of_notMem hn, card_insert_of_notMem p.avoids, Book.card_offRoot]

lemma Protected.supported {K : ℕ} (p : Protected G K) (hK : 0 < K) {v : V} (hv : v ∈ p.block G) :
    ∃ w, G.Adj v w := by
  rcases mem_insert.mp hv with h | hm
  · exact h ▸ ⟨_, p.book.spine⟩
  rcases mem_insert.mp hm with h | hm
  · obtain ⟨w,hw⟩ := card_pos.mp (hK.trans_le p.close.2)
    exact h ▸ ⟨w,((mem_common G).mp hw).2⟩
  rcases mem_insert.mp hm with h | hm
  · exact h ▸ ⟨_,p.book.spine.symm⟩
  obtain ⟨q,hq,hq'⟩ := mem_biUnion.mp hm
  rcases mem_insert.mp hq' with h | h
  · exact h ▸ ⟨_, (p.book.page q hq).1.symm⟩
  · exact mem_singleton.mp h ▸ ⟨_,(p.book.page q hq).2.2.1⟩

def Protected.mono {H : SimpleGraph V} [DecidableRel H.Adj] {K : ℕ} (p : Protected H K) (hle : H ≤ G) : Protected G K :=
  ⟨p.root, p.mate, p.book.mono hle, p.close.mono G hle, p.avoids⟩

theorem locked_of_isolated_blocks {H : SimpleGraph V} [DecidableRel H.Adj] {K : ℕ}
    (hK : 0 < K) (hle : H ≤ G)
    (hi : ∀ p : Protected G K, ∃ v ∈ p.block G, ∀ w, ¬ H.Adj v w) : Locked H K := by
  intro r s hc b
  by_contra h
  let p : Protected H K := ⟨r,s,b,hc,h⟩
  obtain ⟨v,hv,hn⟩ := hi (p.mono G hle)
  obtain ⟨w,hw⟩ := p.supported H hK (v := v) hv
  exact hn w hw

omit [Fintype V] [DecidableRel G.Adj] in
private lemma Book.mono_injective {H : SimpleGraph V} {r : V} (hle : H ≤ G) :
    Function.Injective (fun b : Book H r => b.mono hle) := by
  rintro ⟨x,P,hx,hP,hd,hc⟩ ⟨y,Q,hy,hQ,hd',hc'⟩ he
  obtain rfl : x = y := congrArg Book.hub he
  obtain rfl : P = Q := congrArg Book.pages he
  rfl

omit [Fintype V] [DecidableRel G.Adj] in
theorem Rich.mono {H : SimpleGraph V} {r : V} (h : Rich H r) (hle : H ≤ G) : Rich G r := by
  obtain ⟨P,hP,_,hd⟩ := h
  classical
  refine ⟨P.image (fun b => b.mono hle), (card_image_of_injective P (Book.mono_injective G hle)).trans hP,
    fun _ _ => trivial, ?_⟩
  intro i hi j hj hn
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hi; obtain ⟨c,hc,rfl⟩ := mem_image.mp hj
  exact hd hb hc (fun h => hn (congrArg (fun t => Book.mono t hle) h))

/-- Monotonicity for both the graph and the chosen set of rich witnesses. -/
theorem richWedgeMass_mono {H : SimpleGraph V} [DecidableRel H.Adj] (hle : H ≤ G) {U U' : V → Prop}
    (hU : ∀ v, U v → U' v) : richWedgeMass H U ≤ richWedgeMass G U' := by
  classical
  rw [← richWedgeMass_eq, ← richWedgeMass_eq]
  apply card_le_card; rintro ⟨v,x,w⟩ hm
  obtain ⟨hvx,hvw,hn,hv,h2⟩ := (mem_wedgeSet H).mp hm
  refine (mem_wedgeSet G).mpr ⟨hle hvx, hle hvw, hn, hU v hv, h2.trans (card_le_card ?_)⟩
  intro z hz
  obtain ⟨hAdj,hz'⟩ := mem_filter.mp hz
  obtain ⟨h1,h2⟩ := (mem_common H).mp hAdj
  exact mem_filter.mpr ⟨(mem_common G).mpr ⟨hle h1,hle h2⟩,hU z hz'⟩

/-- After pruning, the wedge estimate can still use the *original* graph's
degree sum and rich-witness mass. -/
theorem prune_failCount_le {K : ℕ} (hK : 31 ≤ K) (hl : Locked G K) :
    failCount (prune G K) K ≤ 14*(∑ v, G.degree v) + 315740*K*(∑ v, G.degree v) + richWedgeMass G (Rich G) := by
  have hs : (∑ v, (prune G K).degree v) ≤ ∑ v, G.degree v :=
    sum_le_sum (fun _ _ => SimpleGraph.degree_le_of_le (prune_le G K))
  exact (failCount_le _ hK (prune_locked G hl)).trans (Nat.add_le_add (Nat.add_le_add
    (Nat.mul_le_mul_left 14 hs) (Nat.mul_le_mul_left _ hs))
    (richWedgeMass_mono G (prune_le G K) (fun _ h => h.mono G (prune_le G K))))

end E713.CapLock
