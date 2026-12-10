import FormalConjecturesUtil

/-!
# Pósa rotations with cycle localization

We use vertex sequences indexed by `0, …, n`. A rotation fixes the prefix ending
at its pivot and reverses the order of all the remaining vertices. The values of
a sequence outside `0, …, n` play no role.
-/

namespace Erdos184
open SimpleGraph

namespace PosaAux

variable {V : Type*} {G : SimpleGraph V} {n : ℕ} {p q : ℕ → V}

/-- An indexed simple path of `n` edges. -/
private structure PathSeq (G : SimpleGraph V) (n : ℕ) (p : ℕ → V) : Prop where
  inj : ∀ {i j}, i ≤ n → j ≤ n → p i = p j → i = j
  step : ∀ i < n, G.Adj (p i) (p (i + 1))

private lemma PathSeq.bound [Fintype V] (hp : PathSeq G n p) : n ≤ Fintype.card V := by
  have h := Fintype.card_le_of_injective (fun i : Fin (n + 1) => p i)
    (fun i j h => Fin.ext (hp.inj (by have := i.isLt; omega) (by have := j.isLt; omega) h))
  exact Nat.le_of_succ_le (by simpa using h)

private lemma exists_longest [Fintype V] (hne : G ≠ ⊥) :
    ∃ (n : ℕ) (p : ℕ → V), 0 < n ∧ PathSeq G n p ∧
      ∀ (m : ℕ) (q : ℕ → V), PathSeq G m q → m ≤ n := by
  classical
  obtain ⟨a, b, hab⟩ := ne_bot_iff_exists_adj.mp hne
  let L (m : ℕ) := ∃ q, PathSeq G m q
  have hone : L 1 := by
    let f (i : ℕ) := if i = 0 then a else b
    refine ⟨f, ⟨?_, ?_⟩⟩
    · intro i j hi hj heq
      interval_cases i <;> interval_cases j <;> simp_all [f, hab.ne, hab.ne.symm]
    · intro i hi
      have : i = 0 := by omega
      simpa [this, f] using hab
  have hb (m : ℕ) : L m → m ≤ Fintype.card V := fun ⟨_, h⟩ => h.bound
  let n := Nat.findGreatest L (Fintype.card V)
  obtain ⟨p, hp⟩ : L n := Nat.findGreatest_spec (hb 1 hone) hone
  exact ⟨n, p, Nat.le_findGreatest (hb 1 hone) hone, hp,
    fun m q hq => Nat.le_findGreatest (hb m ⟨q, hq⟩) (show L m from ⟨q, hq⟩)⟩

private def OnSeq (n : ℕ) (p : ℕ → V) (v : V) := ∃ i ≤ n, p i = v

/-- Any neighbor of the end of a longest path is already on the path. -/
private lemma neighbor_on_seq (hp : PathSeq G n p)
    (hmax : ∀ m q, PathSeq G m q → m ≤ n) {v : V} (ha : G.Adj (p n) v) :
    OnSeq n p v := by
  by_contra hn
  have hne (i : ℕ) (hi : i ≤ n) : p i ≠ v := fun h => hn ⟨i, hi, h⟩
  let q (i : ℕ) := if i ≤ n then p i else v
  have hq : PathSeq G (n + 1) q := by
    constructor
    · intro i j hi hj heq
      by_cases h₁ : i ≤ n <;> by_cases h₂ : j ≤ n
      · exact hp.inj h₁ h₂ (by simpa [q, h₁, h₂] using heq)
      · exact False.elim (hne _ h₁ (by simpa [q, h₁, h₂] using heq))
      · exact False.elim (hne _ h₂ (by simpa [q, h₁, h₂] using heq.symm))
      · omega
    · intro i hi
      by_cases h : i < n
      · simpa [q, h.le, Nat.succ_le_of_lt h] using hp.step i h
      · have : i = n := by omega
        simpa [q, this] using ha
  have := hmax (n + 1) q hq
  omega

/-- Position in the old path of the vertex at `i` after rotating at `k`. -/
private def flipIndex (n k i : ℕ) := if i ≤ k then i else n + k + 1 - i

private lemma flip_le {k i : ℕ} (hi : i ≤ n) : flipIndex n k i ≤ n := by
  unfold flipIndex; split <;> omega

private lemma flip_flip {k i : ℕ} (hi : i ≤ n) :
    flipIndex n k (flipIndex n k i) = i := by
  simp only [flipIndex]; split_ifs <;> omega

private lemma flip_last {k : ℕ} (hk : k < n) : flipIndex n k n = k + 1 := by
  simp [flipIndex, Nat.not_le.mpr hk]; omega

private def Near (i j : ℕ) := i + 1 = j ∨ j + 1 = i

/-- A rotation creates at most one new undirected consecutive pair. -/
private lemma flip_near {k i j : ℕ} (hi : i ≤ n) (hj : j ≤ n) (h : Near i j) :
    Near (flipIndex n k i) (flipIndex n k j) ∨
      (flipIndex n k i = k ∧ flipIndex n k j = n) ∨
      (flipIndex n k i = n ∧ flipIndex n k j = k) := by
  simp only [Near, flipIndex] at *; split_ifs <;> omega

private lemma PathSeq.adj_near (hp : PathSeq G n p) {i j : ℕ} (hi : i ≤ n) (hj : j ≤ n)
    (h : Near i j) : G.Adj (p i) (p j) := by
  rcases h with rfl | h
  · exact hp.step _ (by omega)
  · subst i; exact (hp.step _ (by omega)).symm

private def turn (n k : ℕ) (p : ℕ → V) := fun i => p (flipIndex n k i)

private lemma PathSeq.turn (hp : PathSeq G n p) {k : ℕ} (ha : G.Adj (p k) (p n)) :
    PathSeq G n (PosaAux.turn n k p) := by
  constructor
  · intro i j hi hj heq
    have h := hp.inj (flip_le hi) (flip_le hj) heq
    simpa only [flip_flip hi, flip_flip hj] using congrArg (flipIndex n k) h
  · intro i hi
    change G.Adj (p (flipIndex n k i)) (p (flipIndex n k (i + 1)))
    rcases flip_near (k := k) hi.le hi (Or.inl rfl) with h | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact hp.adj_near (flip_le hi.le) (flip_le hi) h
    · rwa [h₁, h₂]
    · simpa only [h₁, h₂] using ha.symm

/-- Paths obtained from `p` by any finite sequence of rotations fixing the start. -/
private inductive Reach (G : SimpleGraph V) (n : ℕ) (p : ℕ → V) : (ℕ → V) → Prop
  | base : Reach G n p p
  | rot {q : ℕ → V} (hq : Reach G n p q) (k : ℕ) (hk : k < n) (ha : G.Adj (q k) (q n)) :
      Reach G n p (turn n k q)

private lemma Reach.path (hr : Reach G n p q) (hp : PathSeq G n p) : PathSeq G n q := by
  induction hr with
  | base => exact hp
  | rot _ _ _ ha ih => exact ih.turn ha

private lemma Reach.onSeq (hr : Reach G n p q) {v : V} : OnSeq n q v ↔ OnSeq n p v := by
  induction hr with
  | base => rfl
  | @rot q hq k hk ha ih =>
    rw [← ih]
    constructor
    · rintro ⟨i, hi, heq⟩; exact ⟨flipIndex n k i, flip_le hi, heq⟩
    · rintro ⟨i, hi, heq⟩
      exact ⟨flipIndex n k i, flip_le hi, by simpa only [turn, flip_flip hi] using heq⟩

private def Endpoint (G : SimpleGraph V) (n : ℕ) (p : ℕ → V) (s : V) :=
  ∃ q, Reach G n p q ∧ q n = s

private lemma Reach.endpoint (hr : Reach G n p q) : Endpoint G n p (q n) := ⟨q, hr, rfl⟩

private lemma Reach.next_endpoint (hr : Reach G n p q) {k : ℕ} (hk : k < n)
    (ha : G.Adj (q k) (q n)) : Endpoint G n p (q (k + 1)) :=
  ⟨_, hr.rot k hk ha, by simp only [turn, flip_last hk]⟩

/-- If `y` is not an endpoint and originally has no endpoint next to it, it
still has no endpoint next to it on any reachable path. In particular, it cannot
be a pivot: its old successor would then be an endpoint. -/
private lemma Reach.avoids (hr : Reach G n p q) {y : V} (hy : ¬ Endpoint G n p y)
    (hbase : ∀ {i j}, i ≤ n → j ≤ n → Near i j → p i = y → ¬ Endpoint G n p (p j)) :
    ∀ {i j}, i ≤ n → j ≤ n → Near i j → q i = y → ¬ Endpoint G n p (q j) := by
  induction hr with
  | base => exact hbase
  | @rot q hq k hk ha ih =>
    have hpy : q k ≠ y := fun h => ih hk.le hk (Or.inl rfl) h (hq.next_endpoint hk ha)
    have hey : q n ≠ y := fun h => hy (h ▸ hq.endpoint)
    intro i j hi hj hij heq
    change q (flipIndex n k i) = y at heq
    change ¬ Endpoint G n p (q (flipIndex n k j))
    rcases flip_near (k := k) hi hj hij with h | ⟨h, _⟩ | ⟨h, _⟩
    · exact ih (flip_le hi) (flip_le hj) h heq
    · exact (hpy (h ▸ heq)).elim
    · exact (hey (h ▸ heq)).elim

private lemma external_has_near (hp : PathSeq G n p)
    (hmax : ∀ m q, PathSeq G m q → m ≤ n) {y : V} (hy : ¬ Endpoint G n p y)
    (hadj : ∃ s, Endpoint G n p s ∧ G.Adj s y) :
    ∃ i j, i ≤ n ∧ j ≤ n ∧ Near i j ∧ p i = y ∧ Endpoint G n p (p j) := by
  by_contra hmiss
  obtain ⟨_, ⟨q, hq, rfl⟩, ha⟩ := hadj
  obtain ⟨k, hk, hky⟩ := neighbor_on_seq (hq.path hp) hmax ha
  have hkn : k < n := lt_of_le_of_ne hk (fun h => ha.ne (h ▸ hky))
  have hbase : ∀ {i j}, i ≤ n → j ≤ n → Near i j → p i = y → ¬ Endpoint G n p (p j) :=
    fun {i j} hi hj hij heq hend => hmiss ⟨i, j, hi, hj, hij, heq, hend⟩
  exact hq.avoids hy hbase hk hkn (Or.inl rfl) hky
    (hq.next_endpoint hkn (by rw [hky]; exact ha.symm))

private noncomputable def ends [Fintype V] (G : SimpleGraph V) (n : ℕ) (p : ℕ → V) : Finset V := by
  classical
  exact Finset.univ.filter (Endpoint G n p)

@[simp] private lemma mem_ends [Fintype V] {s : V} : s ∈ ends G n p ↔ Endpoint G n p s := by
  classical
  simp [ends]

open scoped Classical in
private lemma neighborhood_bound [Fintype V] (hp : PathSeq G n p)
    (hmax : ∀ m q, PathSeq G m q → m ≤ n) :
    ((ends G n p).biUnion (G.neighborFinset ·) \ ends G n p).card ≤ 2 * (ends G n p).card := by
  classical
  let S := ends G n p
  let I := (Finset.range (n + 1)).filter fun i => p i ∈ S
  have hI {i : ℕ} : i ∈ I ↔ i ≤ n ∧ Endpoint G n p (p i) := by
    simp [I, S]
  have hcard : I.card ≤ S.card := Finset.card_le_card_of_injOn p
    (fun _ hi => mem_ends.mpr (hI.mp hi).2)
    (fun _ hi _ hj => hp.inj (hI.mp hi).1 (hI.mp hj).1)
  let A := I.image fun i => p (i - 1)
  let B := I.image fun i => p (i + 1)
  have hsub : S.biUnion (G.neighborFinset ·) \ S ⊆ A ∪ B := by
    intro y hy
    obtain ⟨hyN, hyS⟩ := Finset.mem_sdiff.mp hy
    obtain ⟨s, hs, ha⟩ := Finset.mem_biUnion.mp hyN
    obtain ⟨i, j, _, hj, hij, heq, hend⟩ := external_has_near hp hmax
      (fun h => hyS (mem_ends.mpr h)) ⟨s, mem_ends.mp hs, (G.mem_neighborFinset s y).mp ha⟩
    have hjI : j ∈ I := hI.mpr ⟨hj, hend⟩
    rcases hij with h | h
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr
        ⟨j, hjI, by rwa [show j - 1 = i by omega]⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨j, hjI, by rwa [h]⟩)
  calc
    (S.biUnion (G.neighborFinset ·) \ S).card ≤ (A ∪ B).card := Finset.card_le_card hsub
    _ ≤ A.card + B.card := Finset.card_union_le ..
    _ ≤ S.card + S.card := Nat.add_le_add
      (Finset.card_image_le.trans hcard) (Finset.card_image_le.trans hcard)
    _ = 2 * S.card := (two_mul _).symm

/-- A candidate for the first position on the original path adjacent to some
reachable endpoint. -/
private def Candidate (G : SimpleGraph V) (n : ℕ) (p : ℕ → V) (i : ℕ) :=
  i < n ∧ ∃ s, Endpoint G n p s ∧ G.Adj (p i) s

private lemma Reach.prefix_eq (hr : Reach G n p q) {x : ℕ}
    (hmin : ∀ k, Candidate G n p k → x ≤ k) : ∀ i ≤ x, q i = p i := by
  induction hr with
  | base => exact fun _ _ => rfl
  | @rot q hq k hk ha ih =>
    have hxk : x ≤ k := by
      by_contra! hkx
      have hc : Candidate G n p k := ⟨hk, q n, hq.endpoint, by rwa [← ih k hkx.le]⟩
      exact (Nat.not_le_of_lt hkx) (hmin k hc)
    intro i hi
    simpa only [turn, flipIndex, if_pos (hi.trans hxk)] using ih i hi

/-- Every reachable endpoint occurs strictly beyond the common prefix, on
*every* reachable path. -/
private lemma Reach.in_suffix (hq : Reach G n p q) (hp : PathSeq G n p) {x : ℕ} (hx : x < n)
    (hmin : ∀ k, Candidate G n p k → x ≤ k) {s : V} (hs : Endpoint G n p s) :
    ∃ j, x < j ∧ j ≤ n ∧ q j = s := by
  obtain ⟨r, hr, hrs⟩ := hs
  have hsr : OnSeq n r s := ⟨n, le_rfl, hrs⟩
  obtain ⟨j, hj, hjs⟩ := hq.onSeq.mpr (hr.onSeq.mp hsr)
  refine ⟨j, ?_, hj, hjs⟩
  by_contra! hjx
  have heq : r j = r n := calc
    r j = p j := hr.prefix_eq hmin j hjx
    _ = q j := (hq.prefix_eq hmin j hjx).symm
    _ = r n := hjs.trans hrs.symm
  have := (hr.path hp).inj hj le_rfl heq
  omega

/-- Convert a suffix with at least two edges and a closing edge to a walk cycle. -/
private lemma cycle_of_suffix (hq : PathSeq G n q) {x : ℕ} (hl : x + 2 ≤ n)
    (ha : G.Adj (q n) (q x)) :
    ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ ∀ j, x ≤ j → j ≤ n → q j ∈ c.toSubgraph.verts := by
  let a (i : Fin (n - x + 1)) := q (x + i.val)
  let l := List.ofFn a
  have hn : l ≠ [] := by simp [l]
  have hc : l.IsChain G.Adj := by
    apply List.isChain_ofFn.mpr
    intro i hi
    exact hq.step (x + i) (by omega)
  have hnd : l.Nodup := List.nodup_ofFn.mpr (by
    intro i j heq
    apply Fin.ext
    have dij := hq.inj (i := x + i.val) (j := x + j.val)
      (by have := i.isLt; omega) (by have := j.isLt; omega) heq
    omega)
  have hhead : l.head hn = q x := by simp [l, a]
  have hlast : l.getLast hn = q n := by
    change (List.ofFn a).getLast _ = q n
    rw [List.getLast_ofFn]
    change q (x + (n - x + 1 - 1)) = q n
    congr 1; omega
  have hclose : G.Adj (l.getLast hn) (l.head hn) := by rwa [hhead, hlast]
  let w := Walk.ofSupport l hn hc
  have hwp : w.IsPath := w.isPath_def.mpr (by simpa only [w, Walk.support_ofSupport] using hnd)
  let c := w.cons hclose
  refine ⟨_, c, Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨?_, ?_⟩, ?_⟩
  · change (w.cons hclose).tail.IsPath
    rw [Walk.tail_cons]
    exact (Walk.isPath_copy ..).mpr hwp
  · simp only [c, Walk.length_cons, w, Walk.length_ofSupport, l, List.length_ofFn]
    omega
  · intro j hxj hjn
    apply c.mem_verts_toSubgraph.mpr
    apply List.mem_cons_of_mem
    rw [show w.support = List.ofFn a from Walk.support_ofSupport ..]
    exact List.mem_ofFn.mpr ⟨⟨j - x, by omega⟩, by change q (x + (j - x)) = q j; congr 1; omega⟩

private lemma localization [Fintype V] (hn : 0 < n) (hp : PathSeq G n p) :
    (ends G n p).card = 1 ∨
      ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ (ends G n p : Set V) ⊆ c.toSubgraph.verts := by
  classical
  have he : Endpoint G n p (p n) := Reach.base.endpoint
  have hex : ∃ i, Candidate G n p i := by
    refine ⟨n - 1, by omega, p n, he, ?_⟩
    simpa only [show n - 1 + 1 = n by omega] using hp.step (n - 1) (by omega)
  let x := Nat.find hex
  have hmin (k : ℕ) : Candidate G n p k → x ≤ k := Nat.find_min' hex
  obtain ⟨hxn, s, ⟨q, hq, hqs⟩, hadj⟩ : Candidate G n p x := Nat.find_spec hex
  by_cases hl : x + 2 ≤ n
  · right
    obtain ⟨v, c, hc, hverts⟩ := cycle_of_suffix (hq.path hp) hl (by
      rw [hq.prefix_eq hmin x le_rfl, hqs]; exact hadj.symm)
    refine ⟨v, c, hc, fun z hz => ?_⟩
    obtain ⟨j, hxj, hjn, hjz⟩ := hq.in_suffix hp hxn hmin (mem_ends.mp hz)
    exact hjz ▸ hverts j hxj.le hjn
  · left
    apply Finset.card_eq_one.mpr
    refine ⟨q n, Finset.eq_singleton_iff_unique_mem.mpr ⟨mem_ends.mpr hq.endpoint, ?_⟩⟩
    intro z hz
    obtain ⟨j, hxj, hjn, hjz⟩ := hq.in_suffix hp hxn hmin (mem_ends.mp hz)
    simpa only [show j = n by omega] using hjz.symm

end PosaAux

open scoped Classical in
/-- Pósa's endpoint estimate, with all endpoints on a single cycle unless
there is just one endpoint. -/
theorem posa {V : Type*} [Fintype V] (G : SimpleGraph V) (hne : G ≠ ⊥) :
    ∃ S : Finset V, S.Nonempty ∧ (S.biUnion (G.neighborFinset ·) \ S).card ≤ 2 * S.card ∧
      (S.card = 1 ∨ ∃ (v : V) (p : G.Walk v v), p.IsCycle ∧ (S : Set V) ⊆ p.toSubgraph.verts) := by
  classical
  obtain ⟨n, p, hn, hp, hmax⟩ := PosaAux.exists_longest hne
  exact ⟨PosaAux.ends G n p, ⟨p n, PosaAux.mem_ends.mpr PosaAux.Reach.base.endpoint⟩,
    PosaAux.neighborhood_bound hp hmax, PosaAux.localization hn hp⟩

open scoped Classical in
/-- The reached endpoints all lie on nontrivial paths, hence have positive degree. -/
theorem posa_active {V : Type*} [Fintype V] (G : SimpleGraph V) (hne : G ≠ ⊥) :
    ∃ S : Finset V, S.Nonempty ∧ (∀ v ∈ S, 0 < G.degree v) ∧ (S.biUnion (G.neighborFinset ·) \ S).card ≤ 2 * S.card ∧
      (S.card = 1 ∨ ∃ (v : V) (p : G.Walk v v), p.IsCycle ∧ (S : Set V) ⊆ p.toSubgraph.verts) := by
  classical
  obtain ⟨n, p, hn, hp, hmax⟩ := PosaAux.exists_longest hne
  refine ⟨PosaAux.ends G n p, ⟨p n, PosaAux.mem_ends.mpr PosaAux.Reach.base.endpoint⟩,
    ?_, PosaAux.neighborhood_bound hp hmax, PosaAux.localization hn hp⟩
  intro v hv
  obtain ⟨q, hr, rfl⟩ := PosaAux.mem_ends.mp hv
  have h := (hr.path hp).step (n - 1) (by omega)
  rw [show n - 1 + 1 = n by omega] at h
  exact h.degree_pos_right

end Erdos184
