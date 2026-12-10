import Submission.EG.Interface

/-!
# Pósa rotations of a longest path

We index a path of length `n` by `0, ..., n`. Rotating at `k < n` reverses the
interval `k + 1, ..., n`; in particular the successor of the pivot becomes the new
last vertex. The indices beyond `n` in a vertex sequence have no significance.
-/

namespace Research184
open SimpleGraph
open scoped Classical

namespace Rotation
variable {V : Type*}

/-- Consecutive vertices up to index `n` satisfy `r`. -/
def ChainOn (r : V → V → Prop) (n : ℕ) (P : ℕ → V) : Prop :=
  ∀ i < n, r (P i) (P (i + 1))

/-- A vertex sequence represents a simple path on the indicated interval. -/
structure PathOn (G : SimpleGraph V) (n : ℕ) (P : ℕ → V) : Prop where
  chain : ChainOn G.Adj n P
  injOn : Set.InjOn P (Set.Iic n)

/-- Membership in the support of an indexed path. -/
def Occurs (n : ℕ) (P : ℕ → V) (x : V) : Prop := ∃ i ≤ n, P i = x

/-- No simple path in the graph has length greater than `n`. -/
def MaxLength (G : SimpleGraph V) (n : ℕ) : Prop := ∀ ⦃m Q⦄, PathOn G m Q → m ≤ n

variable {G : SimpleGraph V} {n : ℕ} {P Q : ℕ → V}

private theorem exists_longest [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    ∃ n P, PathOn G n P ∧ MaxLength G n := by
  classical
  let possible := fun m => ∃ P, PathOn G m P
  have hzero : possible 0 := by
    refine ⟨fun _ => Classical.choice ‹Nonempty V›, ⟨fun i hi => (Nat.not_lt_zero i hi).elim, ?_⟩⟩
    rintro i (hi : i ≤ 0) j (hj : j ≤ 0) _
    omega
  obtain ⟨P, hP⟩ := Nat.findGreatest_spec (P := possible) (Nat.zero_le (Fintype.card V)) hzero
  refine ⟨_, P, hP, ?_⟩
  intro m Q hQ
  have hinj : Function.Injective (fun i : Fin (m + 1) => Q i) := by
    intro i j h
    exact Fin.ext (hQ.injOn (Nat.le_of_lt_succ i.isLt) (Nat.le_of_lt_succ j.isLt) h)
  have hle : m + 1 ≤ Fintype.card V := by simpa using Fintype.card_le_of_injective _ hinj
  exact Nat.le_findGreatest (by omega) (show possible m from ⟨Q, hQ⟩)

/-- Every neighbor of the last vertex occurs on a path of maximum length. -/
theorem PathOn.occurs_of_adj (hQ : PathOn G n Q) (hm : MaxLength G n) {x : V}
    (he : G.Adj (Q n) x) : Occurs n Q x := by
  by_contra hx
  let T i := if i ≤ n then Q i else x
  have ht : PathOn G (n + 1) T := by
    constructor
    · intro i hi
      by_cases h : i < n
      · simpa [T, h.le, h] using hQ.chain i h
      · have : i = n := by omega
        subst i
        simpa [T] using he
    · rintro i (hi : i ≤ n + 1) j (hj : j ≤ n + 1) hij
      by_cases hi' : i ≤ n <;> by_cases hj' : j ≤ n
      · exact hQ.injOn hi' hj' (by simpa [T, hi', hj'] using hij)
      · exact (hx ⟨i, hi', by simpa [T, hi', hj'] using hij⟩).elim
      · exact (hx ⟨j, hj', by simpa [T, hi', hj'] using hij.symm⟩).elim
      · omega
  have := hm ht
  omega

/-- The permutation of the indices of the path for a rotation at `k`. -/
def revAfter (n k i : ℕ) : ℕ := if i ≤ k then i else n + k + 1 - i

private theorem revAfter_le {k i : ℕ} (hi : i ≤ n) : revAfter n k i ≤ n := by
  unfold revAfter
  split <;> omega

private theorem revAfter_twice {k i : ℕ} (hi : i ≤ n) :
    revAfter n k (revAfter n k i) = i := by
  by_cases h : i ≤ k
  · simp [revAfter, h]
  · have h' : ¬ n + k + 1 - i ≤ k := by omega
    simp only [revAfter, if_neg h, if_neg h']
    omega

private theorem revAfter_last {k : ℕ} (hk : k < n) : revAfter n k n = k + 1 := by
  simp only [revAfter, if_neg (Nat.not_le.mpr hk)]
  omega

/-- A symmetric chain condition survives a rotation provided the chord satisfies it. -/
private theorem chain_revAfter {r : V → V → Prop} (hs : Std.Symm r) {k : ℕ} (hk : k < n)
    (hq : ChainOn r n Q) (chord : r (Q k) (Q n)) : ChainOn r n (Q ∘ revAfter n k) := by
  intro i hi
  change r (Q (revAfter n k i)) (Q (revAfter n k (i + 1)))
  rcases lt_trichotomy i k with h | rfl | h
  · simpa [revAfter, h.le, h] using hq i hi
  · simpa [revAfter] using chord
  · have hj : n + k + 1 - (i + 1) < n := by omega
    have heq : n + k + 1 - (i + 1) + 1 = n + k + 1 - i := by omega
    simpa only [revAfter, if_neg (by omega : ¬ i ≤ k), if_neg (by omega : ¬ i + 1 ≤ k), heq]
      using hs.symm _ _ (hq _ hj)

private theorem PathOn.rotate (hQ : PathOn G n Q) {k : ℕ} (hk : k < n)
    (chord : G.Adj (Q k) (Q n)) : PathOn G n (Q ∘ revAfter n k) := by
  refine ⟨chain_revAfter G.symm hk hQ.chain chord, ?_⟩
  rintro i (hi : i ≤ n) j (hj : j ≤ n) heq
  have e : revAfter n k i = revAfter n k j := hQ.injOn (revAfter_le hi) (revAfter_le hj) heq
  simpa only [revAfter_twice hi, revAfter_twice hj] using congrArg (revAfter n k) e

/-- Closure of the initial sequence under rotations fixing its first vertex. -/
inductive Reach (G : SimpleGraph V) (n : ℕ) (P : ℕ → V) : (ℕ → V) → Prop
  | base : Reach G n P P
  | step {Q : ℕ → V} (prev : Reach G n P Q) (k : ℕ) (hk : k < n)
      (chord : G.Adj (Q k) (Q n)) : Reach G n P (Q ∘ revAfter n k)

theorem Reach.path (h : Reach G n P Q) (hP : PathOn G n P) : PathOn G n Q := by
  induction h with
  | base => exact hP
  | step _ _ hk chord ih => exact ih.rotate hk chord

/-- All rotations visit exactly the same vertices. -/
theorem Reach.occurs_iff (h : Reach G n P Q) (x : V) : Occurs n Q x ↔ Occurs n P x := by
  induction h with
  | base => rfl
  | step _ k _ _ ih =>
    refine Iff.trans ⟨?_, ?_⟩ ih
    · rintro ⟨i, hi, heq⟩
      exact ⟨revAfter n k i, revAfter_le hi, heq⟩
    · rintro ⟨i, hi, heq⟩
      exact ⟨revAfter n k i, revAfter_le hi, by
        simpa only [Function.comp_apply, revAfter_twice hi] using heq⟩

variable [Fintype V]

/-- The set of reachable last vertices. -/
noncomputable def ends (G : SimpleGraph V) (n : ℕ) (P : ℕ → V) : Finset V :=
  Finset.univ.filter fun x => ∃ Q, Reach G n P Q ∧ Q n = x

private theorem mem_ends {x : V} : x ∈ ends G n P ↔ ∃ Q, Reach G n P Q ∧ Q n = x := by
  simp [ends]

theorem Reach.end_mem (h : Reach G n P Q) : Q n ∈ ends G n P := mem_ends.mpr ⟨Q, h, rfl⟩

private theorem Reach.next_mem (h : Reach G n P Q) {k : ℕ} (hk : k < n)
    (chord : G.Adj (Q k) (Q n)) : Q (k + 1) ∈ ends G n P := by
  simpa only [Function.comp_apply, revAfter_last hk] using (h.step k hk chord).end_mem

/-- If no earlier original vertex sees a reachable end, the prefix through `i` is fixed. -/
theorem Reach.fixedPrefix (h : Reach G n P Q) {i : ℕ}
    (hmin : ∀ k < i, ∀ x ∈ ends G n P, ¬ G.Adj (P k) x) : ∀ j ≤ i, Q j = P j := by
  induction h with
  | base => exact fun _ _ => rfl
  | step prev k _ chord ih =>
    have hik : i ≤ k := by
      by_contra! hki
      exact hmin k hki _ prev.end_mem ((ih k hki.le) ▸ chord)
    intro j hj
    simpa only [Function.comp_apply, revAfter, if_pos (hj.trans hik)] using ih j hj

/-- Along an edge satisfying this relation, every endpoint in `S` has its neighbor in `B`. -/
def Guard (S B : Finset V) (x y : V) : Prop := (x ∈ S → y ∈ B) ∧ (y ∈ S → x ∈ B)

/-- The original-neighbor invariant. A newly created edge joins the pivot to the old
end. The pivot already lies in `B`: it was next to the successor, which is the new end. -/
theorem Reach.guard (h : Reach G n P Q) {B : Finset V} (hSB : ends G n P ⊆ B)
    (hbase : ChainOn (Guard (ends G n P) B) n P) : ChainOn (Guard (ends G n P) B) n Q := by
  induction h with
  | base => exact hbase
  | step prev k hk chord ih =>
    apply chain_revAfter ⟨fun _ _ hg => ⟨hg.2, hg.1⟩⟩ hk ih
    exact ⟨fun _ => hSB prev.end_mem, fun _ => (ih k hk).2 (prev.next_mem hk chord)⟩

/-- Any set containing the ends and all their original path-neighbors contains the
whole closed graph neighborhood of the ends. Indeed, rotate at a neighbor of an
end and apply the invariant to the old pivot-successor edge. -/
theorem closedNeighborhood_subset (hP : PathOn G n P) (hm : MaxLength G n) {B : Finset V}
    (hSB : ends G n P ⊆ B) (hbase : ChainOn (Guard (ends G n P) B) n P) :
    ends G n P ∪ (ends G n P).biUnion (G.neighborFinset ·) ⊆ B := by
  intro x hx
  rcases Finset.mem_union.mp hx with hx | hx
  · exact hSB hx
  obtain ⟨y, hy, hxy⟩ := Finset.mem_biUnion.mp hx
  obtain ⟨Q, hQ, rfl⟩ := mem_ends.mp hy
  have he := (G.mem_neighborFinset _ _).mp hxy
  obtain ⟨k, hkn, rfl⟩ := (hQ.path hP).occurs_of_adj hm he
  have hk : k < n := lt_of_le_of_ne hkn (fun e => he.ne (congrArg Q e.symm))
  exact (hQ.guard hSB hbase k hk).2 (hQ.next_mem hk he.symm)

/-- Cover by the ends and their two neighbor images in the original ordering. -/
theorem closedNeighborhood_bound (hP : PathOn G n P) (hm : MaxLength G n) :
    let S := ends G n P
    (S ∪ S.biUnion (G.neighborFinset ·)).card ≤ 3 * S.card := by
  classical
  let S := ends G n P
  let loc := Function.invFunOn P (Set.Iic n)
  have hloc {j : ℕ} (hj : j ≤ n) : loc (P j) = j := hP.injOn.leftInvOn_invFunOn hj
  let prev x := P (loc x - 1)
  let next x := P (min (loc x + 1) n)
  let B := S ∪ (S.image prev ∪ S.image next)
  have hSB : S ⊆ B := Finset.subset_union_left
  have hbase : ChainOn (Guard S B) n P := by
    intro j hj
    constructor
    · intro h
      refine Finset.mem_union_right _ (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨P j, h, ?_⟩))
      simp [next, hloc hj.le, min_eq_left (Nat.succ_le_of_lt hj)]
    · intro h
      refine Finset.mem_union_right _ (Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨P (j + 1), h, ?_⟩))
      simp [prev, hloc (Nat.succ_le_of_lt hj)]
  calc
    (S ∪ S.biUnion (G.neighborFinset ·)).card ≤ B.card :=
      Finset.card_le_card (closedNeighborhood_subset hP hm hSB hbase)
    _ ≤ S.card + (S.image prev ∪ S.image next).card := Finset.card_union_le _ _
    _ ≤ S.card + ((S.image prev).card + (S.image next).card) :=
      Nat.add_le_add_left (Finset.card_union_le _ _) _
    _ ≤ S.card + (S.card + S.card) :=
      Nat.add_le_add_left (Nat.add_le_add Finset.card_image_le Finset.card_image_le) _
    _ = 3 * S.card := by omega

omit [Fintype V] in
/-- Close a simple suffix of length at least two using the edge back to its start. -/
private theorem PathOn.close_suffix (hQ : PathOn G n Q) {i : ℕ} (hi : i + 2 ≤ n)
    (chord : G.Adj (Q i) (Q n)) :
    ∃ p : G.Walk (Q n) (Q n), p.IsCycle ∧ ∀ j, i ≤ j → j ≤ n → Q j ∈ p.support := by
  let f : Fin (n - i + 1) → V := fun t => Q (i + t.val)
  let l := List.ofFn f
  have hne : l ≠ [] := by simp [l]
  have hchain : l.IsChain G.Adj := by
    apply List.isChain_ofFn.mpr
    intro j hj
    exact hQ.chain (i + j) (by omega)
  have hhead : l.head hne = Q i := by simp [l, f]
  have hlast : l.getLast hne = Q n := by
    simp only [l, List.getLast_ofFn, f]
    exact congrArg Q (by omega)
  let w := (Walk.ofSupport l hne hchain).copy hhead hlast
  have hsupp : w.support = l := by simp [w, Walk.support_ofSupport]
  have hlen : w.length = n - i := by simp [w, Walk.length_ofSupport, l]
  have hpath : w.IsPath := by
    apply Walk.IsPath.mk'
    rw [hsupp]
    apply List.nodup_ofFn.mpr
    rintro ⟨a, ha⟩ ⟨b, hb⟩ hab
    have heq : i + a = i + b := hQ.injOn (show i + a ≤ n by omega) (show i + b ≤ n by omega) hab
    exact Fin.ext (Nat.add_left_cancel heq)
  refine ⟨Walk.cons chord.symm w, Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨?_, ?_⟩, ?_⟩
  · rw [Walk.tail_cons]
    exact (Walk.isPath_copy w _ _).mpr hpath
  · rw [Walk.length_cons, hlen]
    omega
  · intro j hij hjn
    apply List.mem_cons_of_mem
    rw [hsupp]
    refine List.mem_ofFn.mpr ⟨⟨j - i, by omega⟩, ?_⟩
    exact congrArg Q (Nat.add_sub_of_le hij)

/-- Degree at least two gives a neighbor of the original end strictly before the penultimate
vertex: choose a neighbor different from that vertex and use maximality. -/
private theorem exists_early_neighbor (hP : PathOn G n P) (hm : MaxLength G n)
    (hd : 2 ≤ G.degree (P n)) : ∃ k, k + 2 ≤ n ∧ G.Adj (P k) (P n) := by
  have hdeg : 1 < (G.neighborFinset (P n)).card := by
    rw [G.card_neighborFinset_eq_degree]
    omega
  obtain ⟨y, hy, hne⟩ := Finset.exists_mem_ne hdeg (P (n - 1))
  have he := (G.mem_neighborFinset _ _).mp hy
  obtain ⟨k, hkn, rfl⟩ := hP.occurs_of_adj hm he
  have hk : k ≠ n := fun e => he.ne (congrArg P e.symm)
  have hk' : k ≠ n - 1 := fun e => hne (congrArg P e)
  exact ⟨k, by omega, he.symm⟩

/-- A cycle containing every reachable end, made by closing a suffix at the earliest
original vertex adjacent to any reachable end. -/
theorem ends_on_cycle (hP : PathOn G n P) (hm : MaxLength G n) (hd : 2 ≤ G.degree (P n)) :
    ∃ (v : V) (p : G.Walk v v), p.IsCycle ∧ ends G n P ⊆ p.support.toFinset := by
  classical
  let sees (k : ℕ) := ∃ x ∈ ends G n P, G.Adj (P k) x
  have hbase : Reach G n P P := .base
  obtain ⟨k, hk, hneighbor⟩ := exists_early_neighbor hP hm hd
  have hsees : sees k := ⟨P n, hbase.end_mem, hneighbor⟩
  have hex : ∃ j, sees j := ⟨k, hsees⟩
  let i := Nat.find hex
  have hin : i + 2 ≤ n := by
    have : i ≤ k := Nat.find_min' hex hsees
    omega
  have hmin : ∀ j < i, ∀ x ∈ ends G n P, ¬ G.Adj (P j) x :=
    fun j hji x hx he => Nat.find_min hex hji ⟨x, hx, he⟩
  obtain ⟨x, hx, hchord⟩ : sees i := Nat.find_spec hex
  obtain ⟨Q, hQ, rfl⟩ := mem_ends.mp hx
  have hc : G.Adj (Q i) (Q n) := by rwa [hQ.fixedPrefix hmin i le_rfl]
  obtain ⟨c, hcyc, hmem⟩ := (hQ.path hP).close_suffix hin hc
  refine ⟨Q n, c, hcyc, ?_⟩
  intro y hy
  obtain ⟨R, hR, rfl⟩ := mem_ends.mp hy
  obtain ⟨j, hjn, hjeq⟩ : Occurs n Q (R n) :=
    (hQ.occurs_iff _).mpr ((hR.occurs_iff _).mp ⟨n, le_rfl, rfl⟩)
  have hij : i ≤ j := by
    by_contra! hji
    have hsame : R j = R n := calc
      R j = P j := hR.fixedPrefix hmin j hji.le
      _ = Q j := (hQ.fixedPrefix hmin j hji.le).symm
      _ = R n := hjeq
    have : j = n := (hR.path hP).injOn hjn (le_refl n) hsame
    omega
  exact List.mem_toFinset.mpr (hjeq ▸ hmem j hij hjn)

end Rotation

/-- Pósa's rotation observation: reachable ends of a longest path lie on one cycle,
and their closed neighborhood has size at most three times their number. -/
theorem rotation_set {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V)
    (hd : ∀ v, 2 ≤ G.degree v) :
    ∃ (S : Finset V) (v : V) (p : G.Walk v v), S.Nonempty ∧ p.IsCycle ∧
      S ⊆ p.support.toFinset ∧ (S ∪ S.biUnion (G.neighborFinset ·)).card ≤ 3 * S.card := by
  obtain ⟨n, P, hP, hm⟩ := Rotation.exists_longest G
  have hbase : Rotation.Reach G n P P := .base
  obtain ⟨v, p, hp, hS⟩ := Rotation.ends_on_cycle hP hm (hd _)
  exact ⟨Rotation.ends G n P, v, p, ⟨P n, hbase.end_mem⟩, hp, hS,
    Rotation.closedNeighborhood_bound hP hm⟩

end Research184
