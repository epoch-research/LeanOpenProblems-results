import Submission.PathCounting

/-!
# Extracting a levelled tree from many paths

The loss threshold is `ell * (W - 1) * D ^ (ell - 1)`.  The proof first marks
vertices rich at each remaining depth: a rich vertex has at least `W` rich
neighbors at the next level.  A non-rich starting vertex supports at most the
threshold number of walks ending in the prescribed set and avoiding the
forbidden set.  Greedy embedding then uses the fact that fewer than `W` vertices
have been used.

The tree is specified by a finite vertex type, a root, a parent map, and a depth
function.  This accommodates arbitrary padded stars and brooms, not just regular
trees.  Only vertices at depth `ell` are required to map into the prescribed set;
thus a tree all of whose leaves have that depth has all its leaves in that set.

Main interfaces:

* `LevelledTree.embedding_of_many_paths`: an arbitrary finite parent/depth tree
  and an explicit finite path family already avoiding `S`;
* `LevelledTree.embedding_of_path_count`: count all paths from `u` to `Y`;
* `TreeNode.embedding_of_many_paths` and `TreeNode.embedding_of_path_count`:
  concrete full `B`-ary trees, with all child edges explicit;
* the `of_maxDegree_le` variants accept `G.maxDegree ≤ D` directly.

`TreeNode.card` identifies the full-tree size as the sum of `B ^ d` over all
levels `0 ≤ d ≤ ell`.  The results also cover zero depth and zero degree.
-/

namespace Erdos571Proof

open scoped BigOperators

/-- A rooted tree of height at most `ell`, specified without an ambient graph.
The parent of the root is immaterial.  The depth identity forces every other
vertex to have a parent one level nearer the unique root. -/
structure LevelledTree (T : Type*) (ell : ℕ) where
  root : T
  parent : T → T
  depth : T → ℕ
  depth_root : depth root = 0
  depth_le : ∀ x, depth x ≤ ell
  depth_parent : ∀ x, x ≠ root → depth (parent x) + 1 = depth x

namespace LevelledTree

variable {V : Type*} {G : SimpleGraph V}

/-- Richness is indexed by the remaining depth.  Keeping full prefix histories
is unnecessary here: the final greedy embedding enforces global injectivity. -/
def Rich (G : SimpleGraph V) (W : ℕ) (Y : Set V) (S : Finset V) : ℕ → V → Prop
  | 0, v => v ∉ S ∧ v ∈ Y
  | n + 1, v => v ∉ S ∧ W ≤ Nat.card {w : G.neighborSet v // Rich G W Y S n w.val}

/-- Walks counted in the richness argument include their endpoints in the
forbidden-set avoidance condition. -/
def AllowedWalk (G : SimpleGraph V) (Y : Set V) (S : Finset V) (n : ℕ) (u : V) :=
  {p : WalkSeq G n // p.initial = u ∧ p.terminal ∈ Y ∧ ∀ i, p i ∉ S}

instance [Finite V] (Y : Set V) (S : Finset V) (n : ℕ) (u : V) :
    Finite (AllowedWalk G Y S n u) := by
  unfold AllowedWalk
  infer_instance

@[simp] theorem rich_zero (W : ℕ) (Y : Set V) (S : Finset V) (v : V) :
    Rich G W Y S 0 v ↔ v ∉ S ∧ v ∈ Y := Iff.rfl

@[simp] theorem rich_succ (W : ℕ) (Y : Set V) (S : Finset V) (n : ℕ) (v : V) :
    Rich G W Y S (n + 1) v ↔
      v ∉ S ∧ W ≤ Nat.card {w : G.neighborSet v // Rich G W Y S n w.val} := Iff.rfl

theorem Rich.not_mem {W n : ℕ} {Y : Set V} {S : Finset V} {v : V}
    (h : Rich G W Y S n v) : v ∉ S := by
  cases n <;> exact h.1

variable [Fintype V] [DecidableRel G.Adj]

/-- The unrestricted fixed-start walk bound also bounds every allowed family. -/
theorem allowedWalk_card_le (D : ℕ) (hD : ∀ v, G.degree v ≤ D)
    (Y : Set V) (S : Finset V) (n : ℕ) (u : V) :
    Nat.card (AllowedWalk G Y S n u) ≤ D ^ n := by
  let f : AllowedWalk G Y S n u → {p : WalkSeq G n // p.initial = u} :=
    fun p => ⟨p.val, p.property.1⟩
  exact (Nat.card_le_card_of_injective f (fun p q h =>
    Subtype.ext (congrArg (fun r : {p : WalkSeq G n // p.initial = u} => r.val) h))).trans
      (WalkSeq.card_from_le D hD n u)

private theorem loss_step (W D n : ℕ) :
    (W - 1) * D ^ n + D * (n * (W - 1) * D ^ (n - 1)) =
      (n + 1) * (W - 1) * D ^ n := by
  cases n with
  | zero => simp
  | succ n => simp only [Nat.add_sub_cancel, pow_succ]; ring

/-- The quantitative cleaning bound.  It is valid even at depth zero and with
`D = 0`; no division or positivity of the degree bound is used. -/
theorem allowedWalk_card_le_of_not_rich (D W : ℕ) (hD : ∀ v, G.degree v ≤ D)
    (Y : Set V) (S : Finset V) (n : ℕ) (u : V) (hu : ¬ Rich G W Y S n u) :
    Nat.card (AllowedWalk G Y S n u) ≤ n * (W - 1) * D ^ (n - 1) := by
  classical
  induction n generalizing u with
  | zero =>
    have : IsEmpty (AllowedWalk G Y S 0 u) := ⟨by
      intro p
      apply hu
      constructor
      · simpa only [← p.property.1, WalkSeq.initial_eq] using p.property.2.2 0
      · simpa only [← p.property.1, WalkSeq.initial_eq, WalkSeq.terminal_eq,
          Fin.last_zero] using p.property.2.1⟩
    simp
  | succ n ih =>
    by_cases huS : u ∈ S
    · have : IsEmpty (AllowedWalk G Y S (n + 1) u) := ⟨by
        intro p
        apply p.property.2.2 0
        simpa only [← WalkSeq.initial_eq, p.property.1] using huS⟩
      simp
    have hsmall : Nat.card {w : G.neighborSet u // Rich G W Y S n w.val} ≤ W - 1 := by
      have hn : ¬ W ≤ Nat.card {w : G.neighborSet u // Rich G W Y S n w.val} :=
        fun h => hu ⟨huS, h⟩
      omega
    let f : AllowedWalk G Y S (n + 1) u →
        Σ w : G.neighborSet u, AllowedWalk G Y S n w.val := fun p =>
      ⟨⟨p.val.tail.initial, by
          change G.Adj u (p.val (Fin.succ 0))
          have hp : G.Adj p.val.initial (p.val (Fin.succ 0)) := p.val.adj 0
          simpa only [p.property.1] using hp⟩,
        ⟨p.val.tail, rfl, p.property.2.1, fun i => p.property.2.2 i.succ⟩⟩
    have hf : Function.Injective f := by
      intro p q hpq
      have ht := congrArg (fun z : Σ w : G.neighborSet u,
          AllowedWalk G Y S n w.val => z.2.val) hpq
      apply Subtype.ext
      ext i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact p.property.1.trans q.property.1.symm
      · exact congrArg (fun r : WalkSeq G n => r j) ht
    have hsum : (∑ w : G.neighborSet u, if Rich G W Y S n w.val then D ^ n else 0) =
        Nat.card {w : G.neighborSet u // Rich G W Y S n w.val} * D ^ n := by
      rw [← Finset.sum_filter]
      simp [Nat.card_eq_fintype_card, Fintype.card_subtype]
    calc
      Nat.card (AllowedWalk G Y S (n + 1) u) ≤
          Nat.card (Σ w : G.neighborSet u, AllowedWalk G Y S n w.val) :=
        Nat.card_le_card_of_injective f hf
      _ = ∑ w : G.neighborSet u, Nat.card (AllowedWalk G Y S n w.val) := Nat.card_sigma
      _ ≤ ∑ w : G.neighborSet u,
          ((if Rich G W Y S n w.val then D ^ n else 0) +
            n * (W - 1) * D ^ (n - 1)) := by
        apply Finset.sum_le_sum
        intro w _
        by_cases hw : Rich G W Y S n w.val
        · simp only [if_pos hw]
          exact (allowedWalk_card_le D hD Y S n w.val).trans (Nat.le_add_right _ _)
        · simpa only [if_neg hw, zero_add] using ih w.val hw
      _ = Nat.card {w : G.neighborSet u // Rich G W Y S n w.val} * D ^ n +
          G.degree u * (n * (W - 1) * D ^ (n - 1)) := by
        rw [Finset.sum_add_distrib, hsum]
        simp [G.card_neighborSet_eq_degree]
      _ ≤ (W - 1) * D ^ n + D * (n * (W - 1) * D ^ (n - 1)) :=
        Nat.add_le_add (Nat.mul_le_mul_right _ hsmall) (Nat.mul_le_mul_right _ (hD u))
      _ = (n + 1) * (W - 1) * D ^ ((n + 1) - 1) := by
        simpa only [Nat.add_sub_cancel] using loss_step W D n

/-- A finite family of paths exceeding the loss bound makes its starting vertex
rich.  In particular, the original path family may already avoid a forbidden set. -/
theorem rich_of_many_paths (D W : ℕ) (hD : ∀ v, G.degree v ≤ D)
    (Y : Set V) (S : Finset V) (ell : ℕ) (u : V) (A : Finset (Path G ell))
    (hstart : ∀ p ∈ A, p.initial = u) (hend : ∀ p ∈ A, p.terminal ∈ Y)
    (havoid : ∀ p ∈ A, ∀ i, p i ∉ S)
    (hcard : ell * (W - 1) * D ^ (ell - 1) < A.card) :
    Rich G W Y S ell u := by
  classical
  by_contra hu
  let f : A → AllowedWalk G Y S ell u := fun p =>
    ⟨p.val.toWalkSeq, hstart p.val p.property, hend p.val p.property,
      havoid p.val p.property⟩
  have hf : Function.Injective f := by
    intro p q h
    exact Subtype.ext (Path.toWalkSeq_injective (congrArg Subtype.val h))
  have hc : A.card ≤ Nat.card (AllowedWalk G Y S ell u) := by
    simpa only [Nat.card_eq_finsetCard] using Nat.card_le_card_of_injective f hf
  exact (not_lt_of_ge (hc.trans (allowedWalk_card_le_of_not_rich D W hD Y S ell u hu))) hcard

/-- A rich vertex has a rich neighbor outside every set of fewer than `W`
vertices.  This is the only selection principle needed for global injectivity. -/
theorem Rich.exists_fresh_neighbor {W n : ℕ} {Y : Set V} {S : Finset V} {v : V}
    (h : Rich G W Y S (n + 1) v) (U : Finset V) (hU : U.card < W) :
    ∃ w, G.Adj v w ∧ Rich G W Y S n w ∧ w ∉ U := by
  classical
  by_contra! hn
  let f : {w : G.neighborSet v // Rich G W Y S n w.val} → U :=
    fun w => ⟨w.val.val, hn w.val.val w.val.property w.property⟩
  have hf : Function.Injective f := by
    intro w z hwz
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun a : U => a.val) hwz
  have hc : Nat.card {w : G.neighborSet v // Rich G W Y S n w.val} ≤ U.card := by
    simpa only [Nat.card_eq_finsetCard] using Nat.card_le_card_of_injective f hf
  exact (not_lt_of_ge (h.2.trans hc)) hU

/-- Greedily embed any finite parent/depth tree into rich vertices.  The
richness parameter may exceed the number of tree vertices. -/
theorem exists_embedding_of_rich {T : Type*} [Fintype T] {ell W : ℕ}
    (t : LevelledTree T ell) (hW : Fintype.card T ≤ W) (Y : Set V) (S : Finset V)
    (u : V) (hu : Rich G W Y S ell u) :
    ∃ f : T → V, Function.Injective f ∧ f t.root = u ∧
      (∀ x, x ≠ t.root → G.Adj (f (t.parent x)) (f x)) ∧
      ∀ x, Rich G W Y S (ell - t.depth x) (f x) := by
  classical
  let P (s : Finset T) : Prop := t.root ∈ s ∧ ∃ f : T → V,
    f t.root = u ∧ Set.InjOn f (s : Set T) ∧
    (∀ x ∈ s, Rich G W Y S (ell - t.depth x) (f x)) ∧
    (∀ x ∈ s, x ≠ t.root → t.parent x ∈ s) ∧
    (∀ x ∈ s, x ≠ t.root → G.Adj (f (t.parent x)) (f x))
  have hsingle : P {t.root} := by
    refine ⟨by simp, (fun _ => u), rfl, ?_, ?_, ?_, ?_⟩
    · intro x hx y hy _
      exact (Finset.mem_singleton.mp hx).trans (Finset.mem_singleton.mp hy).symm
    · intro x hx
      have hx' : x = t.root := Finset.mem_singleton.mp hx
      simpa only [hx', t.depth_root, Nat.sub_zero] using hu
    · intro x hx hxr
      exact False.elim (hxr (Finset.mem_singleton.mp hx))
    · intro x hx hxr
      exact False.elim (hxr (Finset.mem_singleton.mp hx))
  let candidates : Finset (Finset T) := Finset.univ.filter P
  obtain ⟨s, hs, hmax⟩ := Finset.exists_max_image candidates Finset.card
    ⟨{t.root}, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsingle⟩⟩
  obtain ⟨hrootmem, f, hroot, hinj, hrich, hclosed, hadj⟩ := (Finset.mem_filter.mp hs).2
  have hfull : s = Finset.univ := by
    by_contra hsne
    have hmissing : (Finset.univ \ s).Nonempty := by
      by_contra hn
      apply hsne
      apply Finset.eq_univ_iff_forall.mpr
      intro x
      by_contra hx
      exact hn ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩⟩
    obtain ⟨x, hx, hmin⟩ := Finset.exists_min_image (Finset.univ \ s) t.depth hmissing
    have hxnot : x ∉ s := (Finset.mem_sdiff.mp hx).2
    have hxroot : x ≠ t.root := fun heq => hxnot (heq ▸ hrootmem)
    have hpx : t.parent x ∈ s := by
      by_contra hp
      have hle := hmin (t.parent x) (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hp⟩)
      have hd := t.depth_parent x hxroot
      omega
    have hsize : s.card < W := by
      have hslt : s.card < Fintype.card T := by
        have hle := Finset.card_le_univ s
        have hne : s.card ≠ Fintype.card T := fun hh => hsne (Finset.eq_univ_of_card s hh)
        omega
      exact hslt.trans_le hW
    have hlevel : ell - t.depth (t.parent x) = (ell - t.depth x) + 1 := by
      have hd := t.depth_parent x hxroot
      have hle := t.depth_le x
      omega
    have hparent : Rich G W Y S ((ell - t.depth x) + 1) (f (t.parent x)) := by
      simpa only [hlevel] using hrich (t.parent x) hpx
    obtain ⟨v, hvadj, hvrich, hvnew⟩ := hparent.exists_fresh_neighbor (s.image f)
      (Finset.card_image_le.trans_lt hsize)
    let g : T → V := Function.update f x v
    have hg (y : T) (hy : y ∈ s) : g y = f y :=
      Function.update_of_ne (fun heq : y = x => hxnot (heq ▸ hy)) v f
    have hgx : g x = v := Function.update_self x v f
    have hP : P (insert x s) := by
      refine ⟨Finset.mem_insert_of_mem hrootmem, g, (hg t.root hrootmem).trans hroot,
        ?_, ?_, ?_, ?_⟩
      · rw [Finset.coe_insert, Set.injOn_insert hxnot]
        constructor
        · intro a ha b hb hab
          apply hinj ha hb
          simpa only [hg a ha, hg b hb] using hab
        · rintro ⟨y, hy, hyx⟩
          apply hvnew
          refine Finset.mem_image.mpr ⟨y, hy, ?_⟩
          simpa only [hg y hy, hgx] using hyx
      · intro y hy
        rcases Finset.mem_insert.mp hy with rfl | hy
        · simpa only [hgx] using hvrich
        · simpa only [hg y hy] using hrich y hy
      · intro y hy hyr
        rcases Finset.mem_insert.mp hy with rfl | hy
        · exact Finset.mem_insert_of_mem hpx
        · exact Finset.mem_insert_of_mem (hclosed y hy hyr)
      · intro y hy hyr
        rcases Finset.mem_insert.mp hy with rfl | hy
        · simpa only [hg (t.parent y) hpx, hgx] using hvadj
        · simpa only [hg (t.parent y) (hclosed y hy hyr), hg y hy] using hadj y hy hyr
    have hc := hmax (insert x s) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP⟩)
    rw [Finset.card_insert_of_notMem hxnot] at hc
    omega
  have hmem (x : T) : x ∈ s := by simp [hfull]
  exact ⟨f, (fun x y h => hinj (hmem x) (hmem y) h), hroot,
    (fun x hx => hadj x (hmem x) hx), (fun x => hrich x (hmem x))⟩

/-- **Path-to-levelled-tree extraction, finite-family and forbidden-set version.**

There is no extra multiplicative loss for avoidance: it is enough that the input
paths already avoid `S`.  The tree has `Fintype.card T` vertices.  Neither a
positive depth nor a positive degree bound is required. -/
theorem embedding_of_many_paths {T : Type*} [Fintype T] {ell : ℕ}
    (t : LevelledTree T ell) (D : ℕ) (hD : ∀ v, G.degree v ≤ D)
    (Y : Set V) (S : Finset V) (u : V) (A : Finset (Path G ell))
    (hstart : ∀ p ∈ A, p.initial = u) (hend : ∀ p ∈ A, p.terminal ∈ Y)
    (havoid : ∀ p ∈ A, ∀ i, p i ∉ S)
    (hcard : ell * (Fintype.card T - 1) * D ^ (ell - 1) < A.card) :
    ∃ f : T → V, Function.Injective f ∧ f t.root = u ∧
      (∀ x, x ≠ t.root → G.Adj (f (t.parent x)) (f x)) ∧
      (∀ x, t.depth x = ell → f x ∈ Y) ∧ (∀ x, f x ∉ S) := by
  have hu := rich_of_many_paths D (Fintype.card T) hD Y S ell u A hstart hend havoid hcard
  obtain ⟨f, hf, hroot, hadj, hr⟩ := exists_embedding_of_rich t le_rfl Y S u hu
  refine ⟨f, hf, hroot, hadj, ?_, fun x => (hr x).not_mem⟩
  intro x hx
  have h := hr x
  rw [hx, Nat.sub_self] at h
  exact h.2

/-- The finite-family extraction theorem with a maximum-degree hypothesis. -/
theorem embedding_of_many_paths_of_maxDegree_le {T : Type*} [Fintype T] {ell : ℕ}
    (t : LevelledTree T ell) (D : ℕ) (hD : G.maxDegree ≤ D)
    (Y : Set V) (S : Finset V) (u : V) (A : Finset (Path G ell))
    (hstart : ∀ p ∈ A, p.initial = u) (hend : ∀ p ∈ A, p.terminal ∈ Y)
    (havoid : ∀ p ∈ A, ∀ i, p i ∉ S)
    (hcard : ell * (Fintype.card T - 1) * D ^ (ell - 1) < A.card) :
    ∃ f : T → V, Function.Injective f ∧ f t.root = u ∧
      (∀ x, x ≠ t.root → G.Adj (f (t.parent x)) (f x)) ∧
      (∀ x, t.depth x = ell → f x ∈ Y) ∧ (∀ x, f x ∉ S) :=
  embedding_of_many_paths t D (fun v => (G.degree_le_maxDegree v).trans hD)
    Y S u A hstart hend havoid hcard

/-- Version counting all paths with the prescribed endpoints and avoidance.
Counts use `Nat.card`, as in `Submission.PathCounting`. -/
theorem embedding_of_path_count_avoiding {T : Type*} [Fintype T] {ell : ℕ}
    (t : LevelledTree T ell) (D : ℕ) (hD : ∀ v, G.degree v ≤ D)
    (Y : Set V) (S : Finset V) (u : V)
    (hcard : ell * (Fintype.card T - 1) * D ^ (ell - 1) <
      Nat.card {p : Path G ell // p.initial = u ∧ p.terminal ∈ Y ∧ ∀ i, p i ∉ S}) :
    ∃ f : T → V, Function.Injective f ∧ f t.root = u ∧
      (∀ x, x ≠ t.root → G.Adj (f (t.parent x)) (f x)) ∧
      (∀ x, t.depth x = ell → f x ∈ Y) ∧ (∀ x, f x ∉ S) := by
  classical
  let A := Finset.univ.filter
    (fun p : Path G ell => p.initial = u ∧ p.terminal ∈ Y ∧ ∀ i, p i ∉ S)
  apply embedding_of_many_paths t D hD Y S u A
  · exact fun p hp => (Finset.mem_filter.mp hp).2.1
  · exact fun p hp => (Finset.mem_filter.mp hp).2.2.1
  · exact fun p hp => (Finset.mem_filter.mp hp).2.2.2
  · simpa only [Nat.card_eq_fintype_card, Fintype.card_subtype] using hcard

/-- The usual path-to-tree lemma, with no forbidden set. -/
theorem embedding_of_path_count {T : Type*} [Fintype T] {ell : ℕ}
    (t : LevelledTree T ell) (D : ℕ) (hD : ∀ v, G.degree v ≤ D)
    (Y : Set V) (u : V)
    (hcard : ell * (Fintype.card T - 1) * D ^ (ell - 1) <
      Nat.card {p : Path G ell // p.initial = u ∧ p.terminal ∈ Y}) :
    ∃ f : T → V, Function.Injective f ∧ f t.root = u ∧
      (∀ x, x ≠ t.root → G.Adj (f (t.parent x)) (f x)) ∧
      (∀ x, t.depth x = ell → f x ∈ Y) := by
  have hc : ell * (Fintype.card T - 1) * D ^ (ell - 1) <
      Nat.card {p : Path G ell // p.initial = u ∧ p.terminal ∈ Y ∧
        ∀ i, p i ∉ (∅ : Finset V)} := by
    simpa using hcard
  obtain ⟨f, hf, hr, ha, hl, _⟩ := embedding_of_path_count_avoiding t D hD Y ∅ u hc
  exact ⟨f, hf, hr, ha, hl⟩

/-- The count version with a maximum-degree hypothesis. -/
theorem embedding_of_path_count_of_maxDegree_le {T : Type*} [Fintype T] {ell : ℕ}
    (t : LevelledTree T ell) (D : ℕ) (hD : G.maxDegree ≤ D) (Y : Set V) (u : V)
    (hcard : ell * (Fintype.card T - 1) * D ^ (ell - 1) <
      Nat.card {p : Path G ell // p.initial = u ∧ p.terminal ∈ Y}) :
    ∃ f : T → V, Function.Injective f ∧ f t.root = u ∧
      (∀ x, x ≠ t.root → G.Adj (f (t.parent x)) (f x)) ∧
      (∀ x, t.depth x = ell → f x ∈ Y) :=
  embedding_of_path_count t D (fun v => (G.degree_le_maxDegree v).trans hD) Y u hcard

end LevelledTree

/-- Vertices of the full `B`-ary tree of depth `ell`: a depth and a word of that
length.  The empty word is the root and appending a letter creates a child. -/
def TreeNode (B ell : ℕ) := Σ d : Fin (ell + 1), Fin d.val → Fin B

instance (B ell : ℕ) : Fintype (TreeNode B ell) := by
  unfold TreeNode
  infer_instance

instance (B ell : ℕ) : DecidableEq (TreeNode B ell) := by
  unfold TreeNode
  infer_instance

namespace TreeNode

variable {B ell : ℕ}

/-- The word length of a tree vertex. -/
def depth (x : TreeNode B ell) : ℕ := x.1.val

/-- The empty word. -/
def root (B ell : ℕ) : TreeNode B ell := ⟨0, Fin.elim0⟩

/-- Append one branch label to a vertex below the final level. -/
def child (x : TreeNode B ell) (h : depth x < ell) (b : Fin B) : TreeNode B ell :=
  ⟨⟨depth x + 1, by omega⟩, Fin.snoc x.2 b⟩

/-- Delete the final branch label.  At the root this is again the root. -/
def parent (x : TreeNode B ell) : TreeNode B ell :=
  ⟨⟨depth x - 1, by have := x.1.isLt; dsimp [depth]; omega⟩,
    fun i => x.2 ⟨i.val, by have := i.isLt; dsimp [depth] at *; omega⟩⟩

@[simp] theorem depth_root : depth (root B ell) = 0 := rfl

@[simp] theorem depth_child (x : TreeNode B ell) (h : depth x < ell) (b : Fin B) :
    depth (child x h b) = depth x + 1 := rfl

@[simp] theorem depth_parent (x : TreeNode B ell) : depth (parent x) = depth x - 1 := rfl

theorem depth_le (x : TreeNode B ell) : depth x ≤ ell := Nat.lt_succ_iff.mp x.1.isLt

theorem eq_root_of_depth_eq_zero {x : TreeNode B ell} (hx : depth x = 0) :
    x = root B ell := by
  rcases x with ⟨⟨d, hd⟩, w⟩
  change d = 0 at hx
  subst d
  apply Sigma.ext
  · rfl
  · apply heq_of_eq
    funext i
    exact Fin.elim0 i

@[simp] theorem eq_root_iff (x : TreeNode B ell) : x = root B ell ↔ depth x = 0 :=
  ⟨fun h => h ▸ depth_root, eq_root_of_depth_eq_zero⟩

@[simp] theorem parent_child (x : TreeNode B ell) (h : depth x < ell) (b : Fin B) :
    parent (child x h b) = x := by
  rcases x with ⟨⟨d, hd⟩, w⟩
  apply Sigma.ext
  · rfl
  · apply heq_of_eq
    funext i
    change @Fin.snoc d (fun _ => Fin B) w b i.castSucc = w i
    exact @Fin.snoc_castSucc d (fun _ => Fin B) b w i

@[simp] theorem child_ne_root (x : TreeNode B ell) (h : depth x < ell) (b : Fin B) :
    child x h b ≠ root B ell := by
  simp

/-- The distinct letters appended to one vertex give distinct children. -/
theorem child_injective (x : TreeNode B ell) (h : depth x < ell) :
    Function.Injective (child x h) := by
  intro b c hbc
  have hs : (child x h b).2 = (child x h c).2 :=
    eq_of_heq (Sigma.mk.inj_iff.mp hbc).2
  have he := congrFun hs (Fin.last (depth x))
  simpa only [child, depth, Fin.snoc_last] using he

/-- The concrete full tree, as input to the general extraction theorem. -/
def levelledTree (B ell : ℕ) : LevelledTree (TreeNode B ell) ell where
  root := root B ell
  parent := parent
  depth := depth
  depth_root := depth_root
  depth_le := depth_le
  depth_parent x hx := by
    have hpos : 0 < depth x := Nat.pos_of_ne_zero (fun h => hx (eq_root_of_depth_eq_zero h))
    rw [depth_parent]
    omega

/-- The number `W` in the extraction threshold counts all vertices, including
the root and all internal levels, not only the `B ^ ell` leaves. -/
theorem card (B ell : ℕ) : Fintype.card (TreeNode B ell) =
    ∑ d : Fin (ell + 1), B ^ d.val := by
  simp [TreeNode, Fintype.card_sigma]

variable {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]

/-- Extract a full `B`-ary depth-`ell` tree from a finite path family, retaining
avoidance of `S`.  The result explicitly gives all parent-to-child edges. -/
theorem embedding_of_many_paths (B ell D : ℕ) (hD : ∀ v, G.degree v ≤ D)
    (Y : Set V) (S : Finset V) (u : V) (A : Finset (Path G ell))
    (hstart : ∀ p ∈ A, p.initial = u) (hend : ∀ p ∈ A, p.terminal ∈ Y)
    (havoid : ∀ p ∈ A, ∀ i, p i ∉ S)
    (hcard : ell * (Fintype.card (TreeNode B ell) - 1) * D ^ (ell - 1) < A.card) :
    ∃ f : TreeNode B ell → V, Function.Injective f ∧ f (root B ell) = u ∧
      (∀ (x : TreeNode B ell) (h : depth x < ell) (b : Fin B),
        G.Adj (f x) (f (child x h b))) ∧
      (∀ x, depth x = ell → f x ∈ Y) ∧ (∀ x, f x ∉ S) := by
  obtain ⟨f, hf, hr, ha, hl, hs⟩ :=
    LevelledTree.embedding_of_many_paths (levelledTree B ell) D hD Y S u A
      hstart hend havoid hcard
  refine ⟨f, hf, hr, ?_, hl, hs⟩
  intro x h b
  have ha' := ha (child x h b) (child_ne_root x h b)
  change G.Adj (f (parent (child x h b))) (f (child x h b)) at ha'
  simpa only [parent_child] using ha'

/-- Full-tree extraction from the number of all `u`-to-`Y` paths. -/
theorem embedding_of_path_count (B ell D : ℕ) (hD : ∀ v, G.degree v ≤ D)
    (Y : Set V) (u : V)
    (hcard : ell * (Fintype.card (TreeNode B ell) - 1) * D ^ (ell - 1) <
      Nat.card {p : Path G ell // p.initial = u ∧ p.terminal ∈ Y}) :
    ∃ f : TreeNode B ell → V, Function.Injective f ∧ f (root B ell) = u ∧
      (∀ (x : TreeNode B ell) (h : depth x < ell) (b : Fin B),
        G.Adj (f x) (f (child x h b))) ∧ (∀ x, depth x = ell → f x ∈ Y) := by
  obtain ⟨f, hf, hr, ha, hl⟩ :=
    LevelledTree.embedding_of_path_count (levelledTree B ell) D hD Y u hcard
  refine ⟨f, hf, hr, ?_, hl⟩
  intro x h b
  have ha' := ha (child x h b) (child_ne_root x h b)
  change G.Adj (f (parent (child x h b))) (f (child x h b)) at ha'
  simpa only [parent_child] using ha'

/-- Finite-family full-tree extraction with a maximum-degree bound. -/
theorem embedding_of_many_paths_of_maxDegree_le (B ell D : ℕ) (hD : G.maxDegree ≤ D)
    (Y : Set V) (S : Finset V) (u : V) (A : Finset (Path G ell))
    (hstart : ∀ p ∈ A, p.initial = u) (hend : ∀ p ∈ A, p.terminal ∈ Y)
    (havoid : ∀ p ∈ A, ∀ i, p i ∉ S)
    (hcard : ell * (Fintype.card (TreeNode B ell) - 1) * D ^ (ell - 1) < A.card) :
    ∃ f : TreeNode B ell → V, Function.Injective f ∧ f (root B ell) = u ∧
      (∀ (x : TreeNode B ell) (h : depth x < ell) (b : Fin B),
        G.Adj (f x) (f (child x h b))) ∧
      (∀ x, depth x = ell → f x ∈ Y) ∧ (∀ x, f x ∉ S) :=
  embedding_of_many_paths B ell D (fun v => (G.degree_le_maxDegree v).trans hD)
    Y S u A hstart hend havoid hcard

/-- Full-tree extraction from the `u`-to-`Y` path count and maximum degree. -/
theorem embedding_of_path_count_of_maxDegree_le (B ell D : ℕ) (hD : G.maxDegree ≤ D)
    (Y : Set V) (u : V)
    (hcard : ell * (Fintype.card (TreeNode B ell) - 1) * D ^ (ell - 1) <
      Nat.card {p : Path G ell // p.initial = u ∧ p.terminal ∈ Y}) :
    ∃ f : TreeNode B ell → V, Function.Injective f ∧ f (root B ell) = u ∧
      (∀ (x : TreeNode B ell) (h : depth x < ell) (b : Fin B),
        G.Adj (f x) (f (child x h b))) ∧ (∀ x, depth x = ell → f x ∈ Y) :=
  embedding_of_path_count B ell D (fun v => (G.degree_le_maxDegree v).trans hD) Y u hcard

end TreeNode

end Erdos571Proof
