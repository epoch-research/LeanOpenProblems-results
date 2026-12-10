import Mathlib

/-!
# A finite suffix forest at an odd-link pivot (§4)

The input is a *set of distinct paths*, not a weighted list of copies of the same path.
No bound on the number of paths with a given endpoint is needed. `StemPath.foot` includes
all vertices strictly after the root, **including the tip**. All degrees below are in the
actual host graph. Only the neighborhoods, not the host type, need be finite.

* `select_fan_rows` is the abstract row selection, independent of paths.
* `fan_of_mass` and `naked_of_mass` use explicit budgets times `D^(h-1)` for maximum
  degree `D`. `StemPath.card_at_position_le` proves the saving of one degree factor.
* `dense_suffix_fan` and `dense_naked` use degree `K*d` and real density `δ`;
  `dense_fan_of_endpoints` takes one row per distinct endpoint instead.
* `short_link_fan` specializes to `h=j-2`, `r=k-j`, uniformly for large `d`.
  In its conclusion the prefix length is `h-(r+1)`; for a naked root it is `h-r`.
-/

namespace Erdos571.OddBush
open Finset
noncomputable section

/-! ## Finite selection (no graph hypotheses) -/

open Classical in
/-- Rows with this key. -/
def fiber {P V : Type*} (Q : Finset P) (key : P → V) (x : V) : Finset P :=
  Q.filter fun p ↦ key p = x

open Classical in
private theorem exists_miss {P V : Type*} (Q : Finset P) (foot : P → Finset V)
    (W : Finset V) {L : ℕ} (hit : ∀ z ∈ W, #(Q.filter fun p ↦ z ∈ foot p) ≤ L)
    (big : #W * L < #Q) : ∃ p ∈ Q, Disjoint (foot p) W := by
  obtain ⟨p, hp, hm⟩ := exists_mem_notMem_of_card_lt_card
    ((card_biUnion_le_card_mul W _ L hit).trans_lt big)
  exact ⟨p, hp, disjoint_left.mpr fun z hz hw ↦
    hm (mem_biUnion.mpr ⟨z, hw, mem_filter.mpr ⟨hp, hz⟩⟩)⟩

open Classical in
/-- Fill all slots, allowing different pools for different slots. Only bounded footprint
size and bounded loss *in each pool* at one prescribed vertex are required. -/
theorem select_slots {I P V : Type*} [Fintype I] (Q : I → Finset P) (foot : P → Finset V)
    (W : Finset V) {a L : ℕ} (size : ∀ i p, p ∈ Q i → #(foot p) ≤ a)
    (hit : ∀ i z, #((Q i).filter fun p ↦ z ∈ foot p) ≤ L)
    (big : ∀ i, (#W + Fintype.card I * a) * L < #(Q i)) :
    ∃ f : I → P, (∀ i, f i ∈ Q i) ∧ (∀ i, Disjoint (foot (f i)) W) ∧
      Pairwise (fun i j ↦ Disjoint (foot (f i)) (foot (f j))) := by
  classical
  rcases isEmpty_or_nonempty I with hi | hi
  · exact ⟨isEmptyElim, fun i ↦ isEmptyElim i, fun i ↦ isEmptyElim i, fun {i} ↦ isEmptyElim i⟩
  obtain ⟨i₀⟩ := hi
  obtain ⟨p₀, -⟩ := card_pos.mp ((Nat.zero_le _).trans_lt (big i₀))
  have fill (S : Finset I) : ∃ f : I → P,
      (∀ i ∈ S, f i ∈ Q i ∧ Disjoint (foot (f i)) W) ∧
      (S : Set I).PairwiseDisjoint (fun i ↦ foot (f i)) := by
    induction S using Finset.induction_on with
    | empty => exact ⟨fun _ ↦ p₀, by simp⟩
    | @insert i S hi ih =>
      obtain ⟨f, hf, sep⟩ := ih
      let used := S.biUnion fun j ↦ foot (f j)
      have bound : #(W ∪ used) ≤ #W + Fintype.card I * a :=
        (card_union_le ..).trans (Nat.add_le_add_left
          ((card_biUnion_le_card_mul S _ a (fun j hj ↦ size j _ (hf j hj).1)).trans
            (Nat.mul_le_mul_right _ S.card_le_univ)) _)
      obtain ⟨p, hp, hd⟩ := exists_miss (Q i) foot (W ∪ used) (fun z _ ↦ hit i z)
        ((Nat.mul_le_mul_right L bound).trans_lt (big i))
      obtain ⟨hW, hU⟩ := disjoint_union_right.mp hd
      have hS := (disjoint_biUnion_right _ _ _).mp hU
      let g := Function.update f i p
      have old (j) (hj : j ∈ S) : g j = f j :=
        Function.update_of_ne (show j ≠ i from fun e ↦ hi (e ▸ hj)) p f
      have newi : g i = p := Function.update_self ..
      refine ⟨g, (forall_mem_insert ..).mpr ⟨newi ▸ ⟨hp, hW⟩, fun j hj ↦ old j hj ▸ hf j hj⟩, ?_⟩
      have oldsep : (S : Set I).PairwiseDisjoint (fun j ↦ foot (g j)) := by
        intro j hj k hk hjk
        change Disjoint (foot (g j)) (foot (g k))
        rw [old j hj, old k hk]; exact sep hj hk hjk
      rw [coe_insert]; exact oldsep.insert fun j hj _ ↦ by
        simpa only [newi, old j hj] using hS j hj
  obtain ⟨f, hf, sep⟩ := fill univ
  exact ⟨f, fun i ↦ (hf i (mem_univ _)).1, fun i ↦ (hf i (mem_univ _)).2,
    fun {i j} hij ↦ sep (mem_univ i) (mem_univ j) hij⟩

/-- Charge at most `T` rows to every low key and at most `U` to every high key. -/
theorem many_high_keys {P V : Type*} (Q : Finset P) (X : Finset V) (key : P → V)
    {T U m : ℕ} (keys : ∀ p ∈ Q, key p ∈ X) (cap : ∀ x ∈ X, #(fiber Q key x) ≤ U)
    (big : #X * T + m * U < #Q) :
    ∃ x : Fin m ↪ V, ∀ i, x i ∈ X ∧ T < #(fiber Q key (x i)) := by
  classical
  let F := fiber Q key
  let H := X.filter fun x ↦ T < #(F x)
  have hm : m ≤ #H := by
    by_contra! small
    have incl : Q ⊆ (X \ H).biUnion F ∪ H.biUnion F := by
      intro p hp
      have hf : p ∈ F (key p) := mem_filter.mpr ⟨hp, rfl⟩
      by_cases hk : key p ∈ H
      · exact mem_union_right _ (mem_biUnion.mpr ⟨_, hk, hf⟩)
      · exact mem_union_left _ (mem_biUnion.mpr ⟨_, mem_sdiff.mpr ⟨keys p hp, hk⟩, hf⟩)
    have low : #((X \ H).biUnion F) ≤ #X * T :=
      (card_biUnion_le_card_mul _ _ T fun x hx ↦ le_of_not_gt (fun h ↦
        (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx).1, h⟩))).trans
          (Nat.mul_le_mul_right _ (card_le_card sdiff_subset))
    have high : #(H.biUnion F) ≤ m * U :=
      (card_biUnion_le_card_mul H F U fun x hx ↦ cap x (mem_filter.mp hx).1).trans
        (Nat.mul_le_mul_right _ small.le)
    exact big.not_ge ((card_le_card incl).trans ((card_union_le ..).trans (Nat.add_le_add low high)))
  obtain ⟨x, hx⟩ := Function.Embedding.exists_of_card_le_finset (α := Fin m) (by simpa using hm : Fintype.card (Fin m) ≤ #H)
  exact ⟨x, fun i ↦ mem_filter.mp (hx ⟨i, rfl⟩)⟩

open Classical in
/-- Abstract finite row-selection theorem. Choose actual keys *before* filling the `m*M`
slots; reserve all those keys while packing. Footprints can intersect only at points which
the caller deliberately left out of `foot` (in the application, the start of a tail). -/
theorem select_fan_rows {P V : Type*} (Q : Finset P) (X : Finset V) (key : P → V)
    (foot : P → Finset V) {a L U m M : ℕ} (keys : ∀ p ∈ Q, key p ∈ X)
    (cap : ∀ x ∈ X, #(fiber Q key x) ≤ U) (size : ∀ p ∈ Q, #(foot p) ≤ a)
    (hit : ∀ x ∈ X, ∀ z, #((fiber Q key x).filter fun p ↦ z ∈ foot p) ≤ L)
    (big : #X * ((m + m*M*a)*L) + m*U < #Q) :
    ∃ (x : Fin m ↪ V) (f : Fin m × Fin M → P),
      (∀ i, x i ∈ X ∧ (m + m*M*a)*L < #(fiber Q key (x i))) ∧
      (∀ i, f i ∈ fiber Q key (x i.1)) ∧
      (∀ i j, x j ∉ foot (f i)) ∧ Pairwise (fun i j ↦ Disjoint (foot (f i)) (foot (f j))) := by
  obtain ⟨x, hx⟩ := many_high_keys Q X key keys cap big
  let W := univ.image x
  have hc : #W ≤ m := card_image_le.trans_eq (by simp)
  obtain ⟨f, hf, hW, sep⟩ := select_slots (fun i : Fin m × Fin M ↦ fiber Q key (x i.1)) foot W
    (fun _ p hp ↦ size p (mem_filter.mp hp).1) (fun i z ↦ hit _ (hx i.1).1 z) (fun i ↦ by
      simpa only [Fintype.card_prod, Fintype.card_fin] using
        (Nat.mul_le_mul_right L (Nat.add_le_add_right hc (m*M*a))).trans_lt (hx i.1).2)
  exact ⟨x, f, hx, hf, fun i j h ↦ disjoint_left.mp (hW i) h (mem_image_of_mem _ (mem_univ j)), sep⟩

/-! ## Ordered simple paths and their local codes -/

/-- An ordered, injective path of exactly `n` edges. This is definitionally the `SP.Path`
subtype: row finsets can be passed between the two APIs without a map or a cardinality cast. -/
abbrev StemPath {V : Type*} (G : SimpleGraph V) (n : ℕ) :=
  {f : Fin (n+1) ↪ V // ∀ i : Fin n, G.Adj (f i.castSucc) (f i.succ)}

namespace StemPath
variable {V : Type*} {G : SimpleGraph V} {n : ℕ}

abbrev vertex (p : StemPath G n) : Fin (n+1) ↪ V := p.val
theorem adj (p : StemPath G n) (i : Fin n) : G.Adj (p.vertex i.castSucc) (p.vertex i.succ) := p.property i

@[ext] theorem ext {p q : StemPath G n} (e : ∀ i, p.vertex i = q.vertex i) : p = q :=
  Subtype.ext (Function.Embedding.ext e)

def root (p : StemPath G n) : V := p.vertex 0
def tip (p : StemPath G n) : V := p.vertex (Fin.last n)
open Classical in
def vertices (p : StemPath G n) : Finset V := univ.image p.vertex
open Classical in
def foot (p : StemPath G n) : Finset V := univ.image fun i : Fin n ↦ p.vertex i.succ

theorem card_foot (p : StemPath G n) : #(foot p) = n := by
  classical
  exact (card_image_of_injective univ (p.vertex.injective.comp (Fin.succ_injective n))).trans (by simp)

theorem mem_vertices_iff (p : StemPath G n) {z : V} : z ∈ p.vertices ↔ z = p.root ∨ z ∈ p.foot := by
  classical
  constructor
  · intro hz; obtain ⟨i, _, rfl⟩ := mem_image.mp hz
    cases i using Fin.cases with
    | zero => exact Or.inl rfl
    | succ i => exact Or.inr (mem_image_of_mem _ (mem_univ i))
  · rintro (rfl | hz)
    · exact mem_image_of_mem _ (mem_univ 0)
    · obtain ⟨i, _, rfl⟩ := mem_image.mp hz; exact mem_image_of_mem _ (mem_univ i.succ)

theorem tip_mem_foot (p : StemPath G n) (hn : 0 < n) : p.tip ∈ p.foot := by
  classical
  obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  exact mem_image.mpr ⟨Fin.last l, mem_univ _, rfl⟩

private theorem decode_step {D : ℕ} (enc : ∀ x, G.neighborSet x ↪ Fin D)
    {a a' b b' : V} (h : G.Adj a b) (h' : G.Adj a' b') (ea : a = a')
    (ec : enc a ⟨b,h⟩ = enc a' ⟨b',h'⟩) : b = b' := by
  subst a'; exact congrArg Subtype.val ((enc a).injective ec)

section Counting
variable [∀ x, Fintype (G.neighborSet x)] {D : ℕ}

/-- Label the neighbors at each vertex injectively by `Fin D`. A row is reconstructed
left-to-right from the labels at its free steps: at each omitted step its destination is
already fixed throughout the family. -/
theorem card_free_steps_le (degree : ∀ x, G.degree x ≤ D) (Q : Finset (StemPath G n))
    (free : Finset (Fin n)) {v : V} (start : ∀ p ∈ Q, p.root = v)
    (fixed : ∀ p ∈ Q, ∀ q ∈ Q, ∀ i ∉ free, p.vertex i.succ = q.vertex i.succ) :
    #Q ≤ D ^ #free := by
  have labels (x) : Nonempty (G.neighborSet x ↪ Fin D) :=
    Function.Embedding.nonempty_of_card_le (by simpa only [Fintype.card_fin, G.card_neighborSet_eq_degree] using degree x)
  let enc := fun x ↦ (labels x).some
  let code := fun (p : StemPath G n) (i : free) ↦ enc (p.vertex i.val.castSucc) ⟨p.vertex i.val.succ, p.adj i.val⟩
  have inj : Set.InjOn code Q := by
    intro p hp q hq eq
    apply ext; intro k
    induction k using Fin.induction with
    | zero => exact (start p hp).trans (start q hq).symm
    | succ i ih =>
      by_cases hi : i ∈ free
      · exact decode_step enc (p.adj i) (q.adj i) ih (congrFun eq ⟨i, hi⟩)
      · exact fixed p hp q hq i hi
  simpa using card_le_card_of_injOn code (t := univ) (fun _ _ ↦ mem_univ _) inj

/-- At most `D^n` length-`n` paths from one vertex. -/
theorem card_from_le (degree : ∀ x, G.degree x ≤ D) (Q : Finset (StemPath G n))
    {v : V} (start : ∀ p ∈ Q, p.root = v) : #Q ≤ D ^ n := by
  simpa using card_free_steps_le degree Q univ start (by simp)

open Classical in
/-- Prescribing the destination of one step saves one full degree factor. -/
theorem card_at_position_le (degree : ∀ x, G.degree x ≤ D) (Q : Finset (StemPath G n))
    {v : V} (start : ∀ p ∈ Q, p.root = v) (i : Fin n) (z : V) :
    #(Q.filter fun p ↦ p.vertex i.succ = z) ≤ D ^ (n-1) := by
  apply (card_free_steps_le degree _ (univ.erase i) (fun p hp ↦ start p (mem_filter.mp hp).1) ?_).trans_eq
  · simp
  · intro p hp q hq j hj
    have e : j = i := by simpa using hj
    subst j; exact (mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm

open Classical in
/-- Uniform one-vertex loss, including a collision at the endpoint. -/
theorem card_hit_le (degree : ∀ x, G.degree x ≤ D) (Q : Finset (StemPath G n))
    {v : V} (start : ∀ p ∈ Q, p.root = v) (z : V) :
    #(Q.filter fun p ↦ z ∈ p.foot) ≤ n * D ^ (n-1) := by
  let H := fun i : Fin n ↦ Q.filter fun p ↦ p.vertex i.succ = z
  have incl : (Q.filter fun p ↦ z ∈ p.foot) ⊆ univ.biUnion H := by
    intro p hp
    obtain ⟨hq, hz⟩ := mem_filter.mp hp
    obtain ⟨i, hi, eq⟩ := mem_image.mp hz
    exact mem_biUnion.mpr ⟨i, hi, mem_filter.mpr ⟨hq, eq⟩⟩
  simpa using (card_le_card incl).trans (card_biUnion_le_card_mul univ H _ fun i _ ↦
    card_at_position_le degree Q start i z)

end Counting

/-! ## Cutting the supplied rows -/

private def ix {l n : ℕ} (o : ℕ) (fit : o+l ≤ n) (i : Fin (l+1)) : Fin (n+1) :=
  ⟨o+i.val, by have := i.isLt; omega⟩

/-- The path on positions `o,...,o+l` of the row. -/
def segment (p : StemPath G n) (o l : ℕ) (fit : o+l ≤ n) : StemPath G l :=
  ⟨⟨fun i ↦ p.vertex (ix o fit i), fun i j eq ↦ Fin.ext <|
    Nat.add_left_cancel (congrArg Fin.val (p.vertex.injective eq))⟩, fun i ↦ by
      let j : Fin n := ⟨o + i.val, by have := i.isLt; omega⟩
      exact p.adj j⟩

def take (p : StemPath G n) (s : ℕ) (hs : s ≤ n) := p.segment 0 s (by omega)
def suffix (p : StemPath G n) (r : ℕ) (hr : r ≤ n) := p.segment (n-r) r (by omega)

@[simp] theorem take_root (p : StemPath G n) (s : ℕ) (hs : s ≤ n) :
    (p.take s hs).root = p.root := rfl

@[simp] theorem suffix_tip (p : StemPath G n) (r : ℕ) (hr : r ≤ n) :
    (p.suffix r hr).tip = p.tip := by
  apply congrArg p.vertex; apply Fin.ext; change n-r+r = n; omega

theorem vertex_mem_foot (p : StemPath G n) (i : Fin (n+1)) (h : 0 < i.val) :
    p.vertex i ∈ p.foot := by
  classical
  cases i using Fin.cases with
  | zero => simp at h
  | succ i => exact mem_image_of_mem _ (mem_univ i)

theorem segment_foot_subset (p : StemPath G n) (o l : ℕ) (fit : o+l ≤ n) :
    (p.segment o l fit).foot ⊆ p.foot := by
  classical
  intro z hz; obtain ⟨i, _, rfl⟩ := mem_image.mp hz
  apply p.vertex_mem_foot (ix o fit i.succ); change 0 < o+(i.val+1); omega

private theorem not_in_prefix (p : StemPath G n) {s : ℕ} (hs : s ≤ n) (i : Fin (n+1))
    (afterS : s < i.val) : p.vertex i ∉ (p.take s hs).vertices := by
  classical
  intro hz; obtain ⟨j, _, e⟩ := mem_image.mp hz
  have eq := congrArg Fin.val (p.vertex.injective e)
  change 0 + j.val = i.val at eq; have := j.isLt; omega

theorem suffix_off_prefix (p : StemPath G n) {s r : ℕ} (hs : s ≤ n) (hr : r ≤ n)
    (order : s ≤ n-r) : Disjoint (p.suffix r hr).foot (p.take s hs).vertices := by
  classical
  apply disjoint_left.mpr; intro z hz; obtain ⟨i, _, rfl⟩ := mem_image.mp hz
  apply p.not_in_prefix hs (ix (n-r) (by omega : n-r+r ≤ n) i.succ)
  change s < n-r+(i.val+1); omega

/-- In the tooth case the tail starts exactly *one* step after the prefix. -/
theorem next_root (p : StemPath G n) {s r : ℕ} (hs : s ≤ n) (hr : r ≤ n)
    (len : s+1+r = n) :
    G.Adj (p.take s hs).tip (p.suffix r hr).root ∧
    (p.suffix r hr).root ∈ p.foot ∧ (p.suffix r hr).root ∉ (p.take s hs).vertices := by
  let i : Fin n := ⟨s, by omega⟩
  have e : ix (n-r) (by omega : n-r+r ≤ n) 0 = i.succ := by
    apply Fin.ext; change n-r+0 = s+1; omega
  change G.Adj (p.vertex (ix 0 (by omega : 0+s ≤ n) (Fin.last s))) (p.vertex _) ∧ _
  have f : ix 0 (by omega : 0+s ≤ n) (Fin.last s) = i.castSucc := by
    apply Fin.ext; change 0+s = s; omega
  exact ⟨by rw [f, e]; exact p.adj i, p.vertex_mem_foot _ (by change 0 < n-r+0; omega),
    p.not_in_prefix hs _ (by change s < n-r+0; omega)⟩

/-- In the naked case the root of the tail is the end of the prefix. -/
theorem same_root (p : StemPath G n) {s r : ℕ} (hs : s ≤ n) (hr : r ≤ n)
    (len : s+r = n) : (p.suffix r hr).root = (p.take s hs).tip := by
  apply congrArg p.vertex; apply Fin.ext; change n-r+0 = 0+s; omega

/-- Taking a suffix is injective within a fixed-prefix fiber provided there is no missing
vertex between the two blocks. In particular this allows both a join and a single edge. -/
theorem eq_of_take_suffix {p q : StemPath G n} {s r : ℕ} (hs : s ≤ n) (hr : r ≤ n)
    (touch : n-r ≤ s+1) (pre : p.take s hs = q.take s hs) (suf : p.suffix r hr = q.suffix r hr) :
    p = q := by
  apply ext; intro j
  by_cases hj : j.val ≤ s
  · let i : Fin (s+1) := ⟨j.val, by omega⟩
    have eq := congrArg (fun a : StemPath G s ↦ a.vertex i) pre
    have e : ix 0 (by omega : 0+s ≤ n) i = j := Fin.ext (Nat.zero_add _)
    change p.vertex (ix 0 _ i) = q.vertex (ix 0 _ i) at eq
    rwa [e] at eq
  · let i : Fin (r+1) := ⟨j.val-(n-r), by have := j.isLt; omega⟩
    have eq := congrArg (fun a : StemPath G r ↦ a.vertex i) suf
    have e : ix (n-r) (by omega : n-r+r ≤ n) i = j := by
      apply Fin.ext; change n-r+(j.val-(n-r)) = j.val; omega
    change p.vertex (ix (n-r) _ i) = q.vertex (ix (n-r) _ i) at eq
    rwa [e] at eq

open Classical in
/-- Cost of deleting all rows hitting a bounded taboo strictly after the pivot. -/
theorem card_dirty_le [∀ x, Fintype (G.neighborSet x)] {D : ℕ} (degree : ∀ x, G.degree x ≤ D) (R : Finset (StemPath G n))
    {v : V} (start : ∀ p ∈ R, p.root = v) (W : Finset V) :
    #(R.filter fun p ↦ ¬ Disjoint p.foot W) ≤ #W * (n * D^(n-1)) := by
  let H := fun z ↦ R.filter fun p ↦ z ∈ p.foot
  have incl : (R.filter fun p ↦ ¬ Disjoint p.foot W) ⊆ W.biUnion H := by
    intro p hp; obtain ⟨hq, hz⟩ := mem_filter.mp hp
    obtain ⟨z, hzf, hzw⟩ := not_disjoint_iff.mp hz
    exact mem_biUnion.mpr ⟨z, hzw, mem_filter.mpr ⟨hq, hzf⟩⟩
  exact (card_le_card incl).trans (card_biUnion_le_card_mul W H _ fun z _ ↦ card_hit_le degree R start z)

end StemPath

variable {V : Type*} {G : SimpleGraph V} {h s r : ℕ}

/-- The common prefix, actually occurring in a supplied row. Only its initial vertex is
permitted to be taboo. Its last vertex (the anchor) is always fresh. -/
structure CleanPrefix (R : Finset (StemPath G h)) (v : V) (W : Finset V) (s : ℕ) where
  pre : StemPath G s
  prefix_root : pre.root = v
  prefix_clean : Disjoint pre.foot W
  anchor_fresh : pre.tip ∉ W
  prefix_occurs : ∃ p ∈ R, ∃ hs : s ≤ h, p.take s hs = pre

private def mkPrefix (R : Finset (StemPath G h)) (v : V) (W : Finset V) {s : ℕ} (hs : s ≤ h)
    (p : StemPath G h) (hp : p ∈ R) (root : p.root = v) (clean : Disjoint p.foot W)
    (fresh : s = 0 → v ∉ W) : CleanPrefix R v W s where
  pre := p.take s hs
  prefix_root := root
  prefix_clean := clean.mono_left (p.segment_foot_subset 0 s _)
  anchor_fresh := by
    by_cases e : s = 0
    · subst s; change p.root ∉ W; rw [root]; exact fresh rfl
    · exact disjoint_left.mp clean ((p.segment_foot_subset 0 s _) ((p.take s hs).tip_mem_foot (Nat.pos_of_ne_zero e)))
  prefix_occurs := ⟨p, hp, hs, rfl⟩

/-- Keep one prefix fiber and forget its prefix without counting any suffix twice. -/
private theorem fixed_prefix [∀ x, Fintype (G.neighborSet x)] {D q : ℕ}
    (degree : ∀ x, G.degree x ≤ D) (R : Finset (StemPath G h)) (v : V) (W : Finset V)
    (hs : s ≤ h) (hr : r ≤ h) (touch : h-r ≤ s+1) (start : ∀ p ∈ R, p.root = v)
    (fresh : s = 0 → v ∉ W) (big : #W * (h*D^(h-1)) + D^s*q < #R) :
    ∃ (A : CleanPrefix R v W s) (Q : Finset (StemPath G r)), q < #Q ∧
      ∀ t ∈ Q, ∃ p ∈ R, Disjoint p.foot W ∧ p.take s hs = A.pre ∧ p.suffix r hr = t := by
  classical
  let good := R.filter fun p ↦ Disjoint p.foot W
  have lost := StemPath.card_dirty_le degree R start W
  have split := card_filter_add_card_filter_not (s := R) (fun p ↦ Disjoint p.foot W)
  have many : D^s*q < #good := by dsimp [good]; omega
  let pre := fun p : StemPath G h ↦ p.take s hs
  let suf := fun p : StemPath G h ↦ p.suffix r hr
  have cnt : #(good.image pre) ≤ D^s := StemPath.card_from_le degree _ (v := v) (by
    intro a ha; obtain ⟨p, hp, rfl⟩ := mem_image.mp ha; exact start p (mem_filter.mp hp).1)
  obtain ⟨a, ha, hb⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (fun p (hp : p ∈ good) ↦ mem_image_of_mem pre hp) ((Nat.mul_le_mul_right q cnt).trans_lt many)
  obtain ⟨p₀, hp₀, rfl⟩ := mem_image.mp ha
  let A := mkPrefix R v W hs p₀ (mem_filter.mp hp₀).1 (start p₀ (mem_filter.mp hp₀).1) (mem_filter.mp hp₀).2 fresh
  let B := good.filter fun p ↦ pre p = pre p₀
  have inj : Set.InjOn suf B := fun p hp p' hp' eq ↦ StemPath.eq_of_take_suffix hs hr touch
    ((mem_filter.mp hp).2.trans (mem_filter.mp hp').2.symm) eq
  refine ⟨A, B.image suf, (card_image_of_injOn inj).symm ▸ hb, ?_⟩
  intro t ht; obtain ⟨p, hp, rfl⟩ := mem_image.mp ht
  obtain ⟨hg, eq⟩ := mem_filter.mp hp
  exact ⟨p, (mem_filter.mp hg).1, (mem_filter.mp hg).2, eq, rfl⟩

/-! ## The two suffix forests -/

/-- A selected tail is literally the final block of a clean input path having the indicated
prefix. The off-root vertices avoid both the taboo and *all* vertices of the prefix. -/
structure TailSpec (R : Finset (StemPath G h)) (Y W : Finset V) (a : StemPath G s)
    (t : StemPath G r) : Prop where
  realized : ∃ p ∈ R, ∃ (hs : s ≤ h) (hr : r ≤ h),
    Disjoint p.foot W ∧ p.take s hs = a ∧ p.suffix r hr = t
  in_Y : t.tip ∈ Y
  clean : Disjoint t.foot W
  off_prefix : Disjoint t.foot a.vertices

private theorem tailSpec_of_row {R : Finset (StemPath G h)} {Y W : Finset V} {a : StemPath G s}
    {t : StemPath G r} (hs : s ≤ h) (hr : r ≤ h) (order : s ≤ h-r) (tips : ∀ p ∈ R, p.tip ∈ Y)
    (lift : ∃ p ∈ R, Disjoint p.foot W ∧ p.take s hs = a ∧ p.suffix r hr = t) : TailSpec R Y W a t := by
  obtain ⟨p, hp, clean, rfl, rfl⟩ := lift
  exact ⟨⟨p, hp, hs, hr, clean, rfl, rfl⟩, (p.suffix_tip r hr).symm ▸ tips p hp,
    clean.mono_left (p.segment_foot_subset _ r _), p.suffix_off_prefix hs hr order⟩

/-- A shared anchor `pre.tip`, `m` private neighbors, and `M` tails for each neighbor.
All `m*M` footprints are pairwise disjoint and avoid every private neighbor. -/
structure Fan (R : Finset (StemPath G h)) (v : V) (Y W : Finset V) (s r m M : ℕ)
    extends CleanPrefix R v W s where
  length_eq : s+1+r = h
  tail_pos : 0 < r
  stem : Fin m ↪ V
  adjacent : ∀ j, G.Adj pre.tip (stem j)
  stem_fresh : ∀ j, stem j ∉ W
  stem_off_prefix : ∀ j, stem j ∉ pre.vertices
  stem_occurs : ∀ j, ∃ t : StemPath G r, t.root = stem j ∧ TailSpec R Y W pre t
  tail : Fin m × Fin M → StemPath G r
  rooted : ∀ i, (tail i).root = stem i.1
  spec : ∀ i, TailSpec R Y W pre (tail i)
  off_stems : ∀ i j, stem j ∉ (tail i).foot
  separated : Pairwise fun i j ↦ Disjoint (tail i).foot (tail j).foot

/-- The naked variant has no tooth edge. The actual anchor `pre.tip` is itself the shared
start of all `M` tails. -/
structure Naked (R : Finset (StemPath G h)) (v : V) (Y W : Finset V) (s r M : ℕ)
    extends CleanPrefix R v W s where
  length_eq : s+r = h
  tail_pos : 0 < r
  tail : Fin M → StemPath G r
  rooted : ∀ i, (tail i).root = pre.tip
  spec : ∀ i, TailSpec R Y W pre (tail i)
  separated : Pairwise fun i j ↦ Disjoint (tail i).foot (tail j).foot

private theorem tips_injective_of_separated {I : Type*} (t : I → StemPath G r) (hr : 0 < r)
    (sep : Pairwise fun i j ↦ Disjoint (t i).foot (t j).foot) : Function.Injective (fun i ↦ (t i).tip) := by
  intro i j eq
  by_contra ne
  have hi := (t i).tip_mem_foot hr
  change (t i).tip = (t j).tip at eq
  rw [eq] at hi
  exact disjoint_left.mp (sep ne) hi ((t j).tip_mem_foot hr)

theorem Fan.tips_injective {R : Finset (StemPath G h)} {v Y W s r m M} (F : Fan R v Y W s r m M) :
    Function.Injective (fun i ↦ (F.tail i).tip) := tips_injective_of_separated _ F.tail_pos F.separated

theorem Naked.tips_injective {R : Finset (StemPath G h)} {v Y W s r M} (F : Naked R v Y W s r M) :
    Function.Injective (fun i ↦ (F.tail i).tip) := tips_injective_of_separated _ F.tail_pos F.separated

theorem TailSpec.tip_fresh {R : Finset (StemPath G h)} {Y W a} {t : StemPath G r}
    (H : TailSpec R Y W (a : StemPath G s) t) (hr : 0 < r) : t.tip ∉ W :=
  disjoint_left.mp H.clean (t.tip_mem_foot hr)

/-- For distinct slots, the *full* paths can meet only if the stem index is the same,
and then only at that common stem. -/
theorem Fan.shared_vertex {R : Finset (StemPath G h)} {v Y W s r m M} (F : Fan R v Y W s r m M)
    {i j : Fin m × Fin M} (ne : i ≠ j) {z : V} (hi : z ∈ (F.tail i).vertices) (hj : z ∈ (F.tail j).vertices) :
    i.1 = j.1 ∧ z = F.stem i.1 := by
  rw [StemPath.mem_vertices_iff, F.rooted] at hi hj
  rcases hi with zi | fi <;> rcases hj with zj | fj
  · exact ⟨F.stem.injective (zi.symm.trans zj), zi⟩
  · exact (F.off_stems j i.1 (zi ▸ fj)).elim
  · exact (F.off_stems i j.1 (zj ▸ fi)).elim
  · exact (disjoint_left.mp (F.separated ne) fi fj).elim

theorem Naked.shared_vertex {R : Finset (StemPath G h)} {v Y W s r M} (F : Naked R v Y W s r M)
    {i j : Fin M} (ne : i ≠ j) {z : V} (hi : z ∈ (F.tail i).vertices) (hj : z ∈ (F.tail j).vertices) :
    z = F.pre.tip := by
  rw [StemPath.mem_vertices_iff, F.rooted] at hi hj
  exact hi.elim id fun fi ↦ hj.elim id fun fj ↦ (disjoint_left.mp (F.separated ne) fi fj).elim

/-- This covers the extreme short-link case `h=r+1`: the fresh anchor is the pivot. -/
theorem CleanPrefix.anchor_eq_pivot {R : Finset (StemPath G h)} {v W} (A : CleanPrefix R v W s)
    (hs : s = 0) : A.pre.tip = v := by subst s; exact A.prefix_root

theorem CleanPrefix.anchor_ne_pivot {R : Finset (StemPath G h)} {v W} (A : CleanPrefix R v W s)
    (hs : 0 < s) : A.pre.tip ≠ v := by
  intro eq
  have e : Fin.last s = 0 := A.pre.vertex.injective (eq.trans A.prefix_root.symm)
  exact hs.ne' (congrArg Fin.val e)

/-- Coefficient of `D^(h-1)` for cleaning all paths, discarding low starts, and charging
up to `m` entire fibers of size `D^r`. The footprint reservation has size `m+m*M*r`. -/
def fanCost (w h r m M : ℕ) : ℕ := w*h + (m + m*M*r)*r + m

def nakedCost (w h r M : ℕ) : ℕ := w*h + M*r*r

variable [∀ x, Fintype (G.neighborSet x)]

/-- Finite, unscaled forest-fan theorem. A cost of order `D^(h-1)` suffices for arbitrary
fixed demands; the bound counts *paths*, not reachable endpoints with multiplicity. -/
theorem fan_of_mass {D m M : ℕ} (degree : ∀ x, G.degree x ≤ D)
    (R : Finset (StemPath G h)) (v : V) (Y W : Finset V) (len : s+1+r = h) (pos : 0 < r)
    (start : ∀ p ∈ R, p.root = v) (tips : ∀ p ∈ R, p.tip ∈ Y) (fresh : s = 0 → v ∉ W)
    (mass : fanCost (#W) h r m M * D^(h-1) < #R) : Nonempty (Fan R v Y W s r m M) := by
  classical
  let L := r * D^(r-1)
  let T := (m + m*M*r)*L
  let q := D*T + m*D^r
  have pow1 : D * D^(r-1) = D^r := by
    rw [← pow_succ']; congr 1; omega
  have pow2 : D^s * D^r = D^(h-1) := by rw [← pow_add]; congr 1; omega
  have big : #W*(h*D^(h-1)) + D^s*q < #R := calc
    _ = #W*h*D^(h-1) + ((m+m*M*r)*r)*(D^s*(D*D^(r-1))) + m*(D^s*D^r) := by dsimp [q, T, L]; ring
    _ = fanCost (#W) h r m M * D^(h-1) := by rw [pow1, pow2]; unfold fanCost; ring
    _ < _ := mass
  have hs : s ≤ h := by omega
  have hr : r ≤ h := by omega
  obtain ⟨A, Q, hQ, lift⟩ := fixed_prefix degree R v W hs hr (by omega) start fresh big
  have cert (t) (ht : t ∈ Q) : TailSpec R Y W A.pre t :=
    tailSpec_of_row hs hr (by omega) tips (lift t ht)
  have link (t) (ht : t ∈ Q) : G.Adj A.pre.tip t.root ∧ t.root ∉ W ∧ t.root ∉ A.pre.vertices := by
    obtain ⟨p, _, clean, ha, et⟩ := lift t ht
    obtain ⟨adj, mem, off⟩ := p.next_root hs hr len
    rw [← ha, ← et]; exact ⟨adj, disjoint_left.mp clean mem, off⟩
  let X := Q.image StemPath.root
  have xs : X ⊆ G.neighborFinset A.pre.tip := by
    intro x hx; obtain ⟨t, ht, rfl⟩ := mem_image.mp hx
    exact (G.mem_neighborFinset ..).mpr (link t ht).1
  have boundX : #X ≤ D := (card_le_card xs).trans (degree _)
  have rootFiber (x) : ∀ p ∈ fiber Q StemPath.root x, p.root = x := fun _ hp ↦ (mem_filter.mp hp).2
  obtain ⟨x, f, hx, hf, off, sep⟩ := select_fan_rows Q X StemPath.root StemPath.foot
    (fun _ ht ↦ mem_image_of_mem _ ht) (fun x _ ↦ StemPath.card_from_le degree _ (rootFiber x))
    (fun p _ ↦ p.card_foot.le) (fun x _ z ↦ StemPath.card_hit_le degree _ (rootFiber x) z)
    (show #X * ((m+m*M*r)*L) + m*D^r < #Q from
      (Nat.add_le_add_right (Nat.mul_le_mul_right T boundX) _).trans_lt hQ)
  have witness (j) : ∃ t ∈ Q, t.root = x j := mem_image.mp (hx j).1
  have info (j) : G.Adj A.pre.tip (x j) ∧ x j ∉ W ∧ x j ∉ A.pre.vertices := by
    obtain ⟨t, ht, e⟩ := witness j; exact e ▸ link t ht
  exact ⟨{ toCleanPrefix := A, length_eq := len, tail_pos := pos, stem := x,
           adjacent := fun j ↦ (info j).1, stem_fresh := fun j ↦ (info j).2.1,
           stem_off_prefix := fun j ↦ (info j).2.2, stem_occurs := fun j ↦ by
             obtain ⟨t, ht, eq⟩ := witness j; exact ⟨t, eq, cert t ht⟩,
           tail := f, rooted := fun i ↦ (mem_filter.mp (hf i)).2,
           spec := fun i ↦ cert _ (mem_filter.mp (hf i)).1, off_stems := off, separated := sep }⟩

/-- Direct naked forest: stop the common prefix one step later and pack from a single root. -/
theorem naked_of_mass {D M : ℕ} (degree : ∀ x, G.degree x ≤ D)
    (R : Finset (StemPath G h)) (v : V) (Y W : Finset V) (len : s+r = h) (pos : 0 < r)
    (start : ∀ p ∈ R, p.root = v) (tips : ∀ p ∈ R, p.tip ∈ Y) (fresh : s = 0 → v ∉ W)
    (mass : nakedCost (#W) h r M * D^(h-1) < #R) : Nonempty (Naked R v Y W s r M) := by
  let q := (M*r)*(r*D^(r-1))
  have e : D^s * D^(r-1) = D^(h-1) := by rw [← pow_add]; congr 1; omega
  have big : #W*(h*D^(h-1)) + D^s*q < #R := calc
    _ = #W*h*D^(h-1) + (M*r*r)*(D^s*D^(r-1)) := by dsimp [q]; ring
    _ = nakedCost (#W) h r M * D^(h-1) := by rw [e]; unfold nakedCost; ring
    _ < _ := mass
  have hs : s ≤ h := by omega
  have hr : r ≤ h := by omega
  obtain ⟨A, Q, hQ, lift⟩ := fixed_prefix degree R v W hs hr (by omega) start fresh big
  have root (t) (ht : t ∈ Q) : t.root = A.pre.tip := by
    obtain ⟨p, _, _, ha, et⟩ := lift t ht; rw [←ha, ←et]; exact p.same_root hs hr len
  obtain ⟨f, hf, _, sep⟩ := select_slots (fun _ : Fin M ↦ Q) StemPath.foot ∅
    (fun _ p _ ↦ p.card_foot.le) (fun _ z ↦ StemPath.card_hit_le degree Q root z) (fun _ ↦ by simpa [q] using hQ)
  exact ⟨{ toCleanPrefix := A, length_eq := len, tail_pos := pos, tail := f,
           rooted := fun i ↦ root _ (hf i), spec := fun i ↦ tailSpec_of_row hs hr (by omega) tips (lift _ (hf i)),
           separated := sep }⟩

/-! ## Density and sufficiently large degree scale -/

/-- An integer-denominator alternative, usable with either finite mass theorem: density
`1/C` and scale `d > C*c*K^(h-1)` imply the required strict mass inequality. -/
theorem mass_of_denominator {c K d h C N : ℕ} (hh : 0 < h)
    (large : C * (c*K^(h-1)) < d) (dense : d^h ≤ C*N) : c*(K*d)^(h-1) < N := by
  have hd : 0 < d := (Nat.zero_le _).trans_lt large
  apply Nat.lt_of_mul_lt_mul_left (a := C)
  calc
    C*(c*(K*d)^(h-1)) = (C*(c*K^(h-1)))*d^(h-1) := by rw [mul_pow]; ring
    _ < d*d^(h-1) := Nat.mul_lt_mul_of_pos_right large (pow_pos hd _)
    _ = d^h := (pow_succ' _ _).symm.trans (congrArg _ (by omega : h-1+1=h))
    _ ≤ _ := dense

private theorem mass_of_density {c K d h N : ℕ} {δ : ℝ} (hh : 0 < h)
    (large : ((c * K^(h-1) : ℕ) : ℝ) < δ*d) (dense : δ*(d : ℝ)^h ≤ N) :
    c*(K*d)^(h-1) < N := by
  have hd : (0 : ℝ) < d := by
    by_contra! hz
    rw [le_antisymm hz (Nat.cast_nonneg d), mul_zero] at large
    exact (Nat.cast_nonneg _).not_gt large
  have e : h-1+1 = h := by omega
  have he : (d : ℝ) * d^(h-1) = d^h := (pow_succ' _ (h-1)).symm.trans (congrArg _ e)
  have cmp : (c : ℝ) * ((K : ℝ)*d)^(h-1) < N := calc
    _ = ((c * K^(h-1) : ℕ) : ℝ) * d^(h-1) := by push_cast; rw [mul_pow]; ring
    _ < (δ*d) * d^(h-1) := mul_lt_mul_of_pos_right large (pow_pos hd _)
    _ = δ*(d : ℝ)^h := by rw [mul_assoc, he]
    _ ≤ _ := dense
  exact_mod_cast cmp

/-- Density version, with an explicit scale test. Here `m,M,W` are fixed demands;
`large` is linear in `d` on the right, independent of the size of the host. If `h=r+1`
the prefix has length zero, so its anchor is `v` and the hypothesis `fresh` is necessary. -/
theorem dense_suffix_fan {K d m M : ℕ} {δ : ℝ} (degree : ∀ x, G.degree x ≤ K*d)
    (R : Finset (StemPath G h)) (v : V) (Y W : Finset V) (pos : 0 < r) (fit : r+1 ≤ h)
    (start : ∀ p ∈ R, p.root = v) (tips : ∀ p ∈ R, p.tip ∈ Y) (fresh : h = r+1 → v ∉ W)
    (large : ((fanCost (#W) h r m M * K^(h-1) : ℕ) : ℝ) < δ*d)
    (dense : δ*(d : ℝ)^h ≤ #R) : Nonempty (Fan R v Y W (h-(r+1)) r m M) :=
  fan_of_mass degree R v Y W (by omega) pos start tips (fun eq ↦ fresh (by omega))
    (mass_of_density (by omega : 0 < h) large dense)

/-- Density version for a naked shared terminal, also permitting `h=r`. -/
theorem dense_naked {K d M : ℕ} {δ : ℝ} (degree : ∀ x, G.degree x ≤ K*d)
    (R : Finset (StemPath G h)) (v : V) (Y W : Finset V) (pos : 0 < r) (fit : r ≤ h)
    (start : ∀ p ∈ R, p.root = v) (tips : ∀ p ∈ R, p.tip ∈ Y) (fresh : h = r → v ∉ W)
    (large : ((nakedCost (#W) h r M * K^(h-1) : ℕ) : ℝ) < δ*d)
    (dense : δ*(d : ℝ)^h ≤ #R) : Nonempty (Naked R v Y W (h-r) r M) :=
  naked_of_mass degree R v Y W (by omega) pos start tips (fun eq ↦ fresh (by omega))
    (mass_of_density (by omega : 0 < h) large dense)

open Classical in
/-- Endpoint input: one actual chosen row for each `y ∈ Y`. The distinct tips ensure that
forming a finset of the rows preserves the entire density lower bound. -/
theorem dense_fan_of_endpoints {K d m M : ℕ} {δ : ℝ} (degree : ∀ x, G.degree x ≤ K*d)
    (v : V) (Y W : Finset V) (p : Y → StemPath G h) (pos : 0 < r) (fit : r+1 ≤ h)
    (start : ∀ y, (p y).root = v) (tips : ∀ y, (p y).tip = y.val) (fresh : h = r+1 → v ∉ W)
    (large : ((fanCost (#W) h r m M * K^(h-1) : ℕ) : ℝ) < δ*d)
    (dense : δ*(d : ℝ)^h ≤ #Y) : Nonempty (Fan (Y.attach.image p) v Y W (h-(r+1)) r m M) := by
  have inj : Function.Injective p := fun a b eq ↦
    Subtype.ext ((tips a).symm.trans ((congrArg StemPath.tip eq).trans (tips b)))
  apply dense_suffix_fan degree _ v Y W pos fit _ _ fresh large
  · simpa only [card_image_of_injective _ inj, card_attach] using dense
  · intro t ht; obtain ⟨y, _, rfl⟩ := mem_image.mp ht; exact start y
  · intro t ht; obtain ⟨y, _, rfl⟩ := mem_image.mp ht; exact (tips y).symm ▸ y.property

universe u

/-- Uniform §4 specialization for `j<k≤2j−3`, with `h=j−2`, `r=k−j`. The threshold is
chosen *before* the host, the family, and the taboo. The selection itself needs no parity
hypotheses (in the odd-link application `j` is even and `k` odd). -/
theorem short_link_fan (j k K w m M : ℕ) (lo : j < k) (hi : k ≤ 2*j-3) {δ : ℝ} (hδ : 0 < δ) :
    ∃ d₀ : ℕ, ∀ {d : ℕ}, d₀ ≤ d → ∀ {V : Type u} (G : SimpleGraph V)
      [_loc : ∀ x, Fintype (G.neighborSet x)] (R : Finset (StemPath G (j-2))) (v : V) (Y W : Finset V),
      (∀ x, G.degree x ≤ K*d) → #W ≤ w → (∀ p ∈ R, p.root = v) → (∀ p ∈ R, p.tip ∈ Y) →
      (j-2 = (k-j)+1 → v ∉ W) → δ*(d : ℝ)^(j-2) ≤ #R →
      Nonempty (Fan R v Y W ((j-2)-((k-j)+1)) (k-j) m M) := by
  let c := fanCost w (j-2) (k-j) m M * K^((j-2)-1)
  obtain ⟨d₀, hd₀⟩ := exists_nat_gt ((c : ℝ) / δ)
  refine ⟨d₀, ?_⟩
  intro d hd V G loc R v Y W deg hw start tips fresh dense
  have c_lt : (c : ℝ) < δ*d := by
    rw [mul_comm]; exact (div_lt_iff₀ hδ).mp (hd₀.trans_le (by exact_mod_cast hd))
  apply dense_suffix_fan deg R v Y W (by omega) (by omega) start tips fresh _ dense
  apply lt_of_le_of_lt _ c_lt
  exact_mod_cast (show fanCost (#W) (j-2) (k-j) m M * K^((j-2)-1) ≤ c by
    dsimp [c, fanCost]; gcongr)

end
end Erdos571.OddBush
