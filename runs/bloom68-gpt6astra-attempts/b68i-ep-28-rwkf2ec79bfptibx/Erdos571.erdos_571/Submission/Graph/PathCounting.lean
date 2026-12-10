import Mathlib

/-!
# Finite simple paths and degree bounds

Paths are *oriented*, exact-length injective tuples. All counts are natural-number
counts. Adjacency-preserving maps below need not preserve nonedges.
-/

namespace Erdos571Proof

open Finset

variable {V U : Type*}

/-- An oriented simple path of length `r`, including both endpoints. -/
@[ext]
structure Path (G : SimpleGraph V) (r : ℕ) where
  vertex : Fin (r + 1) → V
  injective : Function.Injective vertex
  adjacent : ∀ i : Fin r, G.Adj (vertex i.castSucc) (vertex i.succ)

namespace Path

variable {G : SimpleGraph V} {r : ℕ}

instance : CoeFun (Path G r) (fun _ => Fin (r + 1) → V) := ⟨Path.vertex⟩

noncomputable instance [Fintype V] : Fintype (Path G r) :=
  Fintype.ofInjective Path.vertex (fun _ _ h => Path.ext h)

/-- The length is an index, not a separately imposed predicate. -/
def length (_ : Path G r) : ℕ := r

def start (p : Path G r) : V := p 0

def finish (p : Path G r) : V := p (Fin.last r)

/-- The one-vertex path. -/
def single (a : V) : Path G 0 where
  vertex := fun _ => a
  injective := by
    intro i j _
    apply Fin.ext
    omega
  adjacent := Fin.elim0

@[simp] theorem single_start (a : V) : (single (G := G) a).start = a := rfl
@[simp] theorem single_finish (a : V) : (single (G := G) a).finish = a := rfl

/-- Reversal is an involution on exact-length simple paths. -/
def reverse (p : Path G r) : Path G r where
  vertex i := p i.rev
  injective := p.injective.comp Fin.rev_injective
  adjacent i := by
    simpa only [Fin.rev_castSucc, Fin.rev_succ] using (p.adjacent i.rev).symm

@[simp] theorem reverse_apply (p : Path G r) (i : Fin (r + 1)) :
    p.reverse i = p i.rev := rfl

@[simp] theorem reverse_reverse (p : Path G r) : p.reverse.reverse = p := by
  ext i
  simp

@[simp] theorem reverse_start (p : Path G r) : p.reverse.start = p.finish := by
  simp [start, finish]

@[simp] theorem reverse_finish (p : Path G r) : p.reverse.finish = p.start := by
  simp [start, finish]

def reverseEquiv : Path G r ≃ Path G r where
  toFun := reverse
  invFun := reverse
  left_inv := reverse_reverse
  right_inv := reverse_reverse

/-- A contiguous subpath, with arbitrary offset and length. -/
def subpath (p : Path G r) (offset len : ℕ) (h : offset + len ≤ r) : Path G len where
  vertex i := p ⟨offset + i.val, by omega⟩
  injective := by
    intro i j hij
    have he := congrArg Fin.val (p.injective hij)
    apply Fin.ext
    simpa using Nat.add_left_cancel he
  adjacent i := by
    have hi := p.adjacent ⟨offset + i.val, by omega⟩
    exact hi

@[simp] theorem subpath_apply (p : Path G r) (offset len : ℕ) (h : offset + len ≤ r)
    (i : Fin (len + 1)) :
    p.subpath offset len h i = p ⟨offset + i.val, by omega⟩ := rfl

@[simp] theorem subpath_start (p : Path G r) (offset len : ℕ) (h : offset + len ≤ r) :
    (p.subpath offset len h).start = p ⟨offset, by omega⟩ := by
  simp [start]

@[simp] theorem subpath_finish (p : Path G r) (offset len : ℕ) (h : offset + len ≤ r) :
    (p.subpath offset len h).finish = p ⟨offset + len, by omega⟩ := rfl

/-- Delete the first vertex. -/
def tail (p : Path G (r + 1)) : Path G r where
  vertex i := p i.succ
  injective := p.injective.comp (Fin.succ_injective _)
  adjacent i := p.adjacent i.succ

/-- Delete the last vertex. -/
def init (p : Path G (r + 1)) : Path G r where
  vertex i := p i.castSucc
  injective := p.injective.comp (Fin.castSucc_injective _)
  adjacent i := p.adjacent i.castSucc

@[simp] theorem tail_apply (p : Path G (r + 1)) (i : Fin (r + 1)) :
    p.tail i = p i.succ := rfl

@[simp] theorem init_apply (p : Path G (r + 1)) (i : Fin (r + 1)) :
    p.init i = p i.castSucc := rfl

@[simp] theorem init_start (p : Path G (r + 1)) : p.init.start = p.start := rfl
@[simp] theorem tail_finish (p : Path G (r + 1)) : p.tail.finish = p.finish := rfl

theorem start_adj_tail_start (p : Path G (r + 1)) : G.Adj p.start p.tail.start :=
  p.adjacent 0

theorem ext_start_tail {p q : Path G (r + 1)} (hs : p.start = q.start)
    (ht : p.tail = q.tail) : p = q := by
  ext i
  cases i using Fin.cases with
  | zero => exact hs
  | succ i => exact congrArg (fun t : Path G r => t i) ht

theorem ext_init_finish {p q : Path G (r + 1)} (hi : p.init = q.init)
    (hf : p.finish = q.finish) : p = q := by
  ext i
  cases i using Fin.lastCases with
  | last => exact hf
  | cast i => exact congrArg (fun t : Path G r => t i) hi

/-- Membership in the vertex set, without requiring decidable equality. -/
def Contains (p : Path G r) (v : V) : Prop := ∃ i, p i = v

/-- All vertices, endpoints included, avoid `Z`. -/
def Avoids (p : Path G r) (Z : Finset V) : Prop := ∀ i, p i ∉ Z

instance [DecidableEq V] (p : Path G r) (v : V) : Decidable (p.Contains v) :=
  inferInstanceAs (Decidable (∃ i, p i = v))

instance [DecidableEq V] (p : Path G r) (Z : Finset V) : Decidable (p.Avoids Z) :=
  inferInstanceAs (Decidable (∀ i, p i ∉ Z))

noncomputable def support (p : Path G r) : Finset V := by
  classical
  exact univ.image p.vertex

@[simp] theorem mem_support (p : Path G r) (v : V) : v ∈ p.support ↔ p.Contains v := by
  classical
  simp [support, Contains]

@[simp] theorem card_support (p : Path G r) : p.support.card = r + 1 := by
  classical
  simp [support, card_image_of_injective _ p.injective]

@[simp] theorem start_mem_support (p : Path G r) : p.start ∈ p.support :=
  (p.mem_support _).2 ⟨0, rfl⟩

@[simp] theorem finish_mem_support (p : Path G r) : p.finish ∈ p.support :=
  (p.mem_support _).2 ⟨Fin.last r, rfl⟩

theorem avoids_iff_disjoint (p : Path G r) (Z : Finset V) :
    p.Avoids Z ↔ Disjoint p.support Z := by
  classical
  simp only [Avoids, Finset.disjoint_left, mem_support, Contains]
  aesop

@[simp] theorem avoids_empty (p : Path G r) : p.Avoids ∅ := by
  simp [Avoids]

@[simp] theorem avoids_union [DecidableEq V] (p : Path G r) (Z B : Finset V) :
    p.Avoids (Z ∪ B) ↔ p.Avoids Z ∧ p.Avoids B := by
  classical
  simp only [Avoids, mem_union, not_or, forall_and]

theorem subpath_avoids (p : Path G r) {Z : Finset V} (hp : p.Avoids Z)
    (offset len : ℕ) (h : offset + len ≤ r) : (p.subpath offset len h).Avoids Z :=
  fun _i => hp _

theorem tail_avoids (p : Path G (r + 1)) {Z : Finset V} (hp : p.Avoids Z) :
    p.tail.Avoids Z := fun _i => hp _

@[simp] theorem reverse_avoids (p : Path G r) (Z : Finset V) :
    p.reverse.Avoids Z ↔ p.Avoids Z := by
  constructor
  · intro h i
    simpa using h i.rev
  · intro h i
    exact h i.rev

/-- Extend at the end by a fresh neighbor. -/
def snoc (p : Path G r) (w : V) (ha : G.Adj p.finish w)
    (hw : ¬ p.Contains w) : Path G (r + 1) where
  vertex := Fin.snoc p.vertex w
  injective := Fin.snoc_injective_iff.mpr ⟨p.injective, hw⟩
  adjacent i := by
    cases i using Fin.lastCases with
    | last => simpa [finish] using ha
    | cast i => simpa only [Fin.succ_castSucc, Fin.snoc_castSucc] using p.adjacent i

@[simp] theorem snoc_init (p : Path G r) (w : V) (ha : G.Adj p.finish w)
    (hw : ¬ p.Contains w) : (p.snoc w ha hw).init = p := by
  ext i
  simp [snoc]

@[simp] theorem snoc_finish (p : Path G r) (w : V) (ha : G.Adj p.finish w)
    (hw : ¬ p.Contains w) : (p.snoc w ha hw).finish = w := by
  simp [finish, snoc]

@[simp] theorem snoc_start (p : Path G r) (w : V) (ha : G.Adj p.finish w)
    (hw : ¬ p.Contains w) : (p.snoc w ha hw).start = p.start := by
  have := init_start (p.snoc w ha hw)
  simpa using this.symm

/-- Transport along an injective, adjacency-preserving vertex map. -/
def map {H : SimpleGraph U} (f : V ↪ U) (hf : ∀ {a b}, G.Adj a b → H.Adj (f a) (f b))
    (p : Path G r) : Path H r where
  vertex i := f (p i)
  injective := f.injective.comp p.injective
  adjacent i := hf (p.adjacent i)

@[simp] theorem map_start {H : SimpleGraph U} (f : V ↪ U)
    (hf : ∀ {a b}, G.Adj a b → H.Adj (f a) (f b)) (p : Path G r) :
    (p.map f hf).start = f p.start := rfl

@[simp] theorem map_finish {H : SimpleGraph U} (f : V ↪ U)
    (hf : ∀ {a b}, G.Adj a b → H.Adj (f a) (f b)) (p : Path G r) :
    (p.map f hf).finish = f p.finish := rfl

end Path

section Counting

variable [Fintype V] (G : SimpleGraph V)

/-- All oriented length-`r` simple paths with a prescribed start. -/
noncomputable def pathsFrom (r : ℕ) (a : V) : Finset (Path G r) := by
  classical
  exact univ.filter (fun p => p.start = a)

/-- Paths from `a` into `W`, avoiding every vertex of `Z`. -/
noncomputable def paths (r : ℕ) (a : V) (W Z : Finset V) : Finset (Path G r) := by
  classical
  exact (pathsFrom G r a).filter (fun p => p.finish ∈ W ∧ p.Avoids Z)

@[simp] theorem mem_pathsFrom {r : ℕ} {a : V} {p : Path G r} :
    p ∈ pathsFrom G r a ↔ p.start = a := by
  classical
  simp [pathsFrom]

@[simp] theorem mem_paths {r : ℕ} {a : V} {W Z : Finset V} {p : Path G r} :
    p ∈ paths G r a W Z ↔ p.start = a ∧ p.finish ∈ W ∧ p.Avoids Z := by
  classical
  simp [paths]

@[simp] theorem paths_univ_empty (r : ℕ) (a : V) :
    paths G r a univ ∅ = pathsFrom G r a := by
  classical
  ext p
  simp

@[simp] theorem pathsFrom_zero (a : V) : pathsFrom G 0 a = {Path.single a} := by
  classical
  ext p
  simp only [mem_pathsFrom, mem_singleton]
  constructor
  · intro h
    ext i
    have : i = 0 := by apply Fin.ext; omega
    simpa [this, Path.start, Path.single] using h
  · rintro rfl
    rfl


variable [DecidableEq V] [DecidableRel G.Adj]

/-- Count a family by its first edge and its tails. This form is useful for
recursive cleaning, since `S` and the permitted tail families are arbitrary. -/
theorem card_paths_succ_le_sum_tails {r : ℕ} {a : V}
    (S : Finset (Path G (r + 1))) (T : V → Finset (Path G r))
    (hs : ∀ p ∈ S, p.start = a)
    (ht : ∀ p ∈ S, p.tail ∈ T p.tail.start) :
    S.card ≤ ∑ b ∈ G.neighborFinset a, (T b).card := by
  classical
  have hm : ∀ p ∈ S, p.tail.start ∈ G.neighborFinset a := by
    intro p hp
    simpa only [SimpleGraph.mem_neighborFinset, ← hs p hp] using p.start_adj_tail_start
  rw [Finset.card_eq_sum_card_fiberwise hm]
  apply sum_le_sum
  intro b hb
  apply card_le_card_of_injOn Path.tail
  · intro p hp
    obtain ⟨hp, he⟩ := mem_filter.mp hp
    change p.tail ∈ T b
    simpa only [he] using ht p hp
  · intro p hp q hq he
    exact Path.ext_start_tail ((hs p (mem_filter.mp hp).1).trans
      (hs q (mem_filter.mp hq).1).symm) he

/-- Maximum degree bounds the number of simple paths from a fixed vertex. -/
theorem card_pathsFrom_le {Δ : ℕ} (hΔ : ∀ v, G.degree v ≤ Δ) (r : ℕ) (a : V) :
    (pathsFrom G r a).card ≤ Δ ^ r := by
  classical
  induction r generalizing a with
  | zero => simp
  | succ r ih =>
    calc
      (pathsFrom G (r + 1) a).card ≤
          ∑ b ∈ G.neighborFinset a, (pathsFrom G r b).card :=
        card_paths_succ_le_sum_tails G _ (pathsFrom G r)
          (fun _ hp => (mem_pathsFrom G).mp hp) (by intros; simp)
      _ ≤ ∑ _b ∈ G.neighborFinset a, Δ ^ r := sum_le_sum (fun b _ => ih b)
      _ = G.degree a * Δ ^ r := by simp [SimpleGraph.card_neighborFinset_eq_degree]
      _ ≤ Δ * Δ ^ r := Nat.mul_le_mul_right _ (hΔ a)
      _ = Δ ^ (r + 1) := by rw [pow_succ']

/-- The same upper bound for an arbitrary subfamily with prescribed start. -/
theorem card_pathFamily_le {Δ r : ℕ} (hΔ : ∀ v, G.degree v ≤ Δ)
    (S : Finset (Path G r)) (a : V) (hs : ∀ p ∈ S, p.start = a) :
    S.card ≤ Δ ^ r :=
  (card_le_card (fun p hp => (mem_pathsFrom G).mpr (hs p hp))).trans
    (card_pathsFrom_le G hΔ r a)

/-- Fixing any positive position removes one neighbor choice. -/
theorem card_paths_position_le {Δ r : ℕ} (hΔ : ∀ v, G.degree v ≤ Δ)
    (a w : V) (k : Fin r) :
    ((pathsFrom G r a).filter (fun p => p k.succ = w)).card ≤ Δ ^ (r - 1) := by
  classical
  let L (p : Path G r) : Path G k.val := p.subpath 0 k.val (by omega)
  let R (p : Path G r) : Path G (r - (k.val + 1)) :=
    p.subpath (k.val + 1) (r - (k.val + 1)) (by omega)
  have hc : ((pathsFrom G r a).filter (fun p => p k.succ = w)).card ≤
      ((pathsFrom G k.val a) ×ˢ (pathsFrom G (r - (k.val + 1)) w)).card := by
    apply card_le_card_of_injOn (fun p => (L p, R p))
    · intro p hp
      obtain ⟨hp, hw⟩ := mem_filter.mp hp
      change (L p, R p) ∈ (pathsFrom G k.val a) ×ˢ _
      rw [mem_product, mem_pathsFrom, mem_pathsFrom]
      constructor
      · simpa [L, Path.start] using (mem_pathsFrom G).mp hp
      · exact hw
    · intro p hp q hq he
      have hl : L p = L q := congrArg Prod.fst he
      have hr : R p = R q := congrArg Prod.snd he
      ext i
      by_cases hi : i.val ≤ k.val
      · have hv := congrArg (fun t : Path G k.val => t ⟨i.val, by omega⟩) hl
        simpa only [L, Path.subpath_apply, Nat.zero_add, Fin.eta] using hv
      · have hv := congrArg
          (fun t : Path G (r - (k.val + 1)) => t ⟨i.val - (k.val + 1), by omega⟩) hr
        simpa only [R, Path.subpath_apply, Nat.add_sub_of_le (by omega : k.val + 1 ≤ i.val)]
          using hv
  calc
    _ ≤ (pathsFrom G k.val a).card * (pathsFrom G (r - (k.val + 1)) w).card := by
      simpa only [card_product] using hc
    _ ≤ Δ ^ k.val * Δ ^ (r - (k.val + 1)) :=
      Nat.mul_le_mul (card_pathsFrom_le G hΔ _ _) (card_pathsFrom_le G hΔ _ _)
    _ = Δ ^ (r - 1) := by rw [← pow_add]; congr 1; omega

/-- Through a *different* fixed vertex: at most `r * Δ^(r-1)` paths.
The statement also covers length zero, when the family is empty. -/
theorem card_paths_through_le {Δ : ℕ} (hΔ : ∀ v, G.degree v ≤ Δ)
    (r : ℕ) {a w : V} (haw : a ≠ w) :
    ((pathsFrom G r a).filter (fun p => p.Contains w)).card ≤ r * Δ ^ (r - 1) := by
  classical
  let F (i : Fin r) := (pathsFrom G r a).filter (fun p => p i.succ = w)
  have hs : (pathsFrom G r a).filter (fun p => p.Contains w) ⊆ univ.biUnion F := by
    intro p hp
    obtain ⟨hp, i, hi⟩ := mem_filter.mp hp
    cases i using Fin.cases with
    | zero => exact (haw (((mem_pathsFrom G).mp hp).symm.trans hi)).elim
    | succ i => exact mem_biUnion.mpr ⟨i, mem_univ _, mem_filter.mpr ⟨hp, hi⟩⟩
  calc
    _ ≤ (univ.biUnion F).card := card_le_card hs
    _ ≤ ∑ i : Fin r, (F i).card := card_biUnion_le
    _ ≤ ∑ _i : Fin r, Δ ^ (r - 1) :=
      sum_le_sum (fun i _ => card_paths_position_le G hΔ a w i)
    _ = r * Δ ^ (r - 1) := by simp

/-- The union bound for deletion of an arbitrary forbidden vertex set. -/
theorem card_paths_meeting_le {Δ : ℕ} (hΔ : ∀ v, G.degree v ≤ Δ)
    (r : ℕ) {a : V} (Z : Finset V) (ha : a ∉ Z) :
    ((pathsFrom G r a).filter (fun p => ¬ p.Avoids Z)).card ≤
      Z.card * r * Δ ^ (r - 1) := by
  classical
  let F (w : V) := (pathsFrom G r a).filter (fun p => p.Contains w)
  have hs : (pathsFrom G r a).filter (fun p => ¬ p.Avoids Z) ⊆ Z.biUnion F := by
    intro p hp
    obtain ⟨hp, hz⟩ := mem_filter.mp hp
    obtain ⟨i, hi⟩ := not_forall.mp hz
    exact mem_biUnion.mpr ⟨p i, Classical.not_not.mp hi,
      mem_filter.mpr ⟨hp, i, rfl⟩⟩
  calc
    _ ≤ (Z.biUnion F).card := card_le_card hs
    _ ≤ ∑ w ∈ Z, (F w).card := card_biUnion_le
    _ ≤ ∑ _w ∈ Z, r * Δ ^ (r - 1) := by
      apply sum_le_sum
      intro w hw
      exact card_paths_through_le G hΔ r (fun he => ha (he.symm ▸ hw))
    _ = Z.card * r * Δ ^ (r - 1) := by simp [Nat.mul_assoc]

/-- Deleting `Z` from any family starting outside `Z` loses at most the
stated number of paths; no closure property of the family is required. -/
theorem card_pathFamily_le_avoiding_add {Δ r : ℕ} (hΔ : ∀ v, G.degree v ≤ Δ)
    (S : Finset (Path G r)) {a : V} (hs : ∀ p ∈ S, p.start = a)
    (Z : Finset V) (ha : a ∉ Z) :
    S.card ≤ (S.filter (fun p => p.Avoids Z)).card + Z.card * r * Δ ^ (r - 1) := by
  classical
  have hb : (S.filter (fun p => ¬ p.Avoids Z)).card ≤ Z.card * r * Δ ^ (r - 1) := by
    apply le_trans (card_le_card ?_) (card_paths_meeting_le G hΔ r Z ha)
    intro p hp
    obtain ⟨hp, hz⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨(mem_pathsFrom G).mpr (hs p hp), hz⟩
  have he := card_filter_add_card_filter_not (s := S) (fun p => p.Avoids Z)
  omega

/-- A convenient localized version of the forbidden-set deletion bound. -/
theorem card_paths_le_delete_add {Δ r : ℕ} (hΔ : ∀ v, G.degree v ≤ Δ)
    (a : V) (W Z B : Finset V) (ha : a ∉ B) :
    (paths G r a W Z).card ≤ (paths G r a W (Z ∪ B)).card +
      B.card * r * Δ ^ (r - 1) := by
  classical
  have h := card_pathFamily_le_avoiding_add G hΔ (paths G r a W Z)
    (fun p hp => ((mem_paths G).mp hp).1) B ha
  have he : (paths G r a W Z).filter (fun p => p.Avoids B) =
      paths G r a W (Z ∪ B) := by
    ext p
    simp only [mem_filter, mem_paths, Path.avoids_union]
    tauto
  simpa only [he] using h



/-- Fresh choices for extending a path at its last vertex. -/
noncomputable def freshNeighbors {r : ℕ} (p : Path G r) : Finset V :=
  G.neighborFinset p.finish \ p.support

@[simp] theorem mem_freshNeighbors {r : ℕ} (p : Path G r) (w : V) :
    w ∈ freshNeighbors G p ↔ G.Adj p.finish w ∧ ¬ p.Contains w := by
  simp [freshNeighbors]

/-- At most `r` neighbors of the endpoint have already been used: the
endpoint itself is not its own neighbor. -/
theorem degree_sub_length_le_freshNeighbors {r : ℕ} (p : Path G r) :
    G.degree p.finish - r ≤ (freshNeighbors G p).card := by
  classical
  have he : G.neighborFinset p.finish \ (p.support.erase p.finish) = freshNeighbors G p := by
    ext w
    simp only [mem_sdiff, SimpleGraph.mem_neighborFinset, mem_erase, freshNeighbors]
    constructor
    · rintro ⟨ha, hn⟩
      exact ⟨ha, fun hw => hn ⟨ha.ne.symm, hw⟩⟩
    · rintro ⟨ha, hn⟩
      exact ⟨ha, fun hw => hn hw.2⟩
  have hc : (p.support.erase p.finish).card = r := by
    rw [card_erase_of_mem p.finish_mem_support, p.card_support]
    omega
  have hh := card_le_card_sdiff_add_card (s := G.neighborFinset p.finish)
    (t := p.support.erase p.finish)
  rw [he, hc, SimpleGraph.card_neighborFinset_eq_degree] at hh
  omega

/-- The extension recurrence, retaining a fixed initial vertex. -/
theorem mul_card_pathsFrom_le_succ {d r : ℕ} (hd : ∀ v, d ≤ G.degree v) (a : V) :
    (pathsFrom G r a).card * (d - r) ≤ (pathsFrom G (r + 1) a).card := by
  classical
  have hm : ∀ q ∈ pathsFrom G (r + 1) a, q.init ∈ pathsFrom G r a := by
    intro q hq
    simpa using hq
  rw [card_eq_sum_card_fiberwise hm]
  calc
    (pathsFrom G r a).card * (d - r) = ∑ _p ∈ pathsFrom G r a, (d - r) := by simp
    _ ≤ ∑ p ∈ pathsFrom G r a, ((pathsFrom G (r + 1) a).filter
        (fun q => q.init = p)).card := by
      apply sum_le_sum
      intro p hp
      have hc : (freshNeighbors G p).card ≤
          ((pathsFrom G (r + 1) a).filter (fun q => q.init = p)).card := by
        let f : (freshNeighbors G p) →
            ↥((pathsFrom G (r + 1) a).filter (fun q => q.init = p)) := fun w =>
          ⟨p.snoc w ((mem_freshNeighbors G p w).mp w.property).1
            ((mem_freshNeighbors G p w).mp w.property).2, by
              simpa using hp⟩
        apply card_le_card_of_injective (f := f)
        intro w u he
        apply Subtype.ext
        have hh := congrArg (fun q => q.val.finish) he
        simpa only [f, Path.snoc_finish] using hh
      exact (Nat.sub_le_sub_right (hd p.finish) r).trans
        ((degree_sub_length_le_freshNeighbors G p).trans hc)

/-- Minimum degree gives the uniform greedy lower count from every start. -/
theorem pow_sub_le_card_pathsFrom {d : ℕ} (hd : ∀ v, d ≤ G.degree v)
    (r : ℕ) (a : V) :
    (d - r) ^ r ≤ (pathsFrom G r a).card := by
  classical
  induction r with
  | zero => simp
  | succ r ih =>
    calc
      (d - (r + 1)) ^ (r + 1) = (d - (r + 1)) ^ r * (d - (r + 1)) := pow_succ _ _
      _ ≤ (d - r) ^ r * (d - r) := Nat.mul_le_mul
        (Nat.pow_le_pow_left (Nat.sub_le_sub_left (by omega : r ≤ r + 1) d) r)
        (Nat.sub_le_sub_left (by omega : r ≤ r + 1) d)
      _ ≤ (pathsFrom G r a).card * (d - r) := Nat.mul_le_mul_right _ ih
      _ ≤ (pathsFrom G (r + 1) a).card := mul_card_pathsFrom_le_succ G hd a

/-- The total number of oriented length-`r` simple paths is at least
`|V| * (d-r)^r` under the minimum-degree hypothesis. -/
theorem mul_pow_sub_le_card_paths {d : ℕ} (hd : ∀ v, d ≤ G.degree v) (r : ℕ) :
    Fintype.card V * (d - r) ^ r ≤ Fintype.card (Path G r) := by
  classical
  have he : Fintype.card (Path G r) = ∑ a : V, (pathsFrom G r a).card := by
    calc
      _ = ∑ a : V, (univ.filter (fun p : Path G r => p.start = a)).card :=
        card_eq_sum_card_fiberwise (fun _ _ => mem_univ _)
      _ = _ := by
        apply sum_congr rfl
        intro a _
        congr 1
        ext p
        simp
  rw [he]
  calc
    Fintype.card V * (d - r) ^ r = ∑ _a : V, (d - r) ^ r := by simp
    _ ≤ _ := sum_le_sum (fun a _ => pow_sub_le_card_pathsFrom G hd r a)

/-- Reversal exchanges the endpoint conditions and preserves avoidance. -/
def reversePathsEquiv (r : ℕ) (a b : V) (Z : Finset V) :
    ↥(paths G r a {b} Z) ≃ ↥(paths G r b {a} Z) where
  toFun p := ⟨p.val.reverse, by
    have hp := (mem_paths G).mp p.property
    simpa using And.intro (by simpa using hp.2.1) (And.intro hp.1 hp.2.2)⟩
  invFun p := ⟨p.val.reverse, by
    have hp := (mem_paths G).mp p.property
    simpa using And.intro (by simpa using hp.2.1) (And.intro hp.1 hp.2.2)⟩
  left_inv p := by apply Subtype.ext; exact p.val.reverse_reverse
  right_inv p := by apply Subtype.ext; exact p.val.reverse_reverse

omit [DecidableEq V] [DecidableRel G.Adj] in
theorem card_paths_reverse (r : ℕ) (a b : V) (Z : Finset V) :
    (paths G r a {b} Z).card = (paths G r b {a} Z).card := by
  simpa only [Fintype.card_coe] using Fintype.card_congr (reversePathsEquiv G r a b Z)

end Counting

namespace Path

/-- A path is determined by an initial segment and its complementary terminal
segment (which share their joining vertex). -/
theorem ext_initial_terminal {G : SimpleGraph V} {r h : ℕ} (hh : h ≤ r)
    {p q : Path G r}
    (hi : p.subpath 0 (r - h) (by omega) = q.subpath 0 (r - h) (by omega))
    (ht : p.subpath (r - h) h (by omega) = q.subpath (r - h) h (by omega)) : p = q := by
  ext i
  by_cases hil : i.val ≤ r - h
  · have he := congrArg (fun t : Path G (r - h) => t ⟨i.val, by omega⟩) hi
    simpa only [subpath_apply, Nat.zero_add, Fin.eta] using he
  · have he := congrArg (fun t : Path G h => t ⟨i.val - (r - h), by omega⟩) ht
    simpa only [subpath_apply, Nat.add_sub_of_le (by omega : r - h ≤ i.val)] using he

end Path

section Localization

variable [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

omit [DecidableEq V] [DecidableRel G.Adj] in
/-- Separate the count by terminal vertex. -/
theorem card_paths_eq_sum_endpoints (r : ℕ) (a : V) (W Z : Finset V) :
    (paths G r a W Z).card = ∑ b ∈ W, (paths G r a {b} Z).card := by
  classical
  calc
    _ = ∑ b ∈ W, ((paths G r a W Z).filter (fun p => p.finish = b)).card :=
      card_eq_sum_card_fiberwise (fun p hp => ((mem_paths G).mp hp).2.1)
    _ = _ := by
      apply sum_congr rfl
      intro b hb
      congr 1
      ext p
      simp only [mem_filter, mem_paths, mem_singleton]
      aesop

omit [DecidableEq V] [DecidableRel G.Adj] in
/-- Distinct endpoints give disjoint families of paths. -/
theorem mul_card_endpoints_le_card_paths (r M : ℕ) (a : V) (W Z : Finset V)
    (hM : ∀ b ∈ W, M ≤ (paths G r a {b} Z).card) :
    M * W.card ≤ (paths G r a W Z).card := by
  classical
  rw [card_paths_eq_sum_endpoints]
  calc
    _ = ∑ _b ∈ W, M := by simp [Nat.mul_comm]
    _ ≤ _ := sum_le_sum hM

omit [DecidableEq V] [DecidableRel G.Adj] in
theorem paths_mono_endpoints {r : ℕ} {a : V} {W W' Z : Finset V} (hW : W ⊆ W') :
    paths G r a W Z ⊆ paths G r a W' Z := by
  intro p hp
  obtain ⟨hs, he, hz⟩ := (mem_paths G).mp hp
  exact (mem_paths G).mpr ⟨hs, hW he, hz⟩

/-- Localization by pigeonholing the initial segment. The returned initial
segment itself avoids `Z`; its endpoint starts more than `M` distinct suffixes.
No internal-disjointness assumption on the original paths is used. -/
theorem exists_rich_suffix {Δ r h M : ℕ} (hdeg : ∀ v, G.degree v ≤ Δ) (hh : h ≤ r)
    (a : V) (W Z : Finset V)
    (hmany : Δ ^ (r - h) * M < (paths G r a W Z).card) :
    ∃ P : Path G (r - h), P.start = a ∧ P.Avoids Z ∧
      M < (paths G h P.finish W Z).card := by
  classical
  let I (p : Path G r) := p.subpath 0 (r - h) (by omega)
  let T (p : Path G r) := p.subpath (r - h) h (by omega)
  have hm : ∀ p ∈ paths G r a W Z, I p ∈ pathsFrom G (r - h) a := by
    intro p hp
    apply (mem_pathsFrom G).mpr
    simpa [I, Path.start] using ((mem_paths G).mp hp).1
  have hlarge : (pathsFrom G (r - h) a).card * M < (paths G r a W Z).card :=
    lt_of_le_of_lt (Nat.mul_le_mul_right M (card_pathsFrom_le G hdeg _ _)) hmany
  obtain ⟨P, hP, hPM⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to hm hlarge
  have hbound : ((paths G r a W Z).filter (fun p => I p = P)).card ≤
      (paths G h P.finish W Z).card := by
    apply card_le_card_of_injOn T
    · intro p hp
      obtain ⟨hp, hi⟩ := mem_filter.mp hp
      obtain ⟨hs, he, hz⟩ := (mem_paths G).mp hp
      apply (mem_paths G).mpr
      refine ⟨?_, ?_, p.subpath_avoids hz _ _ _⟩
      · have hif := congrArg Path.finish hi
        simpa [I, T, Path.start, Path.finish] using hif
      · simpa [T, Path.finish, Fin.last, Nat.sub_add_cancel hh] using he
    · intro p hp q hq he
      exact Path.ext_initial_terminal hh ((mem_filter.mp hp).2.trans
        (mem_filter.mp hq).2.symm) he
  obtain ⟨p, hp⟩ := card_pos.mp (lt_of_le_of_lt (Nat.zero_le M) hPM)
  have hpZ := ((mem_paths G).mp (mem_filter.mp hp).1).2.2
  have hPZ : P.Avoids Z := by
    rw [← (mem_filter.mp hp).2]
    exact p.subpath_avoids hpZ _ _ _
  exact ⟨P, (mem_pathsFrom G).mp hP, hPZ, hPM.trans_le hbound⟩

end Localization
end Erdos571Proof
