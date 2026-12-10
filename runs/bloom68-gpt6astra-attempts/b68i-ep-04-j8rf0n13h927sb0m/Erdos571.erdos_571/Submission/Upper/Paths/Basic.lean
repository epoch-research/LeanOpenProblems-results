import Mathlib

/-!
# Finite ordered walks and simple paths

`Paths.Path G k` is an injective function `Fin (k + 1) → V` with adjacent
consecutive values. Length always means number of edges. The finite instances do
not require a decidable adjacency relation; the enumeration is noncomputable.

Subpaths include their two endpoints. `internal` excludes both endpoints (also
for length zero). No identification of a path with its reversal is made.
-/

set_option backward.isDefEq.respectTransparency false

namespace Erdos571Proof.Paths

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {k l : ℕ}

/-- An ordered walk of exactly `k` edges. -/
structure Walk (G : SimpleGraph V) (k : ℕ) where
  vertex : Fin (k + 1) → V
  consecutive : ∀ i : Fin k, G.Adj (vertex i.castSucc) (vertex i.succ)

/-- A simple ordered path of exactly `k` edges. -/
structure Path (G : SimpleGraph V) (k : ℕ) extends Walk G k where
  injective : Function.Injective vertex

instance : CoeFun (Walk G k) (fun _ => Fin (k + 1) → V) := ⟨Walk.vertex⟩
instance : CoeFun (Path G k) (fun _ => Fin (k + 1) → V) := ⟨fun p => p.vertex⟩

@[ext] theorem Walk.ext {p q : Walk G k} (h : ∀ i, p i = q i) : p = q := by
  cases p; cases q; simp_all [funext_iff]

@[ext] theorem Path.ext {p q : Path G k} (h : ∀ i, p i = q i) : p = q := by
  cases p; cases q
  congr 1
  exact Walk.ext h

instance [Finite V] : Finite (Walk G k) :=
  Finite.of_injective Walk.vertex (fun _ _ h => Walk.ext (congrFun h))
instance [Finite V] : Finite (Path G k) :=
  Finite.of_injective (fun p : Path G k => p.vertex) (fun _ _ h => Path.ext (congrFun h))
noncomputable instance [Fintype V] : Fintype (Walk G k) := Fintype.ofFinite _
noncomputable instance [Fintype V] : Fintype (Path G k) := Fintype.ofFinite _

namespace Walk

def start (p : Walk G k) : V := p 0
def finish (p : Walk G k) : V := p (Fin.last k)

/-- The length-zero walk at a vertex. -/
def nil (v : V) : Walk G 0 where
  vertex := fun _ => v
  consecutive := Fin.elim0

@[simp] theorem nil_apply (v : V) (i : Fin 1) : nil (G := G) v i = v := rfl
@[simp] theorem start_nil (v : V) : (nil (G := G) v).start = v := rfl
@[simp] theorem finish_nil (v : V) : (nil (G := G) v).finish = v := rfl

def reverse (p : Walk G k) : Walk G k where
  vertex i := p i.rev
  consecutive i := by
    simpa only [Fin.rev_castSucc, Fin.rev_succ] using (p.consecutive i.rev).symm

@[simp] theorem reverse_apply (p : Walk G k) (i) : p.reverse i = p i.rev := rfl
@[simp] theorem reverse_reverse (p : Walk G k) : p.reverse.reverse = p := by ext; simp
@[simp] theorem start_reverse (p : Walk G k) : p.reverse.start = p.finish := by
  simp [start, finish]
@[simp] theorem finish_reverse (p : Walk G k) : p.reverse.finish = p.start := by
  simp [start, finish]

/-- The `b`-edge subwalk starting at position `a`. -/
def segment (p : Walk G k) (a b : ℕ) (h : a + b ≤ k) : Walk G b where
  vertex i := p ⟨a + i.val, by omega⟩
  consecutive i := p.consecutive ⟨a + i.val, by omega⟩

@[simp] theorem segment_apply (p : Walk G k) (a b) (h : a + b ≤ k) (i) :
    p.segment a b h i = p ⟨a + i.val, by omega⟩ := rfl

@[simp] theorem start_segment (p : Walk G k) (a b) (h : a + b ≤ k) :
    (p.segment a b h).start = p ⟨a, by omega⟩ := by simp [start]
@[simp] theorem finish_segment (p : Walk G k) (a b) (h : a + b ≤ k) :
    (p.segment a b h).finish = p ⟨a + b, by omega⟩ := rfl

def «prefix» (p : Walk G k) (b : ℕ) (h : b ≤ k) : Walk G b :=
  p.segment 0 b (by omega)
def suffix (p : Walk G k) (b : ℕ) (h : b ≤ k) : Walk G b :=
  p.segment (k - b) b (by omega)

/-- Remove the first vertex. -/
def tail (p : Walk G (k + 1)) : Walk G k where
  vertex i := p i.succ
  consecutive i := p.consecutive i.succ

/-- Remove the last vertex. -/
def init (p : Walk G (k + 1)) : Walk G k where
  vertex i := p i.castSucc
  consecutive i := p.consecutive i.castSucc

@[simp] theorem tail_apply (p : Walk G (k + 1)) (i) : p.tail i = p i.succ := rfl
@[simp] theorem init_apply (p : Walk G (k + 1)) (i) : p.init i = p i.castSucc := rfl
@[simp] theorem start_init (p : Walk G (k + 1)) : p.init.start = p.start := rfl
@[simp] theorem finish_tail (p : Walk G (k + 1)) : p.tail.finish = p.finish := rfl

def cons (p : Walk G k) (v : V) (h : G.Adj v p.start) : Walk G (k + 1) where
  vertex := Fin.cons v p.vertex
  consecutive i := by
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa [start] using h
    · simpa using p.consecutive j

def snoc (p : Walk G k) (v : V) (h : G.Adj p.finish v) : Walk G (k + 1) where
  vertex := Fin.snoc p.vertex v
  consecutive i := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa [finish] using h
    · simpa only [← Fin.castSucc_succ, Fin.snoc_castSucc] using p.consecutive j

@[simp] theorem cons_zero (p : Walk G k) (v) (h) : p.cons v h 0 = v := by
  simp [cons]
@[simp] theorem cons_succ (p : Walk G k) (v) (h) (i) : p.cons v h i.succ = p i := by
  simp [cons]
@[simp] theorem snoc_castSucc (p : Walk G k) (v) (h) (i) :
    p.snoc v h i.castSucc = p i := by simp [snoc]
@[simp] theorem snoc_last (p : Walk G k) (v) (h) :
    p.snoc v h (Fin.last (k + 1)) = v := by simp [snoc]
@[simp] theorem start_cons (p : Walk G k) (v) (h) : (p.cons v h).start = v := by
  simp [start]
@[simp] theorem finish_cons (p : Walk G k) (v) (h) : (p.cons v h).finish = p.finish := by
  simp [finish, cons]
@[simp] theorem start_snoc (p : Walk G k) (v) (h) : (p.snoc v h).start = p.start := by
  simp [start, snoc]
@[simp] theorem finish_snoc (p : Walk G k) (v) (h) : (p.snoc v h).finish = v := by
  simp [finish]
@[simp] theorem tail_cons (p : Walk G k) (v) (h) : (p.cons v h).tail = p := by ext; simp
@[simp] theorem init_snoc (p : Walk G k) (v) (h) : (p.snoc v h).init = p := by ext; simp

theorem start_tail_injective : Function.Injective (fun p : Walk G (k + 1) => (p.start, p.tail)) := by
  intro p q h
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact congrArg Prod.fst h
  · exact congrArg (fun x : V × Walk G k => x.2 j) h

theorem init_finish_injective :
    Function.Injective (fun p : Walk G (k + 1) => (p.init, p.finish)) := by
  intro p q h
  ext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · exact congrArg Prod.snd h
  · exact congrArg (fun x : Walk G k × V => x.1 j) h

def map (p : Walk G k) (f : V → W) (h : ∀ ⦃v w⦄, G.Adj v w → H.Adj (f v) (f w)) :
    Walk H k where
  vertex i := f (p i)
  consecutive i := h (p.consecutive i)

end Walk

namespace Path

def start (p : Path G k) : V := p 0
def finish (p : Path G k) : V := p (Fin.last k)
def endpoints (p : Path G k) : V × V := (p.start, p.finish)

@[simp] theorem toWalk_apply (p : Path G k) (i) : p.toWalk i = p i := rfl
@[simp] theorem start_toWalk (p : Path G k) : p.toWalk.start = p.start := rfl
@[simp] theorem finish_toWalk (p : Path G k) : p.toWalk.finish = p.finish := rfl

def nil (v : V) : Path G 0 where
  toWalk := Walk.nil v
  injective := fun i j _ => Fin.ext (by omega)

@[simp] theorem nil_apply (v : V) (i : Fin 1) : nil (G := G) v i = v := rfl
@[simp] theorem start_nil (v : V) : (nil (G := G) v).start = v := rfl
@[simp] theorem finish_nil (v : V) : (nil (G := G) v).finish = v := rfl

def reverse (p : Path G k) : Path G k where
  toWalk := p.toWalk.reverse
  injective := p.injective.comp Fin.rev_injective

@[simp] theorem reverse_apply (p : Path G k) (i) : p.reverse i = p i.rev := rfl
@[simp] theorem reverse_reverse (p : Path G k) : p.reverse.reverse = p := by ext; simp
@[simp] theorem start_reverse (p : Path G k) : p.reverse.start = p.finish := by
  simp [start, finish]
@[simp] theorem finish_reverse (p : Path G k) : p.reverse.finish = p.start := by
  simp [start, finish]

def reverseEquiv : Path G k ≃ Path G k :=
  ⟨reverse, reverse, reverse_reverse, reverse_reverse⟩

/-- A simple contiguous subpath, with its position and length explicit. -/
def segment (p : Path G k) (a b : ℕ) (h : a + b ≤ k) : Path G b where
  toWalk := p.toWalk.segment a b h
  injective := by
    intro i j hij
    have hh := congrArg Fin.val (p.injective hij)
    apply Fin.ext
    dsimp at hh
    omega

@[simp] theorem segment_apply (p : Path G k) (a b) (h : a + b ≤ k) (i) :
    p.segment a b h i = p ⟨a + i.val, by omega⟩ := rfl
@[simp] theorem start_segment (p : Path G k) (a b) (h : a + b ≤ k) :
    (p.segment a b h).start = p ⟨a, by omega⟩ := by simp [start]
@[simp] theorem finish_segment (p : Path G k) (a b) (h : a + b ≤ k) :
    (p.segment a b h).finish = p ⟨a + b, by omega⟩ := rfl

def «prefix» (p : Path G k) (b : ℕ) (h : b ≤ k) : Path G b :=
  p.segment 0 b (by omega)
def suffix (p : Path G k) (b : ℕ) (h : b ≤ k) : Path G b :=
  p.segment (k - b) b (by omega)

@[simp] theorem start_prefix (p : Path G k) (b) (h : b ≤ k) :
    (p.prefix b h).start = p.start := rfl
@[simp] theorem finish_suffix (p : Path G k) (b) (h : b ≤ k) :
    (p.suffix b h).finish = p.finish := by
  simp only [suffix, finish_segment, Nat.sub_add_cancel h]
  rfl

@[simp] theorem segment_segment (p : Path G k) (a b c d)
    (hab : a + b ≤ k) (hcd : c + d ≤ b) :
    (p.segment a b hab).segment c d hcd = p.segment (a + c) d (by omega) := by
  ext i
  simp [Nat.add_assoc]

def tail (p : Path G (k + 1)) : Path G k where
  toWalk := p.toWalk.tail
  injective := p.injective.comp (Fin.succ_injective _)
def init (p : Path G (k + 1)) : Path G k where
  toWalk := p.toWalk.init
  injective := p.injective.comp (Fin.castSucc_injective _)

@[simp] theorem tail_apply (p : Path G (k + 1)) (i) : p.tail i = p i.succ := rfl
@[simp] theorem init_apply (p : Path G (k + 1)) (i) : p.init i = p i.castSucc := rfl
@[simp] theorem start_init (p : Path G (k + 1)) : p.init.start = p.start := rfl
@[simp] theorem finish_tail (p : Path G (k + 1)) : p.tail.finish = p.finish := rfl

def cons (p : Path G k) (v : V) (h : G.Adj v p.start) (hv : v ∉ Set.range p.vertex) :
    Path G (k + 1) where
  toWalk := p.toWalk.cons v h
  injective := Fin.cons_injective_iff.mpr ⟨hv, p.injective⟩
def snoc (p : Path G k) (v : V) (h : G.Adj p.finish v) (hv : v ∉ Set.range p.vertex) :
    Path G (k + 1) where
  toWalk := p.toWalk.snoc v h
  injective := Fin.snoc_injective_iff.mpr ⟨p.injective, hv⟩

@[simp] theorem cons_zero (p : Path G k) (v) (h) (hv) : p.cons v h hv 0 = v :=
  p.toWalk.cons_zero v h
@[simp] theorem cons_succ (p : Path G k) (v) (h) (hv) (i) : p.cons v h hv i.succ = p i :=
  p.toWalk.cons_succ v h i
@[simp] theorem snoc_castSucc (p : Path G k) (v) (h) (hv) (i) :
    p.snoc v h hv i.castSucc = p i := p.toWalk.snoc_castSucc v h i
@[simp] theorem snoc_last (p : Path G k) (v) (h) (hv) :
    p.snoc v h hv (Fin.last (k + 1)) = v := p.toWalk.snoc_last v h
@[simp] theorem start_cons (p : Path G k) (v) (h) (hv) : (p.cons v h hv).start = v := by
  simp [start]
@[simp] theorem finish_cons (p : Path G k) (v) (h) (hv) :
    (p.cons v h hv).finish = p.finish := p.toWalk.finish_cons v h
@[simp] theorem start_snoc (p : Path G k) (v) (h) (hv) :
    (p.snoc v h hv).start = p.start := p.toWalk.start_snoc v h
@[simp] theorem finish_snoc (p : Path G k) (v) (h) (hv) : (p.snoc v h hv).finish = v := by
  simp [finish]
@[simp] theorem tail_cons (p : Path G k) (v) (h) (hv) : (p.cons v h hv).tail = p := by
  ext; simp
@[simp] theorem init_snoc (p : Path G k) (v) (h) (hv) : (p.snoc v h hv).init = p := by
  ext; simp

/-- All vertices, including the endpoints. -/
noncomputable def vertices (p : Path G k) : Finset V := by
  classical
  exact Finset.univ.image p.vertex

/-- The vertices at positions strictly between zero and `k`. -/
noncomputable def internal (p : Path G k) : Finset V := by
  classical
  exact Finset.univ.image fun i : Fin (k - 1) => p ⟨i.val + 1, by omega⟩

@[simp] theorem mem_vertices (p : Path G k) (v : V) :
    v ∈ p.vertices ↔ ∃ i, p i = v := by
  classical
  simp [vertices]

@[simp] theorem card_vertices (p : Path G k) : p.vertices.card = k + 1 := by
  classical
  simp [vertices, Finset.card_image_of_injective _ p.injective]

@[simp] theorem mem_internal (p : Path G k) (v : V) :
    v ∈ p.internal ↔ ∃ i : Fin (k + 1), 0 < i.val ∧ i.val < k ∧ p i = v := by
  classical
  constructor
  · intro h
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h
    refine ⟨⟨i.val + 1, by omega⟩, ?_, ?_, hi⟩
    · exact Nat.zero_lt_succ _
    · have := i.isLt; dsimp; omega
  · rintro ⟨i, hi, hi', rfl⟩
    apply Finset.mem_image.mpr
    refine ⟨⟨i.val - 1, by omega⟩, Finset.mem_univ _, ?_⟩
    congr 1
    apply Fin.ext
    dsimp
    omega

@[simp] theorem card_internal (p : Path G k) : p.internal.card = k - 1 := by
  classical
  unfold internal
  rw [Finset.card_image_of_injective]
  · exact Fintype.card_fin _
  · intro i j h
    have hh := congrArg Fin.val (p.injective h)
    exact Fin.ext (by simpa using hh)

theorem internal_subset_vertices (p : Path G k) : p.internal ⊆ p.vertices := by
  intro v hv
  obtain ⟨i, _, _, hi⟩ := (mem_internal p v).mp hv
  exact (mem_vertices p v).mpr ⟨i, hi⟩

@[simp] theorem start_not_mem_internal (p : Path G k) : p.start ∉ p.internal := by
  rintro h
  obtain ⟨i, hi, _, heq⟩ := (mem_internal p _).mp h
  have := congrArg Fin.val (p.injective heq)
  change i.val = 0 at this
  omega
@[simp] theorem finish_not_mem_internal (p : Path G k) : p.finish ∉ p.internal := by
  rintro h
  obtain ⟨i, _, hi, heq⟩ := (mem_internal p _).mp h
  have := congrArg Fin.val (p.injective heq)
  change i.val = k at this
  omega

@[simp] theorem internal_reverse (p : Path G k) : p.reverse.internal = p.internal := by
  ext v
  simp only [mem_internal, reverse_apply]
  constructor <;> rintro ⟨i, hi, hi', heq⟩
  · exact ⟨i.rev, by simp only [Fin.val_rev]; omega,
      by simp only [Fin.val_rev]; omega, heq⟩
  · refine ⟨i.rev, ?_, ?_, ?_⟩
    · simp only [Fin.val_rev]; omega
    · simp only [Fin.val_rev]; omega
    · simpa using heq

theorem start_ne_finish (p : Path G k) (hk : 0 < k) : p.start ≠ p.finish := by
  intro h
  have := congrArg Fin.val (p.injective h)
  change 0 = k at this
  omega

/-- Push a path through an injective adjacency-preserving vertex map. -/
def map (p : Path G k) (f : V → W) (hf : Function.Injective f)
    (h : ∀ ⦃v w⦄, G.Adj v w → H.Adj (f v) (f w)) : Path H k where
  toWalk := p.toWalk.map f h
  injective := hf.comp p.injective

@[simp] theorem map_apply (p : Path G k) (f : V → W) (hf : Function.Injective f)
    (h : ∀ ⦃v w⦄, G.Adj v w → H.Adj (f v) (f w)) (i) : p.map f hf h i = f (p i) := rfl

open Classical in
/-- Every path vertex is either an endpoint or an internal vertex. This also
holds at length zero, when the endpoints coincide. -/
theorem vertices_eq_insert_endpoints_internal (p : Path G k) :
    p.vertices = insert p.start (insert p.finish p.internal) := by
  classical
  ext v
  constructor
  · intro hv
    obtain ⟨i, rfl⟩ := (mem_vertices p v).mp hv
    by_cases hi0 : i = 0
    · simp [hi0, start]
    by_cases hik : i = Fin.last k
    · simp [hik, finish]
    apply Finset.mem_insert_of_mem
    apply Finset.mem_insert_of_mem
    apply (mem_internal p _).mpr
    refine ⟨i, ?_, ?_, rfl⟩
    · have hh : i.val ≠ 0 := fun h => hi0 (Fin.ext h)
      omega
    · have hh : i.val ≠ k := fun h => hik (Fin.ext h)
      omega
  · intro hv
    rcases Finset.mem_insert.mp hv with rfl | hv
    · exact (mem_vertices p _).mpr ⟨0, rfl⟩
    rcases Finset.mem_insert.mp hv with rfl | hv
    · exact (mem_vertices p _).mpr ⟨Fin.last k, rfl⟩
    · exact internal_subset_vertices p hv

/-- Vertex avoidance is exactly endpoint avoidance plus internal avoidance. -/
theorem disjoint_vertices_iff (p : Path G k) (Z : Finset V) :
    Disjoint p.vertices Z ↔ p.start ∉ Z ∧ p.finish ∉ Z ∧ Disjoint p.internal Z := by
  classical
  rw [vertices_eq_insert_endpoints_internal]
  simp only [Finset.disjoint_insert_left]

end Path

/-- Walks with prescribed first vertex. -/
abbrev WalkFrom (G : SimpleGraph V) (k : ℕ) (z : V) := {p : Walk G k // p.start = z}
/-- Simple ordered paths with prescribed first vertex. -/
abbrev PathFrom (G : SimpleGraph V) (k : ℕ) (z : V) := {p : Path G k // p.start = z}
/-- Walks from one vertex into a specified vertex set. -/
abbrev WalkFromTo (G : SimpleGraph V) (k : ℕ) (z : V) (Y : Set V) :=
  {p : Walk G k // p.start = z ∧ p.finish ∈ Y}
/-- Simple ordered paths from one vertex into a specified vertex set. -/
abbrev PathFromTo (G : SimpleGraph V) (k : ℕ) (z : V) (Y : Set V) :=
  {p : Path G k // p.start = z ∧ p.finish ∈ Y}

/-- Fixed-start and endpoint fibres have finite instances even without a
chosen decidable adjacency relation or decidable vertex equality. -/
noncomputable instance [Finite V] (z : V) : Fintype (WalkFrom G k z) := Fintype.ofFinite _
noncomputable instance [Finite V] (z : V) : Fintype (PathFrom G k z) := Fintype.ofFinite _
noncomputable instance [Finite V] (z : V) (Y : Set V) : Fintype (WalkFromTo G k z Y) :=
  Fintype.ofFinite _
noncomputable instance [Finite V] (z : V) (Y : Set V) : Fintype (PathFromTo G k z Y) :=
  Fintype.ofFinite _

end Erdos571Proof.Paths
