import FormalConjecturesUtil

/-!
# Sequence paths and walks

An oriented length-`l` path is an injective function on `Fin (l + 1)` with adjacent
successive values. A `WalkSeq` has the same representation without injectivity.
The length counts edges, so length zero objects have one vertex. Subpaths keep
the original orientation and are specified by a starting index and an edge length.
-/

namespace Erdos571Proof

variable {V : Type*}

/-- An oriented walk, represented by its vertex sequence. -/
def WalkSeq (G : SimpleGraph V) (l : ℕ) :=
  {p : Fin (l + 1) → V // ∀ i : Fin l, G.Adj (p i.castSucc) (p i.succ)}

/-- An oriented simple path, represented by its injective vertex sequence. -/
def Path (G : SimpleGraph V) (l : ℕ) :=
  {p : Fin (l + 1) → V // Function.Injective p ∧
    ∀ i : Fin l, G.Adj (p i.castSucc) (p i.succ)}

namespace WalkSeq

variable {G : SimpleGraph V} {l : ℕ}

/-- The underlying vertex sequence. -/
def toFun (p : WalkSeq G l) : Fin (l + 1) → V := p.val

instance : CoeFun (WalkSeq G l) (fun _ => Fin (l + 1) → V) := ⟨toFun⟩

@[simp] theorem toFun_eq_coe (p : WalkSeq G l) : p.toFun = p := rfl

@[ext] theorem ext {p q : WalkSeq G l} (h : ∀ i, p i = q i) : p = q :=
  Subtype.ext (funext h)

theorem adj (p : WalkSeq G l) (i : Fin l) : G.Adj (p i.castSucc) (p i.succ) :=
  p.property i

instance [Finite V] : Finite (WalkSeq G l) := by unfold WalkSeq; infer_instance

noncomputable instance [Fintype V] : Fintype (WalkSeq G l) := by
  classical
  unfold WalkSeq
  infer_instance

/-- The first vertex. -/
def initial (p : WalkSeq G l) : V := p 0

/-- The last vertex. -/
def terminal (p : WalkSeq G l) : V := p (Fin.last l)

@[simp] theorem initial_eq (p : WalkSeq G l) : p.initial = p 0 := rfl
@[simp] theorem terminal_eq (p : WalkSeq G l) : p.terminal = p (Fin.last l) := rfl

/-- Reverse the orientation of a walk. -/
def reverse (p : WalkSeq G l) : WalkSeq G l :=
  ⟨fun i => p i.rev, fun i => by
    simpa only [Fin.rev_castSucc, Fin.rev_succ] using (p.adj i.rev).symm⟩

@[simp] theorem reverse_apply (p : WalkSeq G l) (i : Fin (l + 1)) :
    p.reverse i = p i.rev := rfl

@[simp] theorem reverse_reverse (p : WalkSeq G l) : p.reverse.reverse = p := by
  ext i
  simp

@[simp] theorem initial_reverse (p : WalkSeq G l) : p.reverse.initial = p.terminal := by
  simp

@[simp] theorem terminal_reverse (p : WalkSeq G l) : p.reverse.terminal = p.initial := by
  simp

/-- The contiguous `m`-edge subwalk starting at position `a`. -/
def subpath (p : WalkSeq G l) (a m : ℕ) (h : a + m ≤ l) : WalkSeq G m :=
  ⟨fun i => p ⟨a + i.val, by omega⟩, fun i => by
    convert p.adj ⟨a + i.val, by omega⟩ using 1 <;> congr 1⟩

@[simp] theorem subpath_apply (p : WalkSeq G l) (a m : ℕ) (h : a + m ≤ l)
    (i : Fin (m + 1)) : p.subpath a m h i = p ⟨a + i.val, by omega⟩ := rfl

@[simp] theorem initial_subpath (p : WalkSeq G l) (a m : ℕ) (h : a + m ≤ l) :
    (p.subpath a m h).initial = p ⟨a, by omega⟩ := rfl

@[simp] theorem terminal_subpath (p : WalkSeq G l) (a m : ℕ) (h : a + m ≤ l) :
    (p.subpath a m h).terminal = p ⟨a + m, by omega⟩ := rfl

/-- Reversing a contiguous piece gives the corresponding piece of the reversed walk. -/
theorem reverse_subpath (p : WalkSeq G l) (a m : ℕ) (h : a + m ≤ l) :
    (p.subpath a m h).reverse = p.reverse.subpath (l - (a + m)) m (by omega) := by
  ext i
  simp only [reverse_apply, subpath_apply]
  congr 1
  apply Fin.ext
  simp only [Fin.val_rev]
  omega

@[simp] theorem subpath_self (p : WalkSeq G l) : p.subpath 0 l (by omega) = p := by
  ext i
  simp

@[simp] theorem subpath_subpath (p : WalkSeq G l) (a m : ℕ) (h : a + m ≤ l)
    (b n : ℕ) (h' : b + n ≤ m) :
    (p.subpath a m h).subpath b n h' = p.subpath (a + b) n (by omega) := by
  ext i
  simp [Nat.add_assoc]

/-- The zero-edge walk at a vertex. -/
def singleton (G : SimpleGraph V) (v : V) : WalkSeq G 0 :=
  ⟨fun _ => v, fun i => Fin.elim0 i⟩

@[simp] theorem singleton_apply (v : V) (i : Fin 1) : singleton G v i = v := rfl

/-- Remove the first edge and first vertex. -/
def tail (p : WalkSeq G (l + 1)) : WalkSeq G l :=
  ⟨fun i => p i.succ, fun i => p.adj i.succ⟩

@[simp] theorem tail_apply (p : WalkSeq G (l + 1)) (i : Fin (l + 1)) :
    p.tail i = p i.succ := rfl

/-- Remove the last edge and last vertex. -/
def init (p : WalkSeq G (l + 1)) : WalkSeq G l :=
  ⟨fun i => p i.castSucc, fun i => p.adj i.castSucc⟩

@[simp] theorem init_apply (p : WalkSeq G (l + 1)) (i : Fin (l + 1)) :
    p.init i = p i.castSucc := rfl

/-- Append an adjacent vertex. -/
def snoc (p : WalkSeq G l) (v : V) (h : G.Adj p.terminal v) : WalkSeq G (l + 1) :=
  ⟨Fin.snoc p v, by
    intro i
    induction i using Fin.lastCases with
    | last => simpa using h
    | cast i => simpa only [← Fin.castSucc_succ, Fin.snoc_castSucc] using p.adj i⟩

@[simp] theorem snoc_castSucc (p : WalkSeq G l) (v : V) (h : G.Adj p.terminal v)
    (i : Fin (l + 1)) : p.snoc v h i.castSucc = p i := by
  change @Fin.snoc (l + 1) (fun _ => V) p v i.castSucc = p i
  exact @Fin.snoc_castSucc (l + 1) (fun _ => V) v p i

@[simp] theorem snoc_last (p : WalkSeq G l) (v : V) (h : G.Adj p.terminal v) :
    p.snoc v h (Fin.last (l + 1)) = v := by
  change @Fin.snoc (l + 1) (fun _ => V) p v (Fin.last (l + 1)) = v
  exact @Fin.snoc_last (l + 1) (fun _ => V) v p

@[simp] theorem init_snoc (p : WalkSeq G l) (v : V) (h : G.Adj p.terminal v) :
    (p.snoc v h).init = p := by ext i; simp

/-- Zero-edge walks are precisely choices of one vertex. -/
def zeroEquiv (G : SimpleGraph V) : WalkSeq G 0 ≃ V where
  toFun := initial
  invFun := singleton G
  left_inv p := by ext i; simp [Fin.eq_zero i]
  right_inv _ := rfl

end WalkSeq

namespace Path

variable {G : SimpleGraph V} {l : ℕ}

/-- The underlying vertex sequence. -/
def toFun (p : Path G l) : Fin (l + 1) → V := p.val

instance : CoeFun (Path G l) (fun _ => Fin (l + 1) → V) := ⟨toFun⟩

@[simp] theorem toFun_eq_coe (p : Path G l) : p.toFun = p := rfl

@[ext] theorem ext {p q : Path G l} (h : ∀ i, p i = q i) : p = q :=
  Subtype.ext (funext h)

theorem injective (p : Path G l) : Function.Injective p := p.property.1

theorem adj (p : Path G l) (i : Fin l) : G.Adj (p i.castSucc) (p i.succ) :=
  p.property.2 i

instance [Finite V] : Finite (Path G l) := by unfold Path; infer_instance

noncomputable instance [Fintype V] : Fintype (Path G l) := by
  classical
  unfold Path
  infer_instance

/-- Forget injectivity, but not the vertex sequence. -/
def toWalkSeq (p : Path G l) : WalkSeq G l := ⟨p, p.adj⟩

@[simp] theorem toWalkSeq_apply (p : Path G l) (i : Fin (l + 1)) :
    p.toWalkSeq i = p i := rfl

theorem toWalkSeq_injective : Function.Injective (@toWalkSeq V G l) := by
  intro p q h
  ext i
  exact congrArg (fun r : WalkSeq G l => r i) h

/-- The first vertex. -/
def initial (p : Path G l) : V := p 0

/-- The last vertex. -/
def terminal (p : Path G l) : V := p (Fin.last l)

@[simp] theorem initial_eq (p : Path G l) : p.initial = p 0 := rfl
@[simp] theorem terminal_eq (p : Path G l) : p.terminal = p (Fin.last l) := rfl
@[simp] theorem initial_toWalkSeq (p : Path G l) : p.toWalkSeq.initial = p.initial := rfl
@[simp] theorem terminal_toWalkSeq (p : Path G l) : p.toWalkSeq.terminal = p.terminal := rfl

/-- Reverse the orientation of a path. -/
def reverse (p : Path G l) : Path G l :=
  ⟨p.toWalkSeq.reverse, p.injective.comp Fin.rev_injective, p.toWalkSeq.reverse.adj⟩

@[simp] theorem reverse_apply (p : Path G l) (i : Fin (l + 1)) :
    p.reverse i = p i.rev := rfl

@[simp] theorem reverse_reverse (p : Path G l) : p.reverse.reverse = p := by
  ext i
  simp

@[simp] theorem initial_reverse (p : Path G l) : p.reverse.initial = p.terminal := by simp
@[simp] theorem terminal_reverse (p : Path G l) : p.reverse.terminal = p.initial := by simp
@[simp] theorem toWalkSeq_reverse (p : Path G l) :
    p.reverse.toWalkSeq = p.toWalkSeq.reverse := rfl

/-- The contiguous `m`-edge subpath starting at position `a`. -/
def subpath (p : Path G l) (a m : ℕ) (h : a + m ≤ l) : Path G m :=
  ⟨p.toWalkSeq.subpath a m h, by
    constructor
    · intro i j hij
      have hh := congrArg Fin.val (p.injective hij)
      apply Fin.ext
      change a + i.val = a + j.val at hh
      omega
    · exact (p.toWalkSeq.subpath a m h).adj⟩

@[simp] theorem subpath_apply (p : Path G l) (a m : ℕ) (h : a + m ≤ l)
    (i : Fin (m + 1)) : p.subpath a m h i = p ⟨a + i.val, by omega⟩ := rfl

@[simp] theorem initial_subpath (p : Path G l) (a m : ℕ) (h : a + m ≤ l) :
    (p.subpath a m h).initial = p ⟨a, by omega⟩ := rfl

@[simp] theorem terminal_subpath (p : Path G l) (a m : ℕ) (h : a + m ≤ l) :
    (p.subpath a m h).terminal = p ⟨a + m, by omega⟩ := rfl

@[simp] theorem toWalkSeq_subpath (p : Path G l) (a m : ℕ) (h : a + m ≤ l) :
    (p.subpath a m h).toWalkSeq = p.toWalkSeq.subpath a m h := rfl

/-- Reversing a contiguous piece gives the corresponding piece of the reversed path. -/
theorem reverse_subpath (p : Path G l) (a m : ℕ) (h : a + m ≤ l) :
    (p.subpath a m h).reverse = p.reverse.subpath (l - (a + m)) m (by omega) := by
  apply toWalkSeq_injective
  simpa only [toWalkSeq_reverse, toWalkSeq_subpath] using p.toWalkSeq.reverse_subpath a m h

@[simp] theorem subpath_self (p : Path G l) : p.subpath 0 l (by omega) = p := by
  ext i
  simp

@[simp] theorem subpath_subpath (p : Path G l) (a m : ℕ) (h : a + m ≤ l)
    (b n : ℕ) (h' : b + n ≤ m) :
    (p.subpath a m h).subpath b n h' = p.subpath (a + b) n (by omega) := by
  ext i
  simp [Nat.add_assoc]

/-- The zero-edge path at a vertex. -/
def singleton (G : SimpleGraph V) (v : V) : Path G 0 :=
  ⟨fun _ => v, (fun i j _ => (Fin.eq_zero i).trans (Fin.eq_zero j).symm), fun i => Fin.elim0 i⟩

@[simp] theorem singleton_apply (v : V) (i : Fin 1) : singleton G v i = v := rfl

/-- Remove the first edge and first vertex. -/
def tail (p : Path G (l + 1)) : Path G l :=
  ⟨p.toWalkSeq.tail, p.injective.comp (Fin.succ_injective _), p.toWalkSeq.tail.adj⟩

@[simp] theorem tail_apply (p : Path G (l + 1)) (i : Fin (l + 1)) :
    p.tail i = p i.succ := rfl

/-- Remove the last edge and last vertex. -/
def init (p : Path G (l + 1)) : Path G l :=
  ⟨p.toWalkSeq.init, p.injective.comp (Fin.castSucc_injective _), p.toWalkSeq.init.adj⟩

@[simp] theorem init_apply (p : Path G (l + 1)) (i : Fin (l + 1)) :
    p.init i = p i.castSucc := rfl

/-- Append a new adjacent vertex, preserving injectivity. -/
def snoc (p : Path G l) (v : V) (h : G.Adj p.terminal v) (hfresh : v ∉ Set.range p) :
    Path G (l + 1) :=
  ⟨p.toWalkSeq.snoc v h, Fin.snoc_injective_of_injective p.injective hfresh,
    (p.toWalkSeq.snoc v h).adj⟩

@[simp] theorem snoc_castSucc (p : Path G l) (v : V) (h : G.Adj p.terminal v)
    (hfresh : v ∉ Set.range p) (i : Fin (l + 1)) :
    p.snoc v h hfresh i.castSucc = p i := by
  change @Fin.snoc (l + 1) (fun _ => V) p v i.castSucc = p i
  exact @Fin.snoc_castSucc (l + 1) (fun _ => V) v p i

@[simp] theorem snoc_last (p : Path G l) (v : V) (h : G.Adj p.terminal v)
    (hfresh : v ∉ Set.range p) : p.snoc v h hfresh (Fin.last (l + 1)) = v := by
  change @Fin.snoc (l + 1) (fun _ => V) p v (Fin.last (l + 1)) = v
  exact @Fin.snoc_last (l + 1) (fun _ => V) v p

@[simp] theorem init_snoc (p : Path G l) (v : V) (h : G.Adj p.terminal v)
    (hfresh : v ∉ Set.range p) : (p.snoc v h hfresh).init = p := by ext i; simp

/-- Zero-edge paths are precisely choices of one vertex. -/
def zeroEquiv (G : SimpleGraph V) : Path G 0 ≃ V where
  toFun := initial
  invFun := singleton G
  left_inv p := by ext i; simp [Fin.eq_zero i]
  right_inv _ := rfl

/-- The set of vertices of the path, including the two endpoints. -/
def vertexSet (p : Path G l) : Set V := Set.range p

@[simp] theorem mem_vertexSet (p : Path G l) (v : V) :
    v ∈ p.vertexSet ↔ ∃ i, p i = v := Iff.rfl

@[simp] theorem vertexSet_reverse (p : Path G l) : p.reverse.vertexSet = p.vertexSet := by
  ext v
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨i.rev, hi⟩
  · rintro ⟨i, hi⟩
    exact ⟨i.rev, by simpa using hi⟩

/-- Every vertex of a contiguous subpath is a vertex of the original path. -/
theorem vertexSet_subpath_subset (p : Path G l) (a m : ℕ) (h : a + m ≤ l) :
    (p.subpath a m h).vertexSet ⊆ p.vertexSet := by
  rintro v ⟨i, hi⟩
  exact ⟨⟨a + i.val, by omega⟩, hi⟩

/-- An injective length-`l` path has exactly `l+1` distinct vertices. -/
theorem card_vertexSet (p : Path G l) : Nat.card p.vertexSet = l + 1 := by
  rw [vertexSet, Nat.card_range_of_injective p.injective, Nat.card_fin]

@[simp] theorem ncard_vertexSet (p : Path G l) : p.vertexSet.ncard = l + 1 :=
  card_vertexSet p

end Path

end Erdos571Proof
