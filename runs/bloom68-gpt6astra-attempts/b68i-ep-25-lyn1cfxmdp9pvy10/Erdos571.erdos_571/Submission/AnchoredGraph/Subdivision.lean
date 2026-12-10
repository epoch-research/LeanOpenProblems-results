import Submission.RootedGraph
import Submission.PathCounting.Basic

/-!
# Canonical edge subdivisions

An oriented edge always goes from the `false` side to the `true` side of the
specified Boolean coloring. `Subdivision.graph J c k` replaces each edge by a
path with `k` edges. Its vertices are the old vertices and the private vertices
`OrientedEdge J c × Fin (k - 1)`. In particular there are no private vertices
when `k = 1`. No connectedness or finiteness assumptions enter the construction.
The length-zero convention is an edgeless graph on the old vertices.
-/

namespace Erdos571Proof
namespace Subdivision

open SimpleGraph

variable {V W : Type*} (J : SimpleGraph V) (c : J.Coloring Bool)

/-- Canonical orientation of an edge of a Boolean-colored graph. This is
definitionally the shared `RootedGraph.OrientedEdge` for a rooted graph. -/
def OrientedEdge := {p : V × V // J.Adj p.1 p.2 ∧ c p.1 = false ∧ c p.2 = true}

instance [Finite V] : Finite (OrientedEdge J c) := by
  unfold OrientedEdge
  infer_instance

noncomputable instance [Fintype V] : Fintype (OrientedEdge J c) := by
  classical
  unfold OrientedEdge
  infer_instance

/-- The false endpoint of an oriented edge. -/
abbrev first (e : OrientedEdge J c) : V := e.val.1
/-- The true endpoint of an oriented edge. -/
abbrev last (e : OrientedEdge J c) : V := e.val.2

@[simp] theorem color_first (e : OrientedEdge J c) : c (first J c e) = false :=
  e.property.2.1
@[simp] theorem color_last (e : OrientedEdge J c) : c (last J c e) = true :=
  e.property.2.2

def unorient (e : OrientedEdge J c) : J.edgeSet := ⟨s(e.val.1, e.val.2), e.property.1⟩

theorem unorient_injective : Function.Injective (unorient J c) := by
  rintro ⟨⟨x, y⟩, hxy, hx, hy⟩ ⟨⟨z, w⟩, hzw, hz, hw⟩ h
  rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · cases hx.symm.trans hw

theorem unorient_surjective : Function.Surjective (unorient J c) := by
  rintro ⟨⟨x, y⟩, h⟩
  have hn := c.valid h
  cases hx : c x <;> cases hy : c y
  · exact (hn (hx.trans hy.symm)).elim
  · exact ⟨⟨(x, y), h, hx, hy⟩, rfl⟩
  · refine ⟨⟨(y, x), h.symm, hy, hx⟩, Subtype.ext Sym2.eq_swap⟩
  · exact (hn (hx.trans hy.symm)).elim

noncomputable def orientedEdgeEquiv : OrientedEdge J c ≃ J.edgeSet :=
  Equiv.ofBijective (unorient J c) ⟨unorient_injective J c, unorient_surjective J c⟩

/-- Old vertices and private path vertices, associated as a binary sum. -/
abbrev Vertex (k : ℕ) := V ⊕ (OrientedEdge J c × Fin (k - 1))

/-- The old-vertex constructor. -/
abbrev old {k : ℕ} (v : V) : Vertex J c k := Sum.inl v
/-- The private-vertex constructor; index `i` has path position `i+1`. -/
abbrev inner {k : ℕ} (e : OrientedEdge J c) (i : Fin (k - 1)) : Vertex J c k :=
  Sum.inr (e, i)

/-- Exact adjacency cases, with no existential edge-union representation. -/
def Adj (k : ℕ) : Vertex J c k → Vertex J c k → Prop
  | .inl x, .inl y => k = 1 ∧ J.Adj x y
  | .inl x, .inr (e, i) =>
      (i.val = 0 ∧ x = e.val.1) ∨ (i.val + 2 = k ∧ x = e.val.2)
  | .inr (e, i), .inl y =>
      (i.val = 0 ∧ y = e.val.1) ∨ (i.val + 2 = k ∧ y = e.val.2)
  | .inr (e, i), .inr (f, j) =>
      e = f ∧ (i.val + 1 = j.val ∨ j.val + 1 = i.val)

/-- Length-`k` subdivision, using the canonical edge orientations. -/
def graph (k : ℕ) : SimpleGraph (Vertex J c k) where
  Adj := Adj J c k
  symm := ⟨by
    rintro (x | ⟨e, i⟩) (y | ⟨f, j⟩) h
    · exact ⟨h.1, h.2.symm⟩
    · exact h
    · exact h
    · exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨by
    rintro (x | ⟨e, i⟩) h
    · exact J.loopless.irrefl x h.2
    · rcases h.2 with h | h <;> omega⟩

@[simp] theorem adj_old_old (k : ℕ) (x y : V) :
    (graph J c k).Adj (old J c x) (old J c y) ↔ k = 1 ∧ J.Adj x y := Iff.rfl

@[simp] theorem adj_old_inner (k : ℕ) (x : V) (e : OrientedEdge J c)
    (i : Fin (k - 1)) :
    (graph J c k).Adj (old J c x) (inner J c e i) ↔
      (i.val = 0 ∧ x = e.val.1) ∨ (i.val + 2 = k ∧ x = e.val.2) := Iff.rfl

@[simp] theorem adj_inner_old (k : ℕ) (e : OrientedEdge J c)
    (i : Fin (k - 1)) (x : V) :
    (graph J c k).Adj (inner J c e i) (old J c x) ↔
      (i.val = 0 ∧ x = e.val.1) ∨ (i.val + 2 = k ∧ x = e.val.2) := Iff.rfl

@[simp] theorem adj_inner_inner (k : ℕ) (e f : OrientedEdge J c)
    (i j : Fin (k - 1)) :
    (graph J c k).Adj (inner J c e i) (inner J c f j) ↔
      e = f ∧ (i.val + 1 = j.val ∨ j.val + 1 = i.val) := Iff.rfl

noncomputable instance (k : ℕ) : DecidableRel (graph J c k).Adj := Classical.decRel _

/-- Position along an oriented path; old vertices have position `0` or `k`. -/
def position (k : ℕ) : Vertex J c k → ℕ
  | .inl x => if c x then k else 0
  | .inr (_, i) => i.val + 1

/-- The vertex at a specified position on a replacement path. -/
def edgeVertex (k : ℕ) (e : OrientedEdge J c) (i : Fin (k + 1)) : Vertex J c k :=
  if h₀ : i.val = 0 then old J c e.val.1
  else if hₖ : i.val = k then old J c e.val.2
  else inner J c e ⟨i.val - 1, by omega⟩

@[simp] theorem edgeVertex_zero (k : ℕ) (e : OrientedEdge J c) :
    edgeVertex J c k e 0 = old J c e.val.1 := by simp [edgeVertex]

@[simp] theorem edgeVertex_last {k : ℕ} (hk : 0 < k) (e : OrientedEdge J c) :
    edgeVertex J c k e (Fin.last k) = old J c e.val.2 := by
  simp [edgeVertex, Nat.ne_of_gt hk]

@[simp] theorem edgeVertex_inner (k : ℕ) (e : OrientedEdge J c) (i : Fin (k - 1)) :
    edgeVertex J c k e ⟨i.val + 1, by omega⟩ = inner J c e i := by
  simp [edgeVertex, show i.val + 1 ≠ k by omega]

@[simp] theorem position_edgeVertex (k : ℕ) (e : OrientedEdge J c)
    (i : Fin (k + 1)) : position J c k (edgeVertex J c k e i) = i.val := by
  unfold edgeVertex
  split
  · simp_all [position, e.property.2.1]
  · split
    · simp_all [position, e.property.2.2]
    · simp only [position]
      omega

theorem edgeVertex_injective (k : ℕ) (e : OrientedEdge J c) :
    Function.Injective (edgeVertex J c k e) := by
  intro i j h
  exact Fin.ext (by simpa using congrArg (position J c k) h)

/-- Consecutive vertices of each replacement path are adjacent. -/
theorem edgeVertex_adj (k : ℕ) (e : OrientedEdge J c) (i : Fin k) :
    (graph J c k).Adj (edgeVertex J c k e i.castSucc) (edgeVertex J c k e i.succ) := by
  by_cases h₀ : i.val = 0 <;> by_cases hₖ : i.val + 1 = k
  · have hk : k = 1 := by omega
    simp [edgeVertex, h₀, hk, e.property.1]
  · simp [edgeVertex, h₀, show 1 ≠ k by omega, graph, Adj]
  · simp [edgeVertex, h₀, hₖ, show i.val ≠ k by omega, show k ≠ 0 by omega, graph, Adj]
    omega
  · simp [edgeVertex, h₀, hₖ, show i.val ≠ k by omega, graph, Adj]
    omega

/-- A genuine injective sequence path, compatible with `PathCounting.Basic`. -/
def edgePath (k : ℕ) (e : OrientedEdge J c) : Erdos571Proof.Path (graph J c k) k :=
  ⟨edgeVertex J c k e, edgeVertex_injective J c k e, edgeVertex_adj J c k e⟩

/-- Every edge is exactly one consecutive pair on a canonical replacement path,
up to exchanging its endpoints. -/
theorem adj_iff_segments (k : ℕ) (x y : Vertex J c k) :
    (graph J c k).Adj x y ↔ ∃ (e : OrientedEdge J c) (i : Fin k),
      (x = edgeVertex J c k e i.castSucc ∧ y = edgeVertex J c k e i.succ) ∨
      (x = edgeVertex J c k e i.succ ∧ y = edgeVertex J c k e i.castSucc) := by
  constructor
  · intro h
    have left_case (x : V) (e : OrientedEdge J c) (i : Fin (k - 1))
        (h : (graph J c k).Adj (old J c x) (inner J c e i)) :
        ∃ j : Fin k,
          (old J c x = edgeVertex J c k e j.castSucc ∧
            inner J c e i = edgeVertex J c k e j.succ) ∨
          (old J c x = edgeVertex J c k e j.succ ∧
            inner J c e i = edgeVertex J c k e j.castSucc) := by
      rcases h with ⟨hi, rfl⟩ | ⟨hi, rfl⟩
      · refine ⟨⟨0, by omega⟩, Or.inl ⟨by simp [edgeVertex], ?_⟩⟩
        convert (edgeVertex_inner J c k e i).symm using 1
        congr 1
        apply Fin.ext
        simp
        omega
      · refine ⟨⟨i.val + 1, by omega⟩, Or.inr ⟨?_, (edgeVertex_inner J c k e i).symm⟩⟩
        have heq : (⟨i.val + 1, by omega⟩ : Fin k).succ = Fin.last k := Fin.ext (by simp; omega)
        rw [heq, edgeVertex_last J c (by omega)]
    rcases x with x | ⟨e, i⟩ <;> rcases y with y | ⟨f, j⟩
    · rcases h with ⟨rfl, h⟩
      have hn := c.valid h
      cases hx : c x <;> cases hy : c y
      · exact (hn (hx.trans hy.symm)).elim
      · exact ⟨⟨(x, y), h, hx, hy⟩, 0, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨⟨(y, x), h.symm, hy, hx⟩, 0, Or.inr ⟨rfl, rfl⟩⟩
      · exact (hn (hx.trans hy.symm)).elim
    · obtain ⟨i, hi⟩ := left_case x f j h
      exact ⟨f, i, hi⟩
    · obtain ⟨j, hj⟩ := left_case y e i h.symm
      exact ⟨e, j, hj.elim (fun h => Or.inr ⟨h.2, h.1⟩) (fun h => Or.inl ⟨h.2, h.1⟩)⟩
    · rcases h with ⟨rfl, hij | hji⟩
      · refine ⟨e, ⟨i.val + 1, by omega⟩,
          Or.inl ⟨(edgeVertex_inner J c k e i).symm, ?_⟩⟩
        convert (edgeVertex_inner J c k e j).symm using 1
        congr 1
        apply Fin.ext
        simp
        omega
      · refine ⟨e, ⟨j.val + 1, by omega⟩,
          Or.inr ⟨?_, (edgeVertex_inner J c k e j).symm⟩⟩
        convert (edgeVertex_inner J c k e i).symm using 1
        congr 1
        apply Fin.ext
        simp
        omega
  · rintro ⟨e, i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact edgeVertex_adj J c k e i
    · exact (edgeVertex_adj J c k e i).symm

/-- The `i`-th unordered edge of the path replacing `e`. -/
def segment (k : ℕ) (p : OrientedEdge J c × Fin k) : (graph J c k).edgeSet :=
  ⟨s(edgeVertex J c k p.1 p.2.castSucc, edgeVertex J c k p.1 p.2.succ),
    edgeVertex_adj J c k p.1 p.2⟩

theorem segment_injective (k : ℕ) : Function.Injective (segment J c k) := by
  rintro ⟨e, i⟩ ⟨f, j⟩ h
  rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · have hij : i = j := Fin.ext (by
      simpa only [position_edgeVertex, Fin.val_castSucc] using congrArg (position J c k) h₁)
    subst j
    have hef : e = f := by
      by_cases hi : i.val = 0
      · by_cases hk : i.val + 1 = k
        · apply Subtype.ext
          apply Prod.ext
          · simpa [edgeVertex, hi] using h₁
          · simpa [edgeVertex, hk, show k ≠ 0 by omega] using h₂
        · simpa [edgeVertex, hk] using h₂
      · simpa [edgeVertex, hi, show i.val ≠ k by omega] using h₁
    exact Prod.ext hef rfl
  · have hp := congrArg (position J c k) h₁
    have hq := congrArg (position J c k) h₂
    simp only [position_edgeVertex, Fin.val_castSucc, Fin.val_succ] at hp hq
    omega

theorem segment_surjective (k : ℕ) : Function.Surjective (segment J c k) := by
  rintro ⟨⟨x, y⟩, h⟩
  obtain ⟨e, i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := (adj_iff_segments J c k x y).mp h
  · exact ⟨(e, i), rfl⟩
  · exact ⟨(e, i), Subtype.ext Sym2.eq_swap⟩

/-- Exact edge decomposition; in particular no two paths share an edge. -/
noncomputable def edgeEquiv (k : ℕ) :
    (OrientedEdge J c × Fin k) ≃ (graph J c k).edgeSet :=
  Equiv.ofBijective (segment J c k) ⟨segment_injective J c k, segment_surjective J c k⟩

theorem card_edges [Finite V] (k : ℕ) :
    Nat.card (graph J c k).edgeSet = k * Nat.card J.edgeSet := by
  rw [← Nat.card_congr (edgeEquiv J c k), Nat.card_prod, Nat.card_fin,
    Nat.card_congr (orientedEdgeEquiv J c), Nat.mul_comm]

/-- The Boolean parity of a path position. -/
def parity (n : ℕ) : Bool := decide (n % 2 = 1)

@[simp] theorem parity_zero : parity 0 = false := rfl
@[simp] theorem parity_one : parity 1 = true := rfl

theorem parity_succ_ne (n : ℕ) : parity n ≠ parity (n + 1) := by
  by_cases hn : n % 2 = 1
  · have hs : (n + 1) % 2 ≠ 1 := by omega
    simp [parity, hn, hs]
  · have hs : (n + 1) % 2 = 1 := by omega
    simp [parity, hn, hs]

/-- Color of an old vertex. Odd lengths retain the original coloring; even
lengths put all old vertices on the false side. -/
def oldColor (k : ℕ) (b : Bool) : Bool := if b then parity k else false

@[simp] theorem oldColor_false (k : ℕ) : oldColor k false = false := rfl
@[simp] theorem oldColor_true (k : ℕ) : oldColor k true = parity k := rfl

theorem oldColor_of_even {k : ℕ} (hk : k % 2 = 0) (b : Bool) :
    oldColor k b = false := by cases b <;> simp [oldColor, parity, hk]

theorem oldColor_of_odd {k : ℕ} (hk : k % 2 = 1) (b : Bool) :
    oldColor k b = b := by cases b <;> simp [oldColor, parity, hk]

/-- The explicit bipartition works for both parities, and even for length zero. -/
def bicoloring (k : ℕ) : (graph J c k).Coloring Bool where
  toFun v := parity (position J c k v)
  map_rel' := by
    intro x y h
    change parity (position J c k x) ≠ parity (position J c k y)
    obtain ⟨e, i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := (adj_iff_segments J c k x y).mp h
    · simpa using parity_succ_ne i.val
    · simpa using (parity_succ_ne i.val).symm

@[simp] theorem bicoloring_old (k : ℕ) (v : V) :
    bicoloring J c k (old J c v) = oldColor k (c v) := by
  change parity (if c v then k else 0) = _
  cases c v <;> rfl

@[simp] theorem bicoloring_inner (k : ℕ) (e : OrientedEdge J c) (i : Fin (k - 1)) :
    bicoloring J c k (inner J c e i) = parity (i.val + 1) := rfl

theorem isBipartite (k : ℕ) : (graph J c k).IsBipartite :=
  ⟨(graph J c k).recolorOfEquiv finTwoEquiv.symm (bicoloring J c k)⟩

/-- Reach any specified vertex along a replacement path from its false end. -/
theorem reachable_edgeVertex (k : ℕ) (e : OrientedEdge J c) (i : Fin (k + 1)) :
    (graph J c k).Reachable (old J c e.val.1) (edgeVertex J c k e i) := by
  induction i using Fin.induction with
  | zero => simp
  | succ i ih => exact ih.trans (edgeVertex_adj J c k e i).reachable

theorem reachable_old_of_adj {k : ℕ} (hk : 0 < k) {x y : V} (h : J.Adj x y) :
    (graph J c k).Reachable (old J c x) (old J c y) := by
  have hn := c.valid h
  cases hx : c x <;> cases hy : c y
  · exact (hn (hx.trans hy.symm)).elim
  · have ht := reachable_edgeVertex J c k ⟨(x, y), h, hx, hy⟩ (Fin.last k)
    have he := edgeVertex_last J c hk (⟨(x, y), h, hx, hy⟩ : OrientedEdge J c)
    exact he ▸ ht
  · have ht := reachable_edgeVertex J c k ⟨(y, x), h.symm, hy, hx⟩ (Fin.last k)
    have he := edgeVertex_last J c hk (⟨(y, x), h.symm, hy, hx⟩ : OrientedEdge J c)
    exact (he ▸ ht).symm
  · exact (hn (hx.trans hy.symm)).elim

theorem reachable_old {k : ℕ} (hk : 0 < k) {x y : V} (h : J.Reachable x y) :
    (graph J c k).Reachable (old J c x) (old J c y) := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact .refl _
  | cons h p ih => exact (reachable_old_of_adj J c hk h).trans ih

/-- Subdivision preserves connectedness for every positive length. -/
theorem connected {k : ℕ} (hk : 0 < k) (h : J.Connected) :
    (graph J c k).Connected := by
  obtain ⟨x⟩ := h.nonempty
  rw [connected_iff_exists_forall_reachable]
  refine ⟨old J c x, ?_⟩
  rintro (y | ⟨e, i⟩)
  · exact reachable_old J c hk (h x y)
  · exact (reachable_old J c hk (h x e.val.1)).trans
      (by simpa using reachable_edgeVertex J c k e ⟨i.val + 1, by omega⟩)

/-- At length one the subdivision is canonically the original graph. -/
def oneIso : graph J c 1 ≃g J where
  toFun := fun v => match v with
    | .inl x => x
    | .inr (_, i) => Fin.elim0 i
  invFun := old J c
  left_inv := by rintro (x | ⟨e, i⟩); rfl; exact Fin.elim0 i
  right_inv := fun _ => rfl
  map_rel_iff' := by
    rintro (x | ⟨e, i⟩) (y | ⟨f, j⟩)
    · simp [graph, Adj]
    · exact Fin.elim0 j
    · exact Fin.elim0 i
    · exact Fin.elim0 i

/-- Transport an oriented edge along a color-preserving graph homomorphism. -/
def mapEdge {K : SimpleGraph W} (d : K.Coloring Bool) (f : J →g K)
    (hc : ∀ v, d (f v) = c v) (e : OrientedEdge J c) : OrientedEdge K d :=
  ⟨(f e.val.1, f e.val.2), f.map_adj e.property.1,
    (hc e.val.1).trans e.property.2.1, (hc e.val.2).trans e.property.2.2⟩

theorem mapEdge_injective {K : SimpleGraph W} (d : K.Coloring Bool) (f : J →g K)
    (hc : ∀ v, d (f v) = c v) (hf : Function.Injective f) :
    Function.Injective (mapEdge J c d f hc) := by
  intro e e' h
  apply Subtype.ext
  exact Prod.ext (hf (congrArg (fun e => e.val.1) h))
    (hf (congrArg (fun e => e.val.2) h))

/-- Functorial vertex map for canonical subdivisions. -/
def mapVertex {K : SimpleGraph W} (d : K.Coloring Bool) (f : J →g K)
    (hc : ∀ v, d (f v) = c v) (k : ℕ) : Vertex J c k → Vertex K d k
  | .inl x => .inl (f x)
  | .inr (e, i) => .inr (mapEdge J c d f hc e, i)

/-- Color-preserving graph maps lift to all subdivision lengths. -/
def mapHom {K : SimpleGraph W} (d : K.Coloring Bool) (f : J →g K)
    (hc : ∀ v, d (f v) = c v) (k : ℕ) : graph J c k →g graph K d k where
  toFun := mapVertex J c d f hc k
  map_rel' := by
    rintro (x | ⟨e, i⟩) (y | ⟨e', j⟩) h
    · exact ⟨h.1, f.map_adj h.2⟩
    · rcases h with ⟨hi, rfl⟩ | ⟨hi, rfl⟩
      · exact Or.inl ⟨hi, rfl⟩
      · exact Or.inr ⟨hi, rfl⟩
    · rcases h with ⟨hi, rfl⟩ | ⟨hi, rfl⟩
      · exact Or.inl ⟨hi, rfl⟩
      · exact Or.inr ⟨hi, rfl⟩
    · exact ⟨congrArg (mapEdge J c d f hc) h.1, h.2⟩

theorem mapVertex_injective {K : SimpleGraph W} (d : K.Coloring Bool) (f : J →g K)
    (hc : ∀ v, d (f v) = c v) (hf : Function.Injective f) (k : ℕ) :
    Function.Injective (mapVertex J c d f hc k) := by
  rintro (x | ⟨e, i⟩) (y | ⟨e', j⟩) h
  · exact congrArg Sum.inl (hf (Sum.inl.inj h))
  · cases h
  · cases h
  · have hp := Sum.inr.inj h
    have hij : i = j := congrArg Prod.snd hp
    exact congrArg Sum.inr (Prod.ext
      (mapEdge_injective J c d f hc hf (congrArg Prod.fst hp)) hij)

/-- Local incidence test for a labelled path segment. -/
@[simp] theorem mem_segment (k : ℕ) (e : OrientedEdge J c) (i : Fin k)
    (x : Vertex J c k) :
    x ∈ (segment J c k (e, i)).val ↔
      x = edgeVertex J c k e i.castSucc ∨ x = edgeVertex J c k e i.succ := by
  simp [segment]

end Subdivision
end Erdos571Proof
