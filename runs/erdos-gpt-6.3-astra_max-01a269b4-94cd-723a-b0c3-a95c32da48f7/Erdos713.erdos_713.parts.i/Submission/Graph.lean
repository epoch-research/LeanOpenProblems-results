import Submission.Pattern

/-!
# The finite incidence graph of the projection pattern

There is one vertex per joint, even where several tiles meet. Other than the
carriers and these joints, vertices belong to just one tile. The graph only
requires the incidences in `Realizes`: copies need not be induced.
-/

namespace EP713
open SimpleGraph
open scoped Classical

namespace PatternGraph

/-- Indices strictly between the two ends of a tile. -/
abbrev Middle (k : ℕ) := {i : Fin k // 0 < i.val}

/-- The vertices private to one tile. -/
inductive Node (k : ℕ) where
  | pt (i : Middle k) (o : Occ)
  | tr (i : Fin k) (o : Occ)
  | ctr (i : Fin k)
  deriving Fintype

inductive Vertex (k : ℕ) where
  | L
  | M
  | joint (v : Joint)
  | inside (s : Letter) (b : Node k)
  deriving Fintype

variable {k : ℕ}

/-- The initial and terminal points are already vertices of the joint set. -/
def point (k : ℕ) (s : Letter) (i : ℕ) (o : Occ) : Vertex k :=
  if h : 0 < i ∧ i < k then .inside s (.pt ⟨⟨i, h.2⟩, h.1⟩ o)
  else .joint (port s (decide (0 < i)) o)

-- Values beyond the respective finite ranges are immaterial, as for `Tile`.
def transversal (k : ℕ) (s : Letter) (i : ℕ) (o : Occ) : Vertex k :=
  if h : i < k then .inside s (.tr ⟨i, h⟩ o) else .L

def center (k : ℕ) (s : Letter) (i : ℕ) : Vertex k :=
  if h : i < k then .inside s (.ctr ⟨i, h⟩) else .L

/-- Required incidences, oriented from a line to a point. -/
inductive Req (k : ℕ) : Vertex k → Vertex k → Prop where
  | joint (v : Joint) : Req k .L (.joint v)
  | on_car (s : Letter) (i : Middle k) (o : Occ) :
      Req k (carrier .L .M i.val.val) (.inside s (.pt i o))
  | left (s : Letter) (i : ℕ) (hi : i < k) (o : Occ) :
      Req k (transversal k s i o) (point k s i o)
  | right (s : Letter) (i : ℕ) (hi : i < k) (o : Occ) :
      Req k (transversal k s i o) (point k s (i+1) o)
  | center (s : Letter) (i : ℕ) (hi : i < k) (o : Occ) :
      Req k (transversal k s i o) (center k s i)

/-- At either end the incidence with the carrier is already a joint incidence:
`k` even means the last point, like the first, lies on `L`. -/
lemma req_carrier (he : k % 2 = 0) (s : Letter) (i : ℕ) (hi : i ≤ k) (o : Occ) :
    Req k (carrier .L .M i) (point k s i o) := by
  unfold point
  split
  · rename_i h
    exact .on_car s ⟨⟨i, h.2⟩, h.1⟩ o
  · have hcar : i % 2 = 0 := by omega
    simp only [carrier, if_pos hcar]
    exact .joint _

def graph (k : ℕ) : SimpleGraph (Vertex k) := fromRel (Req k)

def color : Vertex k → Fin 2
  | .L | .M | .inside _ (.tr _ _) => 0
  | .joint _ | .inside _ (.pt _ _) | .inside _ (.ctr _) => 1

lemma color_point (s : Letter) (i : ℕ) (o : Occ) : color (point k s i o) = 1 := by
  unfold point
  split <;> rfl

lemma color_carrier (i : ℕ) : color (k := k) (carrier .L .M i) = 0 := by
  unfold carrier
  split <;> rfl

lemma Req.colors {u v : Vertex k} (h : Req k u v) : color u ≠ color v := by
  cases h <;> simp [↓color_carrier, ↓color_point, transversal, PatternGraph.center, color, *]

lemma Req.adj {u v : Vertex k} (h : Req k u v) : (graph k).Adj u v :=
  ⟨fun e => h.colors (congrArg color e), .inl h⟩

lemma bipartite (k : ℕ) : (graph k).IsBipartite := by
  refine ⟨Coloring.mk color ?_⟩
  intro u v h
  rcases h.2 with h | h
  · exact h.colors
  · exact h.colors.symm

lemma two_edges (k : ℕ) : 2 ≤ (graph k).edgeFinset.card := by
  have mem (v : Joint) : s(Vertex.L, Vertex.joint v) ∈ (graph k).edgeFinset :=
    mem_edgeFinset.mpr (((graph k).mem_edgeSet).mpr (Req.joint v).adj)
  exact Finset.one_lt_card.mpr
    ⟨_, mem none, _, mem (some (false, 0, 0)), by simp⟩

/-! ## Reading a realization from a copy -/

variable {V : Type} {G : SimpleGraph V}

lemma map_carrier (f : Vertex k → V) (i : ℕ) :
    f (carrier .L .M i) = carrier (f .L) (f .M) i := by
  unfold carrier
  split <;> rfl

/-- Even the endpoints for different occurrences of *one* letter are distinct. -/
lemma point_inj {s : Letter} {i j : ℕ} {o r : Occ} (hi : i ≤ k) (hj : j ≤ k)
    (h : point k s i o = point k s j r) : i = j ∧ o = r := by
  unfold point at h
  split at h <;> split at h
  · simpa using h
  · contradiction
  · contradiction
  · have he : (decide (0 < i), o) = (decide (0 < j), r) :=
      port_injective s (Vertex.joint.inj h)
    simp at he
    exact ⟨by omega, he.2⟩

def read (f : Vertex k → V) (s : Letter) : Tile V where
  p i o := f (point k s i o)
  t i o := f (transversal k s i o)
  c i := f (center k s i)

lemma read_inner {f : Vertex k → V} {s : Letter} {z : V}
    (h : (read f s).Inner k z) : ∃ b, f (.inside s b) = z := by
  rcases h with ⟨i, hi, rfl⟩ | ⟨i, o, hi, rfl⟩ | ⟨i, o, hi, hi', rfl⟩
  · exact ⟨.ctr ⟨i, hi⟩, by simp [read, center, hi]⟩
  · exact ⟨.tr ⟨i, hi⟩ o, by simp [read, transversal, hi]⟩
  · exact ⟨.pt ⟨⟨i, hi'⟩, hi⟩ o, by simp [read, point, hi, hi']⟩

lemma read_valid (he : k % 2 = 0) (f : (graph k).Copy G) (s : Letter) :
    (read f s).Valid G (f .L) (f .M) k := by
  have hf : Function.Injective f := f.injective
  have adj {u v : Vertex k} (h : Req k u v) : G.Adj (f u) (f v) := f.toHom.map_adj h.adj
  refine {
    on_car := ?_
    left := fun i hi o => adj (.left s i hi o)
    right := fun i hi o => adj (.right s i hi o)
    center := fun i hi o => adj (.center s i hi o)
    pp := fun i j hi hj o r e => point_inj hi hj (hf e)
    tt := ?_
    cc := ?_
    pt := ?_
    pc := ?_
    tc := ?_
    p_car := ?_
    t_car := ?_
    c_car := ?_ }
  · intro i hi o
    rw [← map_carrier]
    exact adj (req_carrier he s i hi o)
  · intro i j hi hj o r
    simp [read, hf.eq_iff, transversal, hi, hj]
  · intro i j hi hj
    simp [read, hf.eq_iff, center, hi, hj]
  · intro i j hi hj o r
    simp [read, hf.eq_iff, point, transversal, hj]
    split <;> simp
  · intro i j hi hj o
    simp [read, hf.eq_iff, point, center, hj]
    split <;> simp
  · intro i j hi hj o
    simp [read, hf.eq_iff, transversal, center, hi, hj]
  · intro i hi o
    simp [read, hf.eq_iff, point]
    split <;> simp
  · intro i hi o
    simp [read, hf.eq_iff, transversal, hi]
  · intro i hi
    simp [read, hf.eq_iff, center, hi]

lemma contains_of_copy (hk : 0 < k) (he : k % 2 = 0) (f : (graph k).Copy G) : Contains G k := by
  have hf : Function.Injective f := f.injective
  refine ⟨f .L, f .M, fun v => f (.joint v), read f, {
    lm := hf.ne (by simp)
    distinct := fun _ _ e => Vertex.joint.inj (hf e)
    car := fun v => by simp [hf.eq_iff]
    on_l := fun v => f.toHom.map_adj (Req.joint v).adj
    valid := read_valid he f
    start := fun s o => by simp [read, point]
    finish := fun s o => by simp [read, point, hk]
    separate := ?_
    apart := ?_ }⟩
  · intro s z h v
    obtain ⟨b, rfl⟩ := read_inner h
    exact hf.ne (by simp)
  · intro s t hst z hs ht
    obtain ⟨b, rfl⟩ := read_inner hs
    obtain ⟨c, e⟩ := read_inner ht
    exact hst (Vertex.inside.inj (hf e.symm)).1

/-! ## Building a copy from a realization -/

variable {L M : V} {x : Joint → V} {a : Letter → Tile V}

def Node.eval (d : Tile V) : Node k → V
  | .pt i o => d.p i.val.val o
  | .tr i o => d.t i.val o
  | .ctr i => d.c i.val

lemma Node.eval_inner (d : Tile V) (b : Node k) : d.Inner k (b.eval d) := by
  cases b with
  | pt i o => exact .inr (.inr ⟨_, o, i.property, i.val.isLt, rfl⟩)
  | tr i o => exact .inr (.inl ⟨_, o, i.isLt, rfl⟩)
  | ctr i => exact .inl ⟨_, i.isLt, rfl⟩

lemma Node.eval_car {d : Tile V} (h : d.Valid G L M k) (b : Node k) :
    b.eval d ≠ L ∧ b.eval d ≠ M := by
  cases b with
  | pt i o => exact h.p_car _ i.val.isLt.le o
  | tr i o => exact h.t_car _ i.isLt o
  | ctr i => exact h.c_car _ i.isLt

/-- Within a single tile the disjointness requirements in `Valid` give injectivity. -/
lemma Node.eval_injective {d : Tile V} (h : d.Valid G L M k) :
    Function.Injective (Node.eval (k := k) d) := by
  rintro (⟨i, o⟩ | ⟨i, o⟩ | ⟨i⟩) (⟨j, r⟩ | ⟨j, r⟩ | ⟨j⟩) e
  · obtain ⟨hij, hor⟩ := h.pp _ _ i.val.isLt.le j.val.isLt.le o r e
    rw [show i = j from Subtype.ext (Fin.ext hij), hor]
  · exact (h.pt _ _ i.val.isLt.le j.isLt o r e).elim
  · exact (h.pc _ _ i.val.isLt.le j.isLt o e).elim
  · exact (h.pt _ _ j.val.isLt.le i.isLt r o e.symm).elim
  · obtain ⟨hij, hor⟩ := h.tt _ _ i.isLt j.isLt o r e
    rw [Fin.ext hij, hor]
  · exact (h.tc _ _ i.isLt j.isLt o e).elim
  · exact (h.pc _ _ j.val.isLt.le i.isLt r e.symm).elim
  · exact (h.tc _ _ j.isLt i.isLt r e.symm).elim
  · exact congrArg Node.ctr (Fin.ext (h.cc _ _ i.isLt j.isLt e))

def assign (k : ℕ) (L M : V) (x : Joint → V) (a : Letter → Tile V) : Vertex k → V
  | .L => L
  | .M => M
  | .joint v => x v
  | .inside s b => b.eval (a s)

lemma assign_injective (h : Realizes G k L M x a) :
    Function.Injective (assign k L M x a) := by
  rintro (⟨⟩ | ⟨⟩ | ⟨v⟩ | ⟨s, b⟩) (⟨⟩ | ⟨⟩ | ⟨w⟩ | ⟨t, c⟩) e
  · rfl
  · exact (h.lm e).elim
  · exact ((h.car w).1 e.symm).elim
  · exact ((c.eval_car (h.valid t)).1 e.symm).elim
  · exact (h.lm e.symm).elim
  · rfl
  · exact ((h.car w).2 e.symm).elim
  · exact ((c.eval_car (h.valid t)).2 e.symm).elim
  · exact ((h.car v).1 e).elim
  · exact ((h.car v).2 e).elim
  · exact congrArg Vertex.joint (h.distinct e)
  · exact (h.separate t _ (c.eval_inner _) v e.symm).elim
  · exact ((b.eval_car (h.valid s)).1 e).elim
  · exact ((b.eval_car (h.valid s)).2 e).elim
  · exact (h.separate s _ (b.eval_inner _) w e).elim
  · by_cases hst : s = t
    · subst t
      exact congrArg (Vertex.inside s) (Node.eval_injective (h.valid s) e)
    · have hn := h.apart s t hst _ (b.eval_inner (a s))
      change b.eval (a s) = c.eval (a t) at e
      rw [e] at hn
      exact (hn (c.eval_inner _)).elim

lemma assign_point (h : Realizes G k L M x a) (s : Letter) (i : ℕ) (hi : i ≤ k) (o : Occ) :
    assign k L M x a (point k s i o) = (a s).p i o := by
  by_cases hpos : 0 < i
  · obtain hlt | rfl := lt_or_eq_of_le hi
    · simp [point, hpos, hlt, assign, Node.eval]
    · simp [point, hpos, assign, h.finish]
  · have : i = 0 := by omega
    subst i
    simp [point, assign, h.start]

lemma assign_req (h : Realizes G k L M x a) {u v : Vertex k} (e : Req k u v) :
    G.Adj (assign k L M x a u) (assign k L M x a v) := by
  cases e with
  | joint v => exact h.on_l v
  | on_car s i o =>
    rw [map_carrier (assign k L M x a)]
    exact (h.valid s).on_car _ i.val.isLt.le o
  | left s i hi o =>
    rw [assign_point h s i hi.le]
    simpa [transversal, hi, assign, Node.eval] using (h.valid s).left i hi o
  | right s i hi o =>
    rw [assign_point h s (i+1) hi]
    simpa [transversal, hi, assign, Node.eval] using (h.valid s).right i hi o
  | center s i hi o =>
    simpa [transversal, center, hi, assign, Node.eval] using (h.valid s).center i hi o

lemma isContained_of_contains (h : Contains G k) : graph k ⊑ G := by
  obtain ⟨L, M, x, a, h⟩ := h
  refine ⟨⟨⟨assign k L M x a, ?_⟩, assign_injective h⟩⟩
  intro u v e
  rcases e.2 with e | e
  · exact assign_req h e
  · exact (assign_req h e).symm

lemma isContained_iff (hk : 0 < k) (he : k % 2 = 0) : graph k ⊑ G ↔ Contains G k :=
  ⟨fun ⟨f⟩ => contains_of_copy hk he f, isContained_of_contains⟩

end PatternGraph

/-- Existential packaging of the finite forbidden graph. -/
theorem pattern_graph (k : ℕ) (hk : 0 < k) (he : k % 2 = 0) :
    ∃ (q : ℕ) (H : SimpleGraph (Fin q)), H.IsBipartite ∧ 2 ≤ H.edgeFinset.card ∧
      ∀ {V : Type} (G : SimpleGraph V), H.Free G ↔ ¬ Contains G k := by
  let F := PatternGraph.graph k
  refine ⟨Fintype.card (PatternGraph.Vertex k), F.overFin rfl, ?_, ?_, ?_⟩
  · exact Colorable.of_hom (F.overFinIso rfl).symm.toHom (PatternGraph.bipartite k)
  · rw [← (F.overFinIso rfl).card_edgeFinset_eq]
    exact PatternGraph.two_edges k
  · intro V G
    rw [← free_congr_left (F.overFinIso rfl)]
    exact (PatternGraph.isContained_iff hk he).not

end EP713
