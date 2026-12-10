import Submission.Host
import Submission.Erdos571CleanReindex

/-!
# Globally named pieces of a guarded chain

A `Piece` is a finite set of **whole** strands. It has no implicit vertices or
edges. Thus union/restriction keeps the names even for pieces starting in the
middle of a word. Path coordinates are actual distances from the initial
core, not zero-based indices of internal vertices.
-/
namespace E571.Chain
open Finset SimpleGraph Erdos571Clean

inductive Role where
  | core (i : ℕ)
  | guard (i : ℕ)
  | link (i step : ℕ)
  | arm (i j step : ℕ)
  deriving DecidableEq, Repr

inductive Strand where
  | guard (i : ℕ)
  | link (i : ℕ)
  | arm (i j : ℕ)
  deriving DecidableEq, Repr

abbrev Piece := Finset Strand

namespace Strand
@[simp] def index : Strand → ℕ
  | guard i | link i | arm i _ => i

@[simp] def len (k : ℕ) : Strand → ℕ
  | guard _ => 1
  | link _ | arm _ _ => k

/-- Coordinate zero is the common core; coordinate `k` of link `i` is core `i+1`. -/
def point (k : ℕ) (s : Strand) (d : ℕ) : Role :=
  if d = 0 then .core s.index else match s with
    | .guard i => .guard i
    | .link i => if d = k then .core (i+1) else .link i d
    | .arm i j => .arm i j d

@[simp] theorem point_zero (k : ℕ) (s : Strand) : s.point k 0 = .core s.index := by simp [point]
@[simp] theorem point_guard (k i : ℕ) : (guard i).point k 1 = .guard i := rfl
@[simp] theorem point_link_end {k : ℕ} (hk : 0 < k) (i : ℕ) :
    (link i).point k k = .core (i+1) := by simp [point,hk.ne']
@[simp] theorem point_arm_end {k : ℕ} (hk : 0 < k) (i j : ℕ) :
    (arm i j).point k k = .arm i j k := by simp [point,hk.ne']
end Strand

/-- Integer coordinate used only for the bipartition and for orienting edges. -/
@[simp] def Role.depth (k : ℕ) : Role → ℕ
  | .core i => k*i
  | .guard i => k*i + 1
  | .link i d | .arm i _ d => k*i + d

theorem depth_point {k d : ℕ} {s : Strand} (h : d ≤ s.len k) :
    (s.point k d).depth k = k*s.index + d := by
  by_cases hz : d = 0
  · subst d; simp
  cases s with
  | guard i => have : d = 1 := by simp at h; omega
               simp [this,Strand.point]
  | link i =>
    by_cases he : d = k
    · subst d; simp [Strand.point,hz,Nat.mul_succ]
    · simp [Strand.point,hz,he]
  | arm i j => simp [Strand.point,hz]

theorem point_injOn {k : ℕ} (s : Strand) : Set.InjOn (s.point k) (Set.Iic (s.len k)) := by
  intro x hx y hy h
  simpa only [depth_point hx, depth_point hy, Nat.add_right_inj] using congrArg (Role.depth k) h

/-- Different oriented edge positions have different child names, even on
consecutive links. -/
theorem child_injective {k d e : ℕ} {s r : Strand} (hd : d < s.len k) (he : e < r.len k)
    (h : s.point k (d+1) = r.point k (e+1)) : s = r ∧ d = e := by
  cases s <;> cases r <;> simp [Strand.point] at * <;> (try split_ifs at h) <;> simp_all; omega

/-- The permanent leaves; a test can additionally root some outside cores. -/
def Permanent (k : ℕ) : Role → Prop
  | .guard _ => True
  | .arm _ _ d => d = k
  | _ => False

instance (k : ℕ) (x : Role) : Decidable (Permanent k x) := by cases x <;> unfold Permanent <;> infer_instance

/-- Fix the colour of *absolute* core zero. This one bit works without any
change of coordinates on restrictions. -/
def side (k : ℕ) (base : Bool) (v : Role) := xor base (decide (v.depth k % 2 = 1))

theorem side_step {k d : ℕ} {s : Strand} (base : Bool) (hd : d < s.len k) :
    side k base (s.point k d) ≠ side k base (s.point k (d+1)) := by
  simp only [side,depth_point hd.le,depth_point hd]
  by_cases h : (k*s.index + d) % 2 = 1
  · have h' : (k*s.index + (d+1)) % 2 ≠ 1 := by omega
    simp only [decide_eq_true h,decide_eq_false h']; cases base <;> decide
  · have h' : (k*s.index + (d+1)) % 2 = 1 := by omega
    simp only [decide_eq_false h,decide_eq_true h']; cases base <;> decide

/-- `baseAt` converts the prescribed side of core `i` to the absolute bit. -/
def baseAt (k i : ℕ) (b : Bool) := xor b (decide (k*i % 2 = 1))
@[simp] theorem side_baseAt (k i : ℕ) (b : Bool) : side k (baseAt k i b) (.core i) = b := by
  exact (show ∀ a z : Bool, (a ^^ z ^^ z) = a by decide) b _

theorem side_core_of_even {k : ℕ} (hk : Even k) (b : Bool) (i : ℕ) : side k b (.core i) = b := by
  have h := Nat.even_iff.mp (hk.mul_right i)
  simp [side,h]

namespace Piece
/-- Edge names before taking unordered pairs. -/
def steps (S : Piece) (k : ℕ) := S.sigma (fun s => range (s.len k))

def verts (S : Piece) (k : ℕ) : Finset Role :=
  S.biUnion fun s => (range (s.len k + 1)).image (s.point k)

theorem mem_verts {k : ℕ} {S : Piece} {v : Role} : v ∈ verts S k ↔
    ∃ s ∈ S, ∃ d ≤ s.len k, s.point k d = v := by simp [verts]

theorem point_mem {k d : ℕ} {s : Strand} {S : Piece} (hs : s ∈ S) (hd : d ≤ s.len k) :
    s.point k d ∈ verts S k := mem_verts.mpr ⟨s,hs,d,hd,rfl⟩

abbrev Vertex (S : Piece) (k : ℕ) := ↥(verts S k)

def pos {S : Piece} {k : ℕ} (s : Strand) (hs : s ∈ S) (d : ℕ) (hd : d ≤ s.len k) : Vertex S k :=
  ⟨s.point k d,point_mem hs hd⟩

/-- A forward step of a supported strand. -/
def Step (S : Piece) (k : ℕ) (x y : Role) :=
  ∃ s ∈ S, ∃ d < s.len k, s.point k d = x ∧ s.point k (d+1) = y

theorem step_iff_mem {S : Piece} {k : ℕ} {x y : Role} : Step S k x y ↔
    ∃ e ∈ S.steps k, e.1.point k e.2 = x ∧ e.1.point k (e.2+1) = y := by
  constructor
  · rintro ⟨s,hs,d,hd,hx,hy⟩; exact ⟨⟨s,d⟩,by simpa only [steps,mem_sigma,mem_range] using And.intro hs hd,hx,hy⟩
  · rintro ⟨⟨s,d⟩,he,hx,hy⟩; simp only [steps,mem_sigma,mem_range] at he
    exact ⟨s,he.1,d,he.2,hx,hy⟩

instance (S : Piece) (k : ℕ) (x y : Role) : Decidable (Step S k x y) := decidable_of_iff _ step_iff_mem.symm

theorem Step.depth {S : Piece} {k : ℕ} {x y : Role} (h : Step S k x y) :
    y.depth k = x.depth k + 1 := by
  obtain ⟨s,hs,d,hd,rfl,rfl⟩ := h
  rw [depth_point hd,depth_point hd.le, Nat.add_assoc]

theorem Step.not_permanent {S : Piece} {k : ℕ} {x y : Role} (h : Step S k x y) : ¬ Permanent k x := by
  obtain ⟨s,hs,d,hd,rfl,rfl⟩ := h
  by_cases hz : d = 0
  · subst d; simp [Permanent]
  cases s <;> simp only [Strand.len] at hd
  · omega
  · simp [Strand.point,hz,hd.ne,Permanent]
  · simpa [Strand.point,hz,Permanent] using hd.ne

/-- A child in a strand has just one predecessor in the whole supported graph. -/
theorem Step.unique_source {S : Piece} {k : ℕ} {x y z : Role} (a : Step S k x z) (b : Step S k y z) : x = y := by
  obtain ⟨s,hs,d,hd,rfl,hz⟩ := a; obtain ⟨q,hq,e,he,rfl,hz'⟩ := b
  obtain ⟨rfl,rfl⟩ := child_injective hd he (hz.trans hz'.symm); rfl

/-- Only actual strand edges, not the complete bipartite graph of the colours. -/
def graph (S : Piece) (k : ℕ) : SimpleGraph (Vertex S k) where
  Adj x y := Step S k x y ∨ Step S k y x
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => by rcases h with h|h <;> have := h.depth <;> omega⟩

/-- Executable adjacency for an explicit finite graph enumeration. -/
@[instance_reducible] def decidableAdj (S : Piece) (k : ℕ) : DecidableRel (graph S k).Adj := fun _ _ => instDecidableOr

@[simp] theorem adj_iff {S : Piece} {k : ℕ} {x y : Vertex S k} :
    (graph S k).Adj x y ↔ Step S k x y ∨ Step S k y x := Iff.rfl

/-- Permanent roots have at most one neighbour; on the connected nontrivial
words they are leaves, including all the detached satellites' guard roots. -/
theorem permanent_neighbor_unique {S : Piece} {k : ℕ} {x y z : Vertex S k} (hr : Permanent k z.val)
    (hx : (S.graph k).Adj x z) (hy : (S.graph k).Adj y z) : x = y := by
  apply Subtype.ext
  apply Step.unique_source (hx.resolve_right (fun h => h.not_permanent hr)) (hy.resolve_right (fun h => h.not_permanent hr))

theorem adj_pos {S : Piece} {k d : ℕ} {s : Strand} (hs : s ∈ S) (hd : d < s.len k) :
    (graph S k).Adj (pos s hs d hd.le) (pos s hs (d+1) hd) := Or.inl ⟨s,hs,d,hd,rfl,rfl⟩

theorem reach_pos {S : Piece} {k : ℕ} {s : Strand} (hs : s ∈ S) (d : ℕ) (hd : d ≤ s.len k) :
    (graph S k).Reachable (pos s hs 0 (Nat.zero_le _)) (pos s hs d hd) := by
  induction d with
  | zero => rfl
  | succ d ih => exact (ih (by omega)).trans (adj_pos hs hd).reachable

theorem side_adj {S : Piece} {k : ℕ} {x y : Vertex S k} (b : Bool) (h : (graph S k).Adj x y) :
    side k b x ≠ side k b y := by
  rcases h with ⟨s,_,d,hd,h,h'⟩|⟨s,_,d,hd,h,h'⟩
  · rw [← h, ← h']; exact side_step b hd
  · rw [← h, ← h']; exact (side_step b hd).symm

theorem bipartite (S : Piece) (k : ℕ) : (graph S k).IsBipartite := by
  simpa using (Coloring.mk (fun v : Vertex S k => side k false v.val)
    (fun h => side_adj false h) : (graph S k).Coloring Bool).colorable

/-- A rooted piece. For standalone satellites use `Permanent k`; for a tile
test also share the active cores. -/
def roots (S : Piece) (k : ℕ) (r : Role → Prop) [DecidablePred r] : Finset (Vertex S k) :=
  univ.filter fun v => r v.val

@[simp] theorem mem_roots {S : Piece} {k : ℕ} {r : Role → Prop} [DecidablePred r] {v : Vertex S k} :
    v ∈ roots S k r ↔ r v.val := by simp [roots]

theorem independent (S : Piece) (k : ℕ) : (graph S k).IsIndepSet (roots S k (Permanent k)) := by
  intro x hx y hy _ h
  rcases h with h|h
  · exact h.not_permanent (mem_roots.mp hx)
  · exact h.not_permanent (mem_roots.mp hy)

abbrev Power (S : Piece) (k : ℕ) (r : Role → Prop) [DecidablePred r] (t : ℕ) :=
  cleanPower (graph S k) (roots S k r) t

open scoped Classical in
/-- Exact edge count for *any* subcollection; no connectedness assumption. -/
theorem edge_count (S : Piece) (k : ℕ) : (graph S k).edgeFinset.card = ∑ s ∈ S, s.len k := by
  classical
  let D := ↥(steps S k)
  have mem (p : D) : p.val.1 ∈ S ∧ p.val.2 < p.val.1.len k := by simpa [steps] using p.property
  let x (p : D) := pos p.val.1 (mem p).1 p.val.2 (mem p).2.le
  let y (p : D) := pos p.val.1 (mem p).1 (p.val.2+1) (mem p).2
  let f (p : D) : (graph S k).edgeSet := ⟨s(x p,y p), adj_pos (mem p).1 (mem p).2⟩
  have hi : Function.Injective f := by
    intro p q he
    rcases Sym2.eq_iff.mp (congrArg Subtype.val he) with h|h
    · obtain ⟨h₁,h₂⟩ := child_injective (mem p).2 (mem q).2 (congrArg Subtype.val h.2)
      exact Subtype.ext (Sigma.ext h₁ (heq_of_eq h₂))
    · have hp := (show Step S k (x p) (y p) from ⟨_,(mem p).1,_,(mem p).2,rfl,rfl⟩).depth
      have hq := (show Step S k (x q) (y q) from ⟨_,(mem q).1,_,(mem q).2,rfl,rfl⟩).depth
      rw [h.1,h.2] at hp; omega
  have hs : Function.Surjective f := by
    rintro ⟨z,hz⟩
    induction z using Sym2.ind with | _ v w =>
      rcases hz with ⟨s,hs,d,hd,h,h'⟩|⟨s,hs,d,hd,h,h'⟩
      · refine ⟨⟨⟨s,d⟩,by simpa [steps] using And.intro hs hd⟩,Subtype.ext ?_⟩
        exact Sym2.eq_iff.mpr (Or.inl ⟨Subtype.ext h,Subtype.ext h'⟩)
      · refine ⟨⟨⟨s,d⟩,by simpa [steps] using And.intro hs hd⟩,Subtype.ext ?_⟩
        exact Sym2.eq_iff.mpr (Or.inr ⟨Subtype.ext h,Subtype.ext h'⟩)
  rw [edgeFinset_card, ← Fintype.card_congr (Equiv.ofBijective f ⟨hi,hs⟩)]
  exact (Fintype.card_coe (steps S k)).trans (by simp [steps,card_sigma])

end Piece
end E571.Chain
