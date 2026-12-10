import Submission.Core

/-! The live stack of a single lift. `paid` and the actual path partition the
edges already traversed. The potential counts **live** middle positions. -/
namespace EG.Lift
open SimpleGraph

abbrev walkEdges {a b : ℕ} (p : Full.Walk a b) : ES := p.edges.toFinset

def middles (Z : VS) {a b : ℕ} (p : Full.Walk a b) : List ℕ :=
  p.support.filter (fun z ↦ decide (z ∈ Z))

/-- The common junction of an append is counted just once. -/
lemma mids_append {a z b : ℕ} (p : Full.Walk a z) (r : Full.Walk z b) (Z : VS) (hz : z ∈ Z) :
    (middles Z (p.append r)).length + 1 = (middles Z p).length + (middles Z r).length := by
  unfold middles
  rw [Walk.support_append, List.filter_append, List.length_append, Nat.add_assoc]
  congr 1
  conv_rhs => rw [← r.cons_tail_support]
  simp only [List.filter_cons, hz, decide_true, if_true, List.length_cons]

/-- The filtered guard kernel: the old occurrence is past the first `D`
middle positions, even after all previous suffix erasures. -/
lemma guard_pop {x z root : ℕ} (p : Full.Walk x root) (hp : p.IsPath) (e : Full.Adj z x)
    (fresh : s(z,x) ∉ p.edges) (inside : z ∈ p.support) {Z : VS} (hz : z ∈ Z) (D : ℕ)
    (guard : z ∉ (middles Z p).take D) :
    ∃ (q : Full.Walk x z) (r : Full.Walk z root),
      (.cons e q : Full.Walk z z).IsCycle ∧ r.IsPath ∧ D < (middles Z q).length ∧
      q.append r = p ∧ (.cons e q : Full.Walk z z).edges.Disjoint r.edges := by
  let q := p.takeUntil z inside
  let r := p.dropUntil z inside
  have hm : z ∈ middles Z q := List.mem_filter.mpr ⟨q.end_mem_support, by simpa using hz⟩
  have hf : middles Z q <+: middles Z p := (p.support_takeUntil_prefix_support inside).filter _
  have ht : D ≤ (middles Z p).idxOf z :=
    le_of_not_gt fun h ↦ guard ((List.mem_take_iff_idxOf_lt (hf.subset hm)).mpr h)
  rw [← hf.idxOf_eq_of_mem hm] at ht
  refine ⟨q, r, ?_, hp.dropUntil inside, ht.trans_lt (List.idxOf_lt_length_of_mem hm), p.take_spec inside, ?_⟩
  · exact (q.cons_isCycle_iff e).mpr ⟨hp.takeUntil inside, fun h ↦ fresh (p.edges_takeUntil_subset_edges inside h)⟩
  · rw [Walk.edges_cons, List.disjoint_cons_left]
    exact ⟨fun h ↦ fresh (p.edges_dropUntil_subset_edges inside h), hp.isTrail.disjoint_edges_takeUntil_dropUntil inside⟩

structure Live (x root : ℕ) where
  path : Full.Walk x root
  simple : path.IsPath
  paid : ES
  apart : Disjoint paid (walkEdges path)

namespace Live
variable {x root : ℕ}

def all (l : Live x root) : ES := l.paid ∪ walkEdges l.path

noncomputable def bill (l : Live x root) (Z : VS) (D : ℕ) : ℕ := cost l.paid * (D+1) + (middles Z l.path).length

def start (x : ℕ) : Live x x := ⟨.nil, by simp, ∅, by simp⟩

/-- Push to a vertex outside the current path. -/
def push (l : Live x root) {y : ℕ} (e : Full.Adj y x) (newV : y ∉ l.path.support)
    (newE : s(y,x) ∉ l.all) : Live y root where
  path := .cons e l.path
  simple := l.simple.cons newV
  paid := l.paid
  apart := by
    have hy : s(y,x) ∉ l.paid := fun h ↦ newE (Finset.mem_union_left _ h)
    simpa [walkEdges, Walk.edges_cons, hy] using (show s(y,x) ∉ l.paid ∧ Disjoint l.paid (walkEdges l.path) from ⟨hy, l.apart⟩)

@[simp] lemma push_all (l : Live x root) {y : ℕ} (e : Full.Adj y x) (hv he) :
    (l.push e hv he).all = insert s(y,x) l.all := by
  simp [push, all, walkEdges, Walk.edges_cons]

lemma push_bill (l : Live x root) {y : ℕ} (e : Full.Adj y x) (hv he) (Z : VS) (D : ℕ) :
    (l.push e hv he).bill Z D = l.bill Z D + (if y ∈ Z then 1 else 0) := by
  by_cases hy : y ∈ Z <;> simp [push, bill, middles, hy, Nat.add_assoc]

/-- Add a fresh spoke arriving at a guarded middle. When it is already live,
emit an edge-disjoint simple cycle and retain the suffix down to the root. -/
lemma middle (l : Live x root) {z : ℕ} (e : Full.Adj z x) (fresh : s(z,x) ∉ l.all)
    {Z : VS} (hz : z ∈ Z) (D : ℕ) (guard : z ∉ (middles Z l.path).take D) :
    ∃ m : Live z root, m.all = insert s(z,x) l.all ∧ m.bill Z D ≤ l.bill Z D + 1 ∧
      ∀ v ∈ m.path.support, v = z ∨ v ∈ l.path.support := by
  by_cases inside : z ∈ l.path.support
  · have fe : s(z,x) ∉ l.path.edges := fun h ↦ fresh (Finset.mem_union_right _ (List.mem_toFinset.mpr h))
    obtain ⟨q, r, hc, hr, hlong, happ, hdr⟩ := guard_pop l.path l.simple e fe inside hz D guard
    let c : Full.Walk z z := .cons e q
    have hp : walkEdges l.path = walkEdges q ∪ walkEdges r := by rw [← happ]; simp [walkEdges, Walk.edges_append]
    have ce : walkEdges c = insert s(z,x) (walkEdges q) := by simp [c, walkEdges, Walk.edges_cons]
    have d₁ : Disjoint l.paid (walkEdges q) := l.apart.mono_right (hp ▸ Finset.subset_union_left)
    have d₂ : Disjoint l.paid (walkEdges r) := l.apart.mono_right (hp ▸ Finset.subset_union_right)
    have dc : Disjoint l.paid (walkEdges c) := by
      rw [ce, Finset.disjoint_insert_right]; exact ⟨fun h ↦ fresh (Finset.mem_union_left _ h), d₁⟩
    have dr : Disjoint (walkEdges c) (walkEdges r) := List.disjoint_toFinset_iff_disjoint.mpr hdr
    let m : Live z root := ⟨r, hr, l.paid ∪ walkEdges c, Finset.disjoint_union_left.mpr ⟨d₂, dr⟩⟩
    have price := cost_union dc
    have one := cost_piece (Or.inl (show Cycle (walkEdges c) from ⟨z, c, hc, rfl⟩))
    have price' := Nat.mul_le_mul_right (D+1) (show cost (l.paid ∪ walkEdges c) ≤ cost l.paid + 1 by omega)
    rw [Nat.add_mul, Nat.one_mul] at price'
    have cnt := mids_append q r Z hz
    rw [happ] at cnt
    refine ⟨m, ?_, ?_, ?_⟩
    · change (l.paid ∪ walkEdges c) ∪ walkEdges r = insert _ (l.paid ∪ walkEdges l.path)
      rw [ce, hp]; ext; simp only [Finset.mem_insert, Finset.mem_union]; tauto
    · change cost (l.paid ∪ walkEdges c) * (D+1) + (middles Z r).length ≤ _
      unfold bill; omega
    · intro v hv; exact Or.inr (happ ▸ Walk.support_subset_support_append_right q r hv)
  · refine ⟨l.push e inside fresh, push_all .., ?_, ?_⟩
    · simp [push_bill, hz]
    · intro v hv; exact List.mem_cons.mp hv

/-- Only the reserved closing body edge is missing. Freshness excludes a
length-two return; no additional loop erasure is needed. -/
lemma close (l : Live x root) (e : Full.Adj root x) (fresh : s(root,x) ∉ l.all) (Z : VS) (D : ℕ) :
    cost (insert s(root,x) l.all) * (D+1) ≤ l.bill Z D + (D+1) := by
  let c : Full.Walk root root := .cons e l.path
  have hc : c.IsCycle := (l.path.cons_isCycle_iff e).mpr
    ⟨l.simple, fun h ↦ fresh (Finset.mem_union_right _ (List.mem_toFinset.mpr h))⟩
  have ce : walkEdges c = insert s(root,x) (walkEdges l.path) := by simp [walkEdges, c, Walk.edges_cons]
  have hd : Disjoint l.paid (walkEdges c) := by
    rw [ce, Finset.disjoint_insert_right]; exact ⟨fun h ↦ fresh (Finset.mem_union_left _ h), l.apart⟩
  have eqn : insert s(root,x) l.all = l.paid ∪ walkEdges c := by simp [all, ce]
  have h := cost_union hd
  have h₁ := cost_piece (Or.inl (show Cycle (walkEdges c) from ⟨root, c, hc, rfl⟩))
  rw [eqn]
  have h₂ := Nat.mul_le_mul_right (D+1) (show cost (l.paid ∪ walkEdges c) ≤ cost l.paid + 1 by omega)
  rw [Nat.add_mul, Nat.one_mul] at h₂; unfold bill; omega

end Live
end EG.Lift
