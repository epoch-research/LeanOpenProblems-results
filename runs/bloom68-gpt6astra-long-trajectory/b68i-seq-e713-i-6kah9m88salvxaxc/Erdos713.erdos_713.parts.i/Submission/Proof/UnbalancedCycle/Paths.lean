import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Tactic

/-! Elementary exact-length paths and genuine injective eight-cycles.
No extremal theorem is assumed in this file. -/
set_option autoImplicit false
set_option maxHeartbeats 0

open Finset SimpleGraph
namespace UnbalancedCycle
universe u
variable {V : Type u}

/-- Minimum degree on the nonisolated vertices, with isolates retained. -/
def CoreDegree [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj] (k : ℕ) : Prop :=
  ∀ v, H.degree v = 0 ∨ k ≤ H.degree v

lemma CoreDegree.le [Fintype V] {H : SimpleGraph V} [DecidableRel H.Adj]
    {k : ℕ} (h : CoreDegree H k) {v : V} (hv : 0 < H.degree v) : k ≤ H.degree v :=
  (h v).resolve_left (Nat.ne_of_gt hv)

/-- A greedy *simple* path of a prescribed length, avoiding a paid finite set. -/
theorem exists_path_avoiding [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj]
    {k : ℕ} (hc : CoreDegree H k) (S : Finset V) (n : ℕ)
    (hbudget : S.card + n < k) (x : V) (hx : 0 < H.degree x) (hxS : x ∉ S) :
    ∃ (y : V) (p : H.Walk x y), p.IsPath ∧ p.length = n ∧
      ∀ z ∈ p.support, z ∉ S := by
  classical
  induction n generalizing S x with
  | zero => exact ⟨x, .nil, by simp, rfl, by simpa using hxS⟩
  | succ n ih =>
    have hsmall : (insert x S).card < (H.neighborFinset x).card := by
      have := Finset.card_insert_le x S
      have hd := hc.le hx
      rw [H.card_neighborFinset_eq_degree]
      omega
    obtain ⟨y, hy, hyS⟩ := Finset.exists_mem_notMem_of_card_lt_card hsmall
    have hxy : H.Adj x y := H.mem_neighborFinset x y |>.mp hy
    have hyp : 0 < H.degree y := (H.degree_pos_iff_exists_adj y).mpr ⟨x, hxy.symm⟩
    have hbudget' : (insert x S).card + n < k := by
      have := Finset.card_insert_le x S
      omega
    obtain ⟨z, p, hp, hlen, hS⟩ := ih (insert x S) hbudget' y hyp hyS
    have hxnot : x ∉ p.support := by
      intro hxmem
      exact hS x hxmem (mem_insert_self _ _)
    refine ⟨z, .cons hxy p, hp.cons hxnot, by simpa using congrArg Nat.succ hlen, ?_⟩
    intro w hw
    simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hw
    rcases hw with rfl | hw
    · exact hxS
    · exact fun hwS => hS w hw (mem_insert_of_mem hwS)

/-- Closing two internally disjoint simple paths yields an ordinary injective
`cycleGraph 8` copy, not a closed-walk surrogate. -/
theorem copy8_of_paths {G : SimpleGraph V} {x y : V}
    (p : G.Walk x y) (q : G.Walk y x) (hp : p.IsPath) (hq : q.IsPath)
    (hd : p.support.tail.Disjoint q.support.tail) (hlen : p.length + q.length = 8) :
    Nonempty (SimpleGraph.Copy (SimpleGraph.cycleGraph 8) G) := by
  apply (SimpleGraph.cycleGraph_isContained_iff (by decide : 2 < 8)).mpr
  refine ⟨x, p.append q, hp.isCycle_append hq hd (by omega), ?_⟩
  simpa using hlen

lemma start_not_mem_tail {G : SimpleGraph V} {x y : V} {p : G.Walk x y}
    (hp : p.IsPath) : x ∉ p.support.tail := by
  have h := hp.support_nodup
  rw [← p.cons_tail_support, List.nodup_cons] at h
  exact h.1

/-- For a closing path whose internal vertices are strictly below a level,
intersection checking is purely by levels (and the nonrepeated starting vertex). -/
lemma tails_disjoint_of_levels {G : SimpleGraph V} {x y : V}
    (d : V → ℕ) (i : ℕ) (p : G.Walk x y) (q : G.Walk y x)
    (hp : p.IsPath) (hplevel : ∀ v ∈ p.support, i ≤ d v)
    (hqlevel : ∀ v ∈ q.support.tail, v = x ∨ d v < i) :
    p.support.tail.Disjoint q.support.tail := by
  rw [List.disjoint_left]
  intro v hv hvq
  rcases hqlevel v hvq with rfl | hvlt
  · exact start_not_mem_tail hp hv
  · have := hplevel v (List.mem_of_mem_tail hv)
    omega

end UnbalancedCycle
