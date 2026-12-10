import FormalConjecturesUtil

/-!
# A robust connector in layered reservoirs

Deleting few edges produces few vertices of large deleted degree. In a hierarchy in which every
non-base vertex has many lower-layer neighbours, this gives short paths even after removing an
extra set of forbidden vertices. Both terminal edges touch the reservoir, not each other.
-/

namespace Erdos184Prep

open Finset SimpleGraph
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

private def RouteOK {G : SimpleGraph V} {u v : V} (p : G.Walk u v)
    (A K : Finset V) (F : Finset (Sym2 V)) : Prop :=
  (∀ t ∈ p.support, t ∈ A) ∧ (∀ e ∈ p.edges, e ∉ F ∧ ∃ t ∈ K, t ∈ e)

omit [Fintype V] [DecidableEq V] in
private lemma routeOK_cons {G : SimpleGraph V} {u v w : V} {p : G.Walk v w}
    {A K : Finset V} {F : Finset (Sym2 V)} (h : G.Adj u v)
    (hu : u ∈ A) (he : s(u,v) ∉ F ∧ ∃ t ∈ K, t ∈ s(u,v))
    (hp : RouteOK p A K F) : RouteOK (p.cons h) A K F := by
  constructor
  · intro t ht
    rw [Walk.support_cons, List.mem_cons] at ht
    exact ht.elim (· ▸ hu) (hp.1 _)
  · intro e he'
    rw [Walk.edges_cons, List.mem_cons] at he'
    exact he'.elim (· ▸ he) (hp.2 _)

/-- Output of a deterministic layered search in the reservoir `S`. Both terminal edges meet `S`.
`m` is the supply of predecessors, `d` is the overload cutoff. `F` need not be a graph:
it is an arbitrary finite set of edges not touching either endpoint. -/
lemma layered_connector (G : SimpleGraph V) {x y : V} (S W : Finset V)
    (F : Finset (Sym2 V)) (rank : V → ℕ) (L m d : ℕ)
    (hFx : ∀ e ∈ F, x ∉ e) (hFy : ∀ e ∈ F, y ∉ e)
    (hlen : ∀ z ∈ S, rank z ≤ L)
    (hbase : ∀ z ∈ S, rank z = 0 → G.Adj z x)
    (hstep : ∀ z ∈ S, 0 < rank z → m < (S.filter (fun u => G.Adj z u ∧ rank u < rank z)).card)
    (hstart : m < (S.filter (fun u => G.Adj y u)).card)
    (hd : 0 < d) (hbudget : W.card + 2 * F.card / d + d ≤ m) :
    ∃ p : G.Walk x y, p.IsPath ∧ p.length ≤ L + 2 ∧
      (∀ t ∈ p.support, t = x ∨ t = y ∨ t ∈ S \ W) ∧
      (∀ e ∈ p.edges, e ∉ F ∧ ∃ t ∈ S \ W, t ∈ e) := by
  classical
  let H : SimpleGraph V := fromEdgeSet (F : Set (Sym2 V))
  have hHsub : H.edgeFinset ⊆ F := by
    intro e he
    have h := mem_edgeFinset.1 he
    rw [show H.edgeSet = (F : Set (Sym2 V)) \ Sym2.diagSet from edgeSet_fromEdgeSet _] at h
    exact h.1
  let T := univ.filter (fun z : V => d < H.degree z)
  have hT : T.card ≤ 2 * F.card / d := by
    apply (Nat.le_div_iff_mul_le hd).2
    calc T.card * d = ∑ _z ∈ T, d := by simp
         _ ≤ ∑ z ∈ T, H.degree z := sum_le_sum fun z hz => (mem_filter.mp hz).2.le
         _ ≤ ∑ z, H.degree z := sum_le_sum_of_subset (subset_univ T)
         _ = 2 * H.edgeFinset.card := by convert! H.sum_degrees_eq_twice_card_edges using 1 <;> congr 5 <;> exact Subsingleton.elim _ _
         _ ≤ 2 * F.card := Nat.mul_le_mul_left _ (card_le_card hHsub)
  let A := insert x (insert y (S \ W))
  have small_bad : (W ∪ T).card ≤ W.card + 2 * F.card / d :=
    (card_union_le _ _).trans (Nat.add_le_add_left hT _)
  have safe_step (z : V) (hzS : z ∈ S) (hzT : z ∉ T) (hzpos : 0 < rank z) :
      ∃ w, w ∈ S \ W ∧ w ∉ T ∧ G.Adj z w ∧ rank w < rank z ∧ s(z,w) ∉ F := by
    have hdeg : H.degree z ≤ d := le_of_not_gt fun h => hzT (mem_filter.2 ⟨mem_univ _,h⟩)
    have hb : ((W ∪ T) ∪ H.neighborFinset z).card ≤ m :=
      (card_union_le _ _).trans <| (Nat.add_le_add small_bad hdeg).trans hbudget
    obtain ⟨w, hpre, hw⟩ := exists_mem_notMem_of_card_lt_card <| hb.trans_lt (hstep z hzS hzpos)
    obtain ⟨hwS, hwG, hwdec⟩ := mem_filter.1 hpre
    have hwW : w ∉ W := fun h => hw (mem_union_left _ (mem_union_left _ h))
    have hwT : w ∉ T := fun h => hw (mem_union_left _ (mem_union_right _ h))
    have hwH : ¬ H.Adj z w := fun h => hw (mem_union_right _ ((H.mem_neighborFinset _ _).2 h))
    exact ⟨w, mem_sdiff.2 ⟨hwS, hwW⟩, hwT, hwG, hwdec,
      fun he => hwH ((fromEdgeSet_adj _).2 ⟨he,hwG.ne⟩)⟩
  have descend (j : ℕ) : ∀ z ∈ S \ W, z ∉ T → rank z = j →
      ∃ p : G.Walk z x, p.length ≤ j + 1 ∧ RouteOK p A (S \ W) F := by
    induction j using Nat.strong_induction_on with
    | h j ih =>
      intro z hz hzT hzj
      have hzS := (mem_sdiff.1 hz).1
      have hza : z ∈ A := mem_insert_of_mem (mem_insert_of_mem hz)
      by_cases hj : j = 0
      · have haz := hbase z hzS (hzj.trans hj)
        refine ⟨Walk.cons haz Walk.nil, by simp, routeOK_cons haz hza ?_ ?_⟩
        · exact ⟨fun he => hFx _ he (by simp), z, hz, by simp⟩
        · simp [RouteOK, A]
      · obtain ⟨w, hw, hwT, hzw, hdec, hF⟩ := safe_step z hzS hzT (by omega)
        obtain ⟨p, hplen, hp⟩ := ih (rank w) (by omega) w hw hwT rfl
        refine ⟨p.cons hzw, by simp only [Walk.length_cons]; omega, routeOK_cons hzw hza ?_ hp⟩
        exact ⟨hF, z, hz, by simp⟩
  have hbound : (W ∪ T).card < (S.filter fun u => G.Adj y u).card :=
    (small_bad.trans (by omega)).trans_lt hstart
  obtain ⟨z, hpre, hz⟩ := exists_mem_notMem_of_card_lt_card hbound
  obtain ⟨hzS, hyz⟩ := mem_filter.1 hpre
  have hzK : z ∈ S \ W := mem_sdiff.2 ⟨hzS, fun h => hz (mem_union_left _ h)⟩
  obtain ⟨p, hplen, hp⟩ := descend (rank z) z hzK (fun h => hz (mem_union_right _ h)) rfl
  let q : G.Walk y x := p.cons hyz
  have hq : RouteOK q A (S \ W) F := routeOK_cons hyz (by simp [A])
    ⟨fun he => hFy _ he (by simp), z, hzK, by simp⟩ hp
  have hlen' : q.length ≤ L + 2 := by
    dsimp [q, Walk.length]
    have := hlen z hzS
    omega
  refine ⟨q.bypass.reverse, q.bypass_isPath.reverse, ?_, ?_, ?_⟩
  · simpa using q.length_bypass_le_length.trans hlen'
  · intro t ht
    have ht' : t ∈ q.bypass.support := by simpa using ht
    simpa [A] using hq.1 t (q.support_bypass_subset_support ht')
  · intro e he
    have he' : e ∈ q.bypass.edges := by simpa using he
    exact hq.2 e (q.edges_bypass_subset_edges he')

end Erdos184Prep
