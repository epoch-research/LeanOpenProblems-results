import FormalConjecturesUtil

/-! # Single path through a sampled CFS reservoir

When a set hits the lower-level neighborhoods of a root's expansion layers heavily, one can
route through that set even after forbidding some vertices and deleting a graph of bounded
degree. Both endpoints are outside the set and there is at least one internal vertex.
-/

namespace Erdos184.CFS

open Finset SimpleGraph SimpleGraph.Walk

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The pool of possible first hops from a vertex. Above level one these are exactly its
neighbors in lower layers, otherwise they are all neighbors. -/
def pool (lvl : V → ℕ) (v : V) : Finset V :=
  (G.neighborFinset v).filter fun z ↦ lvl v ≤ 1 ∨ lvl z < lvl v

/-- The CFS connector oracle for one demand, in an arbitrary forbidden-vertex/forbidden-edge
configuration. The order of endpoints in the resulting walk is `y` (source), `x` (root). -/
theorem route_of_hits {x y : V} (lvl : V → ℕ) {L t d : ℕ}
    (hL : ∀z,lvl z ≤ L) (hzero : ∀z,lvl z = 0 → z = x)
    (hone : ∀z,lvl z = 1 → G.Adj x z)
    (U Z : Finset V) (hy : y ∉ U) (hx : x ∉ U) (hyx : y ≠ x)
    (hhit : ∀z,t ≤ (pool G lvl z ∩ U).card)
    (F : Finset (Sym2 V)) (hF : ∀v,(F.filter (fun e ↦ v ∈ e)).card ≤ d)
    (hroom : Z.card + 2*d < t) :
    ∃ q : G.Walk y x, q.IsPath ∧ 2 ≤ q.length ∧ q.length ≤ L+1 ∧
      (∀v ∈ q.support, v ≠ y → v ≠ x → v ∈ U ∧ v ∉ Z) ∧ ∀ e ∈ q.edges, e ∉ F := by
  classical
  let bad (v : V) := univ.filter fun z : V ↦ s(v,z) ∈ F
  have bcard (v : V) : (bad v).card ≤ d := by
    refine (Finset.card_le_card_of_injOn (s(v,·)) ?_ ?_).trans (hF v)
    · intro z hz
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz).2,Sym2.mem_mk_left _ _⟩
    · intro a _ b _ h
      rcases Sym2.eq_iff.mp h with h | h
      · exact h.2
      · exact h.2.trans h.1
  let ok := fun v : V ↦ v ∈ U ∧ v ∉ Z ∧ s(x,v) ∉ F
  have pick (v : V) : ∃z, ok z ∧ s(v,z) ∉ F ∧ G.Adj v z ∧ (lvl v ≤ 1 ∨ lvl z < lvl v) := by
    have hsum : (Z ∪ bad x ∪ bad v).card < (pool G lvl v ∩ U).card := by
      have h₁ := Finset.card_union_le Z (bad x)
      have h₂ := Finset.card_union_le (Z ∪ bad x) (bad v)
      have := hhit v
      have := bcard x
      have := bcard v
      omega
    obtain ⟨z,hz,hz'⟩ := Finset.exists_mem_notMem_of_card_lt_card hsum
    obtain ⟨hzpool,hzU⟩ := Finset.mem_inter.mp hz
    rcases Finset.mem_filter.mp hzpool with ⟨hza,hzl⟩
    have : z ∉ Z ∧ s(x,z) ∉ F ∧ s(v,z) ∉ F := by simpa [bad, not_or, and_assoc] using hz'
    exact ⟨z, ⟨hzU,this.1,this.2.1⟩,this.2.2,(G.mem_neighborFinset _ _).1 hza,hzl⟩
  have down (k : ℕ) (v : V) (hk : lvl v = k) (hv : ok v) :
      ∃ p : G.Walk v x, p.IsPath ∧ p.length ≤ lvl v ∧
        (∀z ∈ p.support, z = x ∨ (ok z ∧ lvl z ≤ lvl v)) ∧ ∀ e ∈ p.edges, e ∉ F := by
    induction k using Nat.strong_induction_on generalizing v with
    | h k ih =>
      have hvx : v ≠ x := fun h ↦ hx (h ▸ hv.1)
      have hk0 : lvl v ≠ 0 := fun hz ↦ hvx (hzero _ hz)
      by_cases h1 : lvl v = 1
      · let a : G.Adj v x := (hone _ h1).symm
        refine ⟨cons a nil, by simp [hvx], by simp [h1], ?_, ?_⟩
        · intro z hz
          simp only [support_cons,support_nil,List.mem_cons,List.not_mem_nil,or_false] at hz
          rcases hz with rfl | rfl
          · exact Or.inr ⟨hv, le_rfl⟩
          · exact Or.inl rfl
        · intro e he
          simp only [edges_cons,edges_nil,List.mem_cons,List.not_mem_nil,or_false] at he
          simpa [he, Sym2.eq_swap (a := v) (b := x)] using hv.2.2
      · obtain ⟨z,hz,hze,a,hlt | hlt⟩ := pick v
        · omega
        obtain ⟨p,hp,hplen,hps,hpe⟩ := ih (lvl z) (by omega) z rfl hz
        refine ⟨cons a p, hp.cons (fun h ↦ ?_), by simp only [length_cons]; omega, ?_, ?_⟩
        · rcases hps v h with h | h
          · exact hvx h
          · omega
        · intro w hw
          rcases List.mem_cons.mp hw with rfl | hh
          · exact Or.inr ⟨hv,le_rfl⟩
          · exact (hps w hh).imp_right (fun h ↦ ⟨h.1,h.2.trans (le_of_lt hlt)⟩)
        · intro e he
          rcases List.mem_cons.mp he with rfl | hh
          · exact hze
          · exact hpe e hh
  obtain ⟨z, hz, hze, a, -⟩ := pick y
  obtain ⟨p, hp, hpL, hps, hpe⟩ := down (lvl z) z rfl hz
  have hpos : 0 < p.length := Nat.pos_of_ne_zero (fun h ↦ hx ((Walk.eq_of_length_eq_zero h) ▸ hz.1))
  have := hL z
  refine ⟨cons a p, hp.cons (fun h ↦ (hps y h).elim hyx (fun hh ↦ hy hh.1.1)),
    by simp only [length_cons]; omega, by simp only [length_cons]; omega, ?_, ?_⟩
  · intro v hv hvy hvx
    have hh := (List.mem_cons.mp hv).resolve_left hvy
    have hvok := ((hps v hh).resolve_left hvx).1
    exact ⟨hvok.1,hvok.2.1⟩
  · intro e he
    rcases List.mem_cons.mp he with rfl | hh
    · exact hze
    · exact hpe e hh

end Erdos184.CFS
