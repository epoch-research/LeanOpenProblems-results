import Submission.Balls

/-!
# Bands around short odd-walk barriers

At scale `i`, take the radius `i` neighborhood of all ends of the exceptional edges seen
up through that scale. Successive neighborhoods absorb the neighbors of the previous one. In
the graph with the preceding barrier deleted the new neighborhood is covered by few small
balls, and is therefore bipartite there. The new band itself contains no edge of that barrier.
-/

namespace Erdos74

open SimpleGraph

universe u
variable {V : Type u}

/-- Length of closed walks controlled by the barrier at index `i`. -/
def radii (i : ℕ) : ℕ := 100 * (i + 2) ^ 4

/-- Color a graph from bipartite fibers of an integer-valued function with adjacent
levels differing by at most one. -/
private theorem colorable_bands (G : SimpleGraph V) (level : V → ℕ)
    (near : ∀ {x y}, G.Adj x y → level y ≤ level x + 1)
    (bip : ∀ i, (G.induce {x | level x = i}).IsBipartite) : G.Colorable 4 := by
  classical
  let c (i : ℕ) := (bip i).some
  let bit (v : V) : Fin 2 := c (level v) ⟨v, rfl⟩
  refine ⟨Coloring.mk (fun v ↦ (⟨2 * (level v % 2) + (bit v).val, by
    have := (bit v).isLt
    omega⟩ : Fin 4)) ?_⟩
  intro v w hvw heq
  have he : 2 * (level v % 2) + (bit v).val = 2 * (level w % 2) + (bit w).val :=
    congrArg Fin.val heq
  have h1 := near hvw
  have h2 := near hvw.symm
  have h3 := (bit v).isLt
  have h4 := (bit w).isLt
  have hlev : level v = level w := by omega
  have hbit : bit v = bit w := Fin.ext (by omega)
  have hv := (c (level v)).valid (show (G.induce {x | level x = level v}).Adj
      ⟨v, rfl⟩ ⟨w, hlev.symm⟩ from hvw)
  apply hv
  have hw (j : ℕ) (hj : level w = j) : bit w = c j ⟨w, hj⟩ := by subst j; rfl
  exact hbit.trans (hw _ hlev.symm)

/-- A walk to a center can be shortened to one avoiding a set of deleted edges, as long
as the endpoints of those edges are all centers. -/
private theorem walk_to_center (G : SimpleGraph V) (C : Finset V) (D : Finset (Sym2 V))
    (ends : ∀ {x y : V}, s(x, y) ∈ D → x ∈ C) {x c : V}
    (p : G.Walk x c) (hc : c ∈ C) : ∃ c' ∈ C,
      ∃ q : (G.deleteEdges (D : Set (Sym2 V))).Walk x c', q.length ≤ p.length := by
  classical
  induction p with
  | nil => exact ⟨_, hc, .nil, le_rfl⟩
  | @cons x y z a p ih =>
    by_cases h : s(x, y) ∈ D
    · exact ⟨_, ends h, .nil, Nat.zero_le _⟩
    · obtain ⟨c', hc', q, hq⟩ := ih hc
      have a' : (G.deleteEdges (D : Set (Sym2 V))).Adj x y := deleteEdges_adj.mpr ⟨a, h⟩
      exact ⟨c', hc', .cons a' q, Nat.succ_le_succ hq⟩

/-- Small global barriers for short odd walks give a uniform four-coloring. -/
theorem colorable_of_barriers (G : SimpleGraph V) (h : ∀ i, ∃ E : Finset (Sym2 V),
    E.card ≤ i ∧ ∀ x (p : (G.deleteEdges (↑E : Set _)).Walk x x),
      p.length ≤ radii i → Even p.length) : G.Colorable 4 := by
  classical
  choose E hcard hodd using h
  let ends (i : ℕ) : Finset V := (E i).biUnion Sym2.toFinset
  let C (i : ℕ) : Finset V := (Finset.range (i+1)).biUnion ends
  have hC : ∀ {x y : V} {j i : ℕ}, j ≤ i → s(x,y) ∈ E j → x ∈ C i := by
    intro x y j i hji he
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr (by omega),
      Finset.mem_biUnion.mpr ⟨_, he, Sym2.mem_toFinset.mpr (Sym2.mem_mk_left x y)⟩⟩
  have hCsucc (i : ℕ) : C i ⊆ C (i+1) := by
    intro x hx
    obtain ⟨j, hj, h'⟩ := Finset.mem_biUnion.mp hx
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr <|
      (Finset.mem_range.mp hj).trans (Nat.lt_succ_self _), h'⟩
  have hCcard (i : ℕ) : (C i).card ≤ 2 * (i+1)^2 := by
    have hEnds (j : ℕ) : (ends j).card ≤ (E j).card * 2 :=
      Finset.card_biUnion_le_card_mul _ _ _ fun e _ ↦ by
        rw [Sym2.card_toFinset]; split <;> decide
    calc
      (C i).card ≤ (Finset.range (i+1)).card * (2*i) :=
        Finset.card_biUnion_le_card_mul _ _ _ fun j hj ↦ by
          have := hcard j
          have := Finset.mem_range.mp hj
          have := hEnds j
          omega
      _ ≤ 2 * (i+1)^2 := by rw [Finset.card_range]; nlinarith
  let W (i : ℕ) : Set V := {x | ∃ c ∈ C i, ∃ p : G.Walk x c, p.length ≤ i}
  have hseed {x : V} {i : ℕ} (hx : x ∈ C i) : x ∈ W i := ⟨x, hx, .nil, Nat.zero_le _⟩
  have hstep {x y : V} {i : ℕ} (a : G.Adj x y) (hx : x ∈ W i) : y ∈ W (i+1) := by
    obtain ⟨c, hc, p, hp⟩ := hx
    exact ⟨c, hCsucc i hc, .cons a.symm p, Nat.succ_le_succ hp⟩
  have hWzero (x : V) : x ∉ W 0 := by
    intro ⟨c,hc,_,_⟩
    have h0 : E 0 = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (hcard 0))
    simp [C, ends, h0] at hc
  let level (x : V) : ℕ := if hx : ∃ i, x ∈ W i then Nat.find hx else 0
  have least {x : V} {i : ℕ} (hx : x ∈ W i) : level x ≤ i := by
    have H : ∃ j, x ∈ W j := ⟨i, hx⟩
    simpa [level, H] using Nat.find_min' H hx
  have hm {x : V} (hx : ∃ i, x ∈ W i) : x ∈ W (level x) := by
    simpa [level, hx] using Nat.find_spec hx
  have hlev0 {x : V} (hx : level x = 0) {i : ℕ} : x ∉ W i := by
    intro hi
    have := hm (show ∃ j, x ∈ W j from ⟨i,hi⟩)
    exact hWzero x (hx ▸ this)
  apply colorable_bands G level
  · intro x y a
    by_cases hx : ∃ i, x ∈ W i
    · exact least (hstep a (hm hx))
    · have hy : ¬∃ i, y ∈ W i := fun ⟨i, hi⟩ ↦ hx ⟨i+1, hstep a.symm hi⟩
      simp [level, hy]
  · intro i
    cases i with
    | zero =>
      apply two_colorable_iff_forall_loop_even.mpr
      intro x p
      let l := p.length
      let φ : G.induce {v | level v = 0} →g G.deleteEdges (↑(E l) : Set _) :=
        ⟨Subtype.val, fun {a b} hab ↦ deleteEdges_adj.mpr ⟨hab, fun he ↦
          hlev0 a.property (hseed (hC le_rfl he))⟩⟩
      have hp : (p.map φ).length ≤ radii l := by
        rw [Walk.length_map]
        change l ≤ 100 * (l+2)^4
        ring_nf
        omega
      simpa using hodd l _ (p.map φ) hp
    | succ i =>
      let S : Set V := {x | level x = i+1}
      let H := G.deleteEdges (↑(E i) : Set _)
      have hle : G.induce S ≤ H.induce S := by
        intro x y a
        apply deleteEdges_adj.mpr
        refine ⟨a, fun he ↦ ?_⟩
        have hi : level x ≤ i := least (hseed (hC le_rfl he))
        have hj : level x = i+1 := x.property
        omega
      apply Colorable.mono_left hle
      apply balls_bipartite H S (C (i+1)) (i+1) (radii i) _ _ (hodd i)
      · intro x hx
        have hx' : level x = i+1 := hx
        have ex : ∃ j, x ∈ W j := by
          by_contra hn
          simp [level, hn] at hx'
        obtain ⟨c,hc,p,hp⟩ := (hx' ▸ hm ex : x ∈ W (i+1))
        obtain ⟨c', hc', q, hq⟩ := walk_to_center G (C (i+1)) (E i)
          (fun he ↦ hC (Nat.le_succ i) he) p hc
        exact ⟨c', hc', q.reverse, q.length_reverse ▸ (hq.trans hp)⟩
      · have hbound := hCcard (i+1)
        calc
          2 * ((2*(i+1)+1) * (C (i+1)).card + (i+1)) + 1 ≤
              2 * ((2*(i+1)+1) * (2*((i+1)+1)^2) + (i+1)) + 1 := by gcongr
          _ ≤ radii i := by dsimp [radii]; ring_nf; omega

end Erdos74
