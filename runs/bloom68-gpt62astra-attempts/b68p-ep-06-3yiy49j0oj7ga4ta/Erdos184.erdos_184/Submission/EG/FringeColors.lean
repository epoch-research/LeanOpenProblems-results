import Submission.EG.LongGraph

/-! The unique endpoint in `U` assigns each boundary edge to a color. -/
namespace EG.Fringe

/-- Working vertices of primary color `i`. -/
def side (U : Finset ℕ) (col : ℕ → Fin 3) (i : Fin 3) : Finset ℕ :=
  U.filter fun x => col x = i

/-- Restrict the boundary to one primary color, keeping the same outer side. -/
def part (G : Edges ℕ) (U Z : Finset ℕ) (col : ℕ → Fin 3) (i : Fin 3) : Edges ℕ :=
  induced G (side U col i ∪ Z)

variable {U Z X : Finset ℕ} {G : Edges ℕ} {col : ℕ → Fin 3} {i j : Fin 3}

lemma mem_side {x : ℕ} : x ∈ side U col i ↔ x ∈ U ∧ col x = i := Finset.mem_filter

lemma side_sub : side U col i ⊆ U := Finset.filter_subset ..

lemma part_sub : part G U Z col i ⊆ G := Finset.inter_subset_left

/-- Read an unordered boundary edge from a specified working endpoint. -/
lemma oriented (hd : Disjoint U Z) (hb : Between G X Z) {x z : ℕ}
    (hx : x ∈ U) (he : s(x,z) ∈ G) : x ∈ X ∧ z ∈ Z :=
  (hb x z he).resolve_right fun h => Finset.disjoint_left.mp hd hx h.1

lemma part_between (hd : Disjoint U Z) (hb : Between G U Z) (i : Fin 3) :
    Between (part G U Z col i) (side U col i) Z := by
  intro x y he
  obtain ⟨hg, hx, hy⟩ := Long.mem_restrict.mp he
  rcases hb x y hg with ⟨hu, hz⟩ | ⟨hz, hu⟩
  · exact Or.inl ⟨(Finset.mem_union.mp hx).resolve_right (Finset.disjoint_left.mp hd hu), hz⟩
  · exact Or.inr ⟨hz, (Finset.mem_union.mp hy).resolve_right (Finset.disjoint_left.mp hd hu)⟩

lemma parts_disjoint (hd : Disjoint U Z) (hb : Between G U Z) (hne : i ≠ j) :
    Disjoint (part G U Z col i) (part G U Z col j) := by
  have label {k : Fin 3} {x y : ℕ} (hx : x ∈ U) (he : s(x,y) ∈ part G U Z col k) : col x = k :=
    (mem_side.mp (oriented hd (part_between hd hb k) hx he).1).2
  apply Finset.disjoint_left.mpr
  intro e
  induction e using Sym2.ind with | _ x y =>
    intro hi hj
    rcases hb x y (part_sub hi) with h | h
    · exact hne ((label h.1 hi).symm.trans (label h.1 hj))
    · rw [Sym2.eq_swap] at hi hj
      exact hne ((label h.2 hi).symm.trans (label h.2 hj))

lemma parts_cover (hb : Between G U Z) : Finset.univ.biUnion (part G U Z col) = G := by
  apply Finset.Subset.antisymm (Finset.biUnion_subset.mpr fun _ _ => part_sub)
  intro e
  induction e using Sym2.ind with | _ x y =>
    intro he
    apply Finset.mem_biUnion.mpr
    rcases hb x y he with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · exact ⟨col x, Finset.mem_univ _, Long.mem_restrict.mpr ⟨he,
        Finset.mem_union_left _ (mem_side.mpr ⟨hx, rfl⟩), Finset.mem_union_right _ hy⟩⟩
    · exact ⟨col y, Finset.mem_univ _, Long.mem_restrict.mpr ⟨he,
        Finset.mem_union_right _ hx, Finset.mem_union_left _ (mem_side.mpr ⟨hy, rfl⟩)⟩⟩

end EG.Fringe
