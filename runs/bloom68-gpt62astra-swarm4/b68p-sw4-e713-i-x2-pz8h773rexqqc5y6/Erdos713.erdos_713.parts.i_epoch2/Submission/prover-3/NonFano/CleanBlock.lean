import Submission.NonFano.CBCount

/-! # Selecting a clean block

`NonFano.exists_cleanBlock` is the deficit bound for the number of lines.
`CB.exists_block_samples` gives the stronger estimate using the actual cone mass.
No regularity, codegree cap, or distinction between diagonal and off-diagonal pairs
is required. Positivity of the guaranteed number of successful samples suffices.
-/

namespace NonFano
noncomputable section
open scoped Classical
open Finset SimpleGraph

namespace CB
variable {V : Type*} [Fintype V] {G : SimpleGraph V}

/-- Successful test vertices for one fixed ordered cone. -/
def lines (c : Cone G) : Finset V := event fun w => Good (c,w)

/-- Neighbors of axis `i` with the root and all axes removed. -/
def side (c : Cone G) (i : Fin 3) : Finset V := (G.neighborFinset (c.2 i).1).filter
  (fun x => x ≠ c.1 ∧ ∀ j, x ≠ (c.2 j).1)

private theorem mem_side {c : Cone G} {i : Fin 3} {x : V} : x ∈ side c i ↔
    G.Adj (c.2 i).1 x ∧ x ≠ c.1 ∧ ∀ j, x ≠ (c.2 j).1 := by simp [side]

private theorem side_le (c : Cone G) (i : Fin 3) : (side c i).card ≤ G.degree (c.2 i).1 :=
  card_le_card (filter_subset _ _)

/-- A cone with a nonempty successful fiber has clean axes. Keep its entire fiber. -/
def toBlock (c : Cone G) (hn : (lines c).Nonempty) : Block V G := by
  have H {w : V} (hw : w ∈ lines c) : Good (c,w) := (mem_event (P := fun z => Good (c,z))).mp hw
  have geom := H hn.choose_spec
  let v (w : lines c) (i : Fin 3) := pt (c,w.1) i
  have ha (w : lines c) (i : Fin 3) : G.Adj w.1 (v w i) ∧ G.Adj (c.2 i).1 (v w i) :=
    meet_mem ((H w.2).hits i)
  have hs (w : lines c) (i : Fin 3) : v w i ∈ side c i := by
    refine mem_side.mpr ⟨(ha w i).2, ?_, ?_⟩
    · intro he; have hh := (ha w i).1.symm; rw [he] at hh; exact (H w.2).nonadj_root hh
    · intro j he; have hh := (ha w i).1.symm; rw [he] at hh; exact (H w.2).nonadj_axis j hh
  refine {
    root := c.1, axis := fun i => (c.2 i).1, side := side c, lines := lines c,
    val := fun w i => ⟨v w i, hs w i⟩, axis_inj := geom.inj,
    root_adj := fun i => (c.2 i).2, side_adj := fun i x => (mem_side.mp x.2).1.symm,
    line_adj := fun w i => (ha w i).1.symm,
    root_off := fun _ hx => (mem_side.mp hx).2.1 rfl,
    axes_off := fun i _ hx => (mem_side.mp hx).2.2 i rfl,
    sides_disj := ?_, root_out := fun hw => (H hw).ne_root rfl,
    axes_out := fun i hw => (H hw).ne_axis i rfl,
    side_out := fun i => Finset.disjoint_left.mpr fun _ hx hw => (H hw).nonadj_axis i (mem_side.mp hx).1,
    pair_det := ?_ }
  · intro i j hij
    apply Finset.disjoint_left.mpr
    intro x hi hj
    exact (mem_side.mp hi).2.1 (common_eq (geom.axes i j hij) ⟨(mem_side.mp hi).1,(mem_side.mp hj).1⟩
      ⟨(spoke (c,hn.choose) i).symm,(spoke (c,hn.choose) j).symm⟩)
  · intro w z i j hij ei ej
    have hi : v w i = v z i := congrArg Subtype.val ei
    have hj : v w j = v z j := congrArg Subtype.val ej
    apply Subtype.ext
    apply common_eq ((H w.2).det i j hij) ⟨(ha w i).1.symm,(ha w j).1.symm⟩
    change G.Adj (v w i) z.1 ∧ G.Adj (v w j) z.1
    rw [hi,hj]
    exact ⟨(ha z i).1.symm,(ha z j).1.symm⟩

private theorem count_add_not {α : Type*} [Fintype α] (P : α → Prop) :
    count P + count (fun x => ¬P x) = Fintype.card α := by
  have he : event (fun x => ¬P x) = (event P)ᶜ := by ext x; simp
  exact (congrArg ((count P) + ·) (congrArg Finset.card he)).trans (card_add_card_compl _)

/-- Total number of samples is `n * mass`; all but at most `error` succeed. -/
theorem success_bound {d : ℕ} (D : ∀ u, G.degree u ≤ d) (hd : 1 ≤ d) :
    Fintype.card V * mass G ≤ count (α := Sample G) Good + error G d := by
  have h := count_add_not (α := Sample G) Good
  rw [Fintype.card_prod, card_cone, Nat.mul_comm] at h
  exact h.ge.trans (Nat.add_le_add_left (failures_le D hd) _)

theorem count_eq_sum_lines : count (α := Sample G) Good = ∑ c : Cone G, (lines c).card := by
  let e : {s : Sample G // Good s} ≃ (c : Cone G) × {w : V // Good (c,w)} :=
    { toFun := fun s => ⟨s.1.1,s.1.2,s.2⟩
      invFun := fun x => ⟨(x.1,x.2.1),x.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  calc
    _ = Fintype.card {s : Sample G // Good s} := (Fintype.card_subtype _).symm
    _ = _ := Fintype.card_congr e
    _ = ∑ c : Cone G, Fintype.card {w : V // Good (c,w)} := Fintype.card_sigma
    _ = _ := sum_congr rfl fun c _ => Fintype.card_subtype _

private theorem large_fiber (hp : 0 < count (α := Sample G) Good) : ∃ c : Cone G,
    (lines c).Nonempty ∧ count (α := Sample G) Good ≤ mass G * (lines c).card := by
  obtain ⟨s,hs⟩ : (event (α := Sample G) Good).Nonempty := card_pos.mp hp
  obtain ⟨c,_,hc⟩ := univ.exists_max_image (fun c : Cone G => (lines c).card) ⟨s.1,mem_univ _⟩
  have hl : s.2 ∈ lines s.1 := mem_event.mpr (mem_event.mp hs)
  refine ⟨c, card_pos.mp ((card_pos.mpr ⟨s.2,hl⟩).trans_le (hc _ (mem_univ _))), ?_⟩
  calc
    _ = _ := count_eq_sum_lines
    _ ≤ ∑ _x : Cone G, (lines c).card := sum_le_sum hc
    _ = _ := by simp only [sum_const,card_univ,nsmul_eq_mul,card_cone,Nat.cast_id]

/-- Fiber bound before replacing the number of sampled cones by its degree upper bound. -/
theorem exists_block_samples {d : ℕ} (D : ∀ u, G.degree u ≤ d) (hd : 1 ≤ d)
    (hpos : error G d < Fintype.card V * mass G) :
    ∃ B : Block V G, (∀ i, (B.side i).card ≤ d) ∧
      Fintype.card V * mass G ≤ mass G * B.lines.card + error G d := by
  have h := success_bound D hd
  obtain ⟨c,hn,hc⟩ := large_fiber (G := G) (by omega)
  exact ⟨toBlock c hn, fun i => (side_le c i).trans (D _), h.trans (Nat.add_le_add_right hc _)⟩

private theorem deficit {n K m L e : ℕ} (hm : m ≤ K) (hL : L ≤ n) (h : n*m ≤ m*L+e) :
    K*(n-L) ≤ n*(K-m)+e := by
  have h' := h.trans (Nat.add_le_add_right (Nat.mul_le_mul_right L hm) e)
  have h1 : K*(n-L) + K*L = K*n := by rw [← Nat.mul_add, Nat.sub_add_cancel hL]
  have h2 : n*(K-m) + n*m = K*n := by rw [← Nat.mul_add, Nat.sub_add_cancel hm, Nat.mul_comm]
  omega

/-- If the absolute error is smaller than the full sampling mass, there is a block
with all side sizes at most `d` and the stated deficit in transversal lines. -/
theorem exists_block {d : ℕ} (D : ∀ u, G.degree u ≤ d) (hd : 1 ≤ d)
    (hpos : error G d < Fintype.card V * mass G) :
    ∃ B : Block V G, (∀ i, (B.side i).card ≤ d) ∧
      Fintype.card V * d^3 * (Fintype.card V - B.lines.card) ≤
        Fintype.card V * (Fintype.card V * d^3 - mass G) + error G d := by
  obtain ⟨B,hB,h⟩ := exists_block_samples D hd hpos
  exact ⟨B,hB,deficit (mass_le D) B.lines.card_le_univ h⟩

/-- Express codegree using any finite enumeration of the common-neighbor set. -/
theorem codegree_eq_card (a b : V) [Fintype (G.commonNeighbors a b)] :
    codegree G a b = Fintype.card (G.commonNeighbors a b) :=
  congrArg (@Fintype.card _) (Subsingleton.elim _ _)

/-- Express the cone mass with the caller's finite enumerations of the neighbor sets. -/
theorem mass_eq_sum_degree [∀ u, Fintype (G.neighborSet u)] : mass G = ∑ u, G.degree u ^ 3 := by
  apply sum_congr rfl
  intro u _
  exact congrArg (· ^ 3) (congrArg (@SimpleGraph.degree V G u) (Subsingleton.elim _ _))
end CB

/-- Clean-block selection from finite graph data. See `CB.mass`, `CB.Ecount`, `CB.W`,
and `CB.error` for the cone mass and the explicit constant-24 error budget.
The implicit family `F` is inferred from `D`, so explicit decidable adjacency and
classical adjacency give the same calling convention. -/
theorem exists_cleanBlock {V : Type*} [Fintype V] (G : SimpleGraph V) (d : ℕ)
    {F : ∀ u, Fintype (G.neighborSet u)} (D : ∀ u, @SimpleGraph.degree V G u (F u) ≤ d)
    (hd : 1 ≤ d) (hpos : CB.error G d < Fintype.card V * CB.mass G) :
    ∃ B : Block V G, (∀ i, (B.side i).card ≤ d) ∧
      Fintype.card V * d^3 * (Fintype.card V - B.lines.card) ≤
        Fintype.card V * (Fintype.card V * d^3 - CB.mass G) + CB.error G d :=
  CB.exists_block (fun u => (congrArg (@SimpleGraph.degree V G u) (Subsingleton.elim _ _)).le.trans (D u))
    hd hpos

end
end NonFano
