import Submission.CatModel

/-! # Topology and census of flat-spine caterpillar intervals -/

namespace Erdos571.Cat
open SimpleGraph Finset Erdos571.Port

variable {R : Type*}

/-- The orientation of the caterpillar goes up exactly one level at each step. -/
lemma depth_of_arc (p : R → ℕ) (k : ℕ) {x y : Node R} (h : arc p k x y) :
    depth p k y = depth p k x + 1 := by
  cases x <;> cases y <;> simp_all [arc, depth, Nat.add_assoc]

lemma adj_of_arc {p : R → ℕ} {k : ℕ} {x y : Node R} (h : arc p k x y) :
    (tree p k).Adj x y := by
  refine ⟨?_, Or.inl h⟩
  rintro rfl
  have := depth_of_arc p k h
  omega

/-- No lower bound on the subdivision length is needed for proper coloring. -/
theorem col_proper (p : R → ℕ) (k : ℕ) ⦃x y : Node R⦄ (h : (tree p k).Adj x y) :
    col p k x ≠ col p k y := by
  rcases h.2 with h | h <;> have := depth_of_arc p k h <;>
    simp only [col, ne_eq, decide_eq_decide] <;> omega

/-- At equal or increasing depth, an ambient edge can only have the forward orientation. -/
lemma arc_of_adj_of_depth_le {p : R → ℕ} {k : ℕ} {x y : Node R} (h : (tree p k).Adj x y)
    (hle : depth p k x ≤ depth p k y) : arc p k x y := by
  obtain h | h := h.2
  · exact h
  · have := depth_of_arc p k h
    omega

/-- Each site has at most one predecessor, even when distinct twigs attach at the same main. -/
private lemma arc_src_unique {p : R → ℕ} {k : ℕ} {x y z : Node R}
    (hx : arc p k x z) (hy : arc p k y z) : x = y := by
  cases x <;> cases y <;> cases z <;> simp_all [arc]

/-- On a cycle, the two neighbors of a deepest vertex would both have to be its predecessor. -/
theorem tree_isAcyclic (p : R → ℕ) (k : ℕ) : (tree p k).IsAcyclic := by
  classical
  intro v c hc
  obtain ⟨m, hm, hmax⟩ := c.support.toFinset.exists_max_image (depth p k)
    ⟨v, List.mem_toFinset.mpr c.start_mem_support⟩
  have hm' : m ∈ c.support := List.mem_toFinset.mp hm
  let q := c.rotate m hm'
  have hq : q.IsCycle := hc.rotate hm'
  have hle (i : ℕ) : depth p k (q.getVert i) ≤ depth p k m :=
    hmax _ (List.mem_toFinset.mpr ((c.mem_support_rotate_iff m hm').mp (q.getVert_mem_support i)))
  exact hq.snd_ne_penultimate (arc_src_unique
    (arc_of_adj_of_depth_le (q.adj_snd hq.not_nil).symm (hle 1))
    (arc_of_adj_of_depth_le (q.adj_penultimate hq.not_nil) (hle _)))

/-- Acyclicity is inherited by *any* piece of labels, irrespective of its roots. -/
theorem shape_isAcyclic (p : R → ℕ) (k : ℕ) (B : Port.Part (Node R)) :
    (Shape B (tree p k)).IsAcyclic := (tree_isAcyclic p k).induce _

section Intervals
variable [Fintype R]

/-- Every site of the axis segment is reached from its left endpoint. A tooth needs one
more edge from its main, and a twig is reached by consecutive edges out of its main. -/
theorem part_connected (p : R → ℕ) {k l u lo hi : ℕ} (pins : Finset ℕ)
    (hk : 0 < k) (hl : l ≤ u) (hlo : lo ≤ l*k) (hhi : u*k ≤ hi) :
    (Shape (part p k l u lo hi pins) (tree p k)).Connected := by
  let B := part p k l u lo hi pins
  let G := Shape B (tree p k)
  have site {i : ℕ} (hil : l ≤ i) (hiu : i ≤ u) : lo ≤ i*k ∧ i*k ≤ hi :=
    ⟨hlo.trans (Nat.mul_le_mul_right k hil), (Nat.mul_le_mul_right k hiu).trans hhi⟩
  let base : B.verts := ⟨Node.axis lo, by simp [B, hlo.trans (site le_rfl hl).2]⟩
  let Reach (z : Node R) := ∃ hz : z ∈ B.verts, G.Reachable base ⟨z, hz⟩
  have step {x y} (hx : Reach x) (ha : arc p k x y) (hy : y ∈ B.verts) : Reach y := by
    obtain ⟨hx, hr⟩ := hx
    exact ⟨hy, hr.trans (show G.Adj ⟨x, hx⟩ ⟨y, hy⟩ from adj_of_arc ha).reachable⟩
  have axis (x : ℕ) (hx : lo ≤ x) (hx' : x ≤ hi) : Reach (.axis x) := by
    induction x, hx using Nat.le_induction with
    | base => exact ⟨base.prop, .rfl⟩
    | succ x h ih =>
      exact step (ih (by omega)) rfl (by simp [B]; omega)
  have twig (r : R) (hr : l ≤ p r ∧ p r ≤ u) (j : ℕ) (hj : j < k) : Reach (.twig r j) := by
    obtain ⟨h₁,h₂⟩ := site hr.1 hr.2
    induction j with
    | zero => exact step (axis _ h₁ h₂) ⟨rfl, rfl⟩ (by simp [B, hr, hk])
    | succ j ih => exact step (ih (by omega)) ⟨rfl, rfl⟩ (by simp [B, hr, hj])
  apply (connected_iff_exists_forall_reachable G).mpr
  refine ⟨base, ?_⟩
  rintro ⟨z, hz⟩
  have hr : Reach z := by
    cases z with
    | axis x =>
      obtain ⟨ha, hb⟩ := (axis_mem_verts ..).mp hz
      exact axis x ha hb
    | tooth i =>
      have ht := (tooth_mem_verts ..).mp hz
      obtain ⟨ha, hb⟩ := site ht.1 ht.2
      exact step (axis _ ha hb) rfl hz
    | twig r j =>
      have ht := (twig_mem_verts ..).mp hz
      exact twig r ht.1 j ht.2
  exact hr.elim fun _ h ↦ h

/-- A scaffold may have different roots: its induced graph only sees its vertex set. -/
theorem connected_of_verts_eq_part (p : R → ℕ) {k l u lo hi : ℕ} (pins : Finset ℕ)
    {B : Port.Part (Node R)} (hverts : B.verts = (part p k l u lo hi pins).verts)
    (hk : 0 < k) (hl : l ≤ u) (hlo : lo ≤ l*k) (hhi : u*k ≤ hi) :
    (Shape B (tree p k)).Connected := by
  unfold Shape
  rw [hverts]
  exact part_connected p pins hk hl hlo hhi

/-- Membership-predicate form of `connected_of_verts_eq_part`, requiring no choice of pins. -/
theorem connected_of_part_mem (p : R → ℕ) {k l u lo hi : ℕ} {B : Port.Part (Node R)}
    (hk : 0 < k) (hl : l ≤ u) (hlo : lo ≤ l*k) (hhi : u*k ≤ hi)
    (ha : ∀ x, Node.axis x ∈ B.verts ↔ lo ≤ x ∧ x ≤ hi)
    (ht : ∀ i, Node.tooth i ∈ B.verts ↔ l ≤ i ∧ i ≤ u)
    (hw : ∀ r j, Node.twig r j ∈ B.verts ↔ (l ≤ p r ∧ p r ≤ u) ∧ j < k) :
    (Shape B (tree p k)).Connected := by
  apply connected_of_verts_eq_part p ∅ _ hk hl hlo hhi
  ext x
  cases x <;> simp [ha, ht, hw]

/-- The ambient forest restricted to an extended interval is a tree. -/
theorem part_isTree (p : R → ℕ) {k l u lo hi : ℕ} (pins : Finset ℕ)
    (hk : 0 < k) (hl : l ≤ u) (hlo : lo ≤ l*k) (hhi : u*k ≤ hi) :
    (Shape (part p k l u lo hi pins) (tree p k)).IsTree :=
  ⟨part_connected p pins hk hl hlo hhi, shape_isAcyclic p k _⟩

/-- Even if the interval consists of a single main and there are no terminal twigs, its
main and anchor are both present and give an edge. -/
theorem part_main_anchor (p : R → ℕ) {k l u lo hi : ℕ} (pins : Finset ℕ)
    (hl : l ≤ u) (hlo : lo ≤ l*k) (hhi : u*k ≤ hi) :
    Node.axis (l*k) ∈ (part p k l u lo hi pins).verts ∧
    Node.tooth l ∈ (part p k l u lo hi pins).verts ∧
    (tree p k).Adj (.axis (l*k)) (.tooth l) :=
  ⟨(axis_mem_verts ..).2 ⟨hlo, (Nat.mul_le_mul_right k hl).trans hhi⟩,
   (tooth_mem_verts ..).2 ⟨le_rfl, hl⟩, adj_of_arc rfl⟩

theorem part_noiso (p : R → ℕ) {k l u lo hi : ℕ} (pins : Finset ℕ)
    (hk : 0 < k) (hl : l ≤ u) (hlo : lo ≤ l*k) (hhi : u*k ≤ hi) :
    ∀ x ∈ (part p k l u lo hi pins).verts,
      ∃ y ∈ (part p k l u lo hi pins).verts, (tree p k).Adj x y := by
  let B := part p k l u lo hi pins
  obtain ⟨hm, ha, he⟩ := part_main_anchor p pins hl hlo hhi
  have : Nontrivial B.verts :=
    (show (Shape B (tree p k)).Adj ⟨_, hm⟩ ⟨_, ha⟩ from he).nontrivial
  intro x hx
  obtain ⟨y, hy⟩ := exists_adj_iff_not_isIsolated.mpr
    ((part_connected p pins hk hl hlo hhi).preconnected.not_isIsolated (⟨x, hx⟩ : B.verts))
  exact ⟨y.val, y.prop, hy⟩

/-- Ordinary intervals in the form used by `Port.System.tree`. -/
theorem reg_isTree (p : R → ℕ) {k l u : ℕ} (hk : 0 < k) (hl : l ≤ u) :
    (Shape (reg p k l u) (tree p k)).IsTree :=
  part_isTree p ∅ hk hl le_rfl le_rfl

/-- Ordinary intervals in the form used by `Port.System.noiso`. -/
theorem reg_noiso (p : R → ℕ) {k l u : ℕ} (hk : 0 < k) (hl : l ≤ u) :
    ∀ x ∈ (reg p k l u).verts, ∃ y ∈ (reg p k l u).verts, (tree p k).Adj x y :=
  part_noiso p ∅ hk hl le_rfl le_rfl

end Intervals

section Census

/-- Number of terminal twigs whose attachment main lies in `[l,u]`. This counts labels,
not distinct attachment sites: no injectivity of `p` is needed. -/
abbrev twigCount [Fintype R] (p : R → ℕ) (l u : ℕ) : ℕ :=
  (univ.filter fun r : R ↦ l ≤ p r ∧ p r ≤ u).card

open Classical in
/-- The three constructors have disjoint ranges. Within the twig range only the pair of
coordinates must be counted; `w` can enumerate a whole chain or just its terminal. -/
private lemma card_label_union {D : Type*} (axes teeth : Finset ℕ) (s : Finset D)
    (w : D → R × ℕ) (hw : Function.Injective w) :
    (axes.image (Node.axis : ℕ → Node R) ∪ teeth.image Node.tooth ∪
      s.image (fun z ↦ Node.twig (w z).1 (w z).2)).card = axes.card + teeth.card + s.card := by
  classical
  have hat : Disjoint (axes.image (Node.axis : ℕ → Node R)) (teeth.image Node.tooth) := by
    refine Finset.disjoint_left.mpr fun _ hx ht ↦ ?_
    obtain ⟨_, _, rfl⟩ := mem_image.mp hx
    simp at ht
  have htw : Disjoint (axes.image (Node.axis : ℕ → Node R) ∪ teeth.image Node.tooth)
      (s.image (fun z ↦ Node.twig (w z).1 (w z).2)) := by
    refine Finset.disjoint_left.mpr fun _ hx ht ↦ ?_
    obtain ⟨_, _, rfl⟩ := mem_image.mp ht
    simp at hx
  rw [card_union_of_disjoint htw, card_union_of_disjoint hat,
    card_image_of_injective _ (@Node.axis.inj R), card_image_of_injective _ (@Node.tooth.inj R),
    card_image_of_injective _ ?_]
  intro a b hab
  exact hw (Prod.ext (Node.twig.inj hab).1 (Node.twig.inj hab).2)

variable [Fintype R]

/-- Vertex count before specializing the two site bounds of an extended interval. -/
theorem part_verts_card (p : R → ℕ) (k l u lo hi : ℕ) (pins : Finset ℕ) :
    (part p k l u lo hi pins).verts.card = (hi + 1 - lo) + (u + 1 - l) + twigCount p l u * k := by
  classical
  let rs := univ.filter fun r : R ↦ l ≤ p r ∧ p r ≤ u
  simpa only [part, rs, id, Nat.card_Icc, card_product, card_range, twigCount] using
    card_label_union (Icc lo hi) (Icc l u) (rs ×ˢ range k) id Function.injective_id

/-- Size of the declared root set, including pins whether or not they lie in the axis bounds. -/
theorem part_roots_card (p : R → ℕ) (k l u lo hi : ℕ) (pins : Finset ℕ) :
    (part p k l u lo hi pins).roots.card = pins.card + (u + 1 - l) + twigCount p l u := by
  classical
  let rs := univ.filter fun r : R ↦ l ≤ p r ∧ p r ≤ u
  simpa only [part, rs, Nat.card_Icc, twigCount] using
    card_label_union pins (Icc l u) rs (fun r ↦ (r, k-1)) (fun _ _ h ↦ congrArg Prod.fst h)

/-- An ordinary interval has one more vertex than the tree exponent. This census also
holds for `k = 0`, when the axis has a single site and there are no twig vertices. -/
theorem reg_verts_card (p : R → ℕ) (k : ℕ) {l u : ℕ} (hl : l ≤ u) :
    (reg p k l u).verts.card = k * ((u-l) + twigCount p l u) + (u-l+1) + 1 := by
  rw [reg, part_verts_card]
  have hlk := Nat.mul_le_mul_right k hl
  have haxis : u*k + 1 - l*k = (u-l)*k + 1 := by rw [Nat.sub_mul]; omega
  have hteeth : u + 1 - l = u-l + 1 := by omega
  rw [haxis, hteeth]
  ring

/-- The exponent used in finite tree counts, in natural-number cardinality syntax. -/
theorem reg_verts_card_sub_one (p : R → ℕ) (k : ℕ) {l u : ℕ} (hl : l ≤ u) :
    (reg p k l u).verts.card - 1 = k * ((u-l) + twigCount p l u) + (u-l+1) := by
  rw [reg_verts_card p k hl, Nat.add_sub_cancel]

/-- For positive chain length all ordinary roots are actual vertices of the piece. -/
theorem reg_roots_subset_verts (p : R → ℕ) {k l u : ℕ} (hk : 0 < k) :
    (reg p k l u).roots ⊆ (reg p k l u).verts := by
  intro x hx
  cases x with
  | axis i => simp [reg] at hx
  | tooth i => simpa [reg] using hx
  | twig r j =>
    obtain ⟨hr, rfl⟩ := (twig_mem_roots ..).mp hx
    exact (twig_mem_verts ..).2 ⟨hr, by omega⟩

/-- Number of true roots: one terminal per twig and one tooth per main. -/
theorem reg_roots_card [DecidableEq (Node R)] (p : R → ℕ) {k l u : ℕ} (hk : 0 < k) (hl : l ≤ u) :
    ((reg p k l u).verts ∩ (reg p k l u).roots).card = twigCount p l u + (u-l+1) := by
  rw [inter_eq_right.mpr (reg_roots_subset_verts p hk), reg, part_roots_card]
  simp only [card_empty, zero_add]
  omega

/-- At `k = 0`, `twig r (k-1)` is declared as a root but is outside the vertex set.
Thus only the teeth contribute to the true-root count in this degenerate case. -/
theorem reg_roots_card_zero [DecidableEq (Node R)] (p : R → ℕ) {l u : ℕ} (hl : l ≤ u) :
    ((reg p 0 l u).verts ∩ (reg p 0 l u).roots).card = u-l+1 := by
  classical
  have heq : (reg p 0 l u).verts ∩ (reg p 0 l u).roots = (Icc l u).image Node.tooth := by
    ext z
    cases z <;> simp [reg]
  rw [heq, card_image_of_injective _ (@Node.tooth.inj R), Nat.card_Icc]
  omega

/-- The vertex census minus one is also the actual number of edges of the induced tree. -/
theorem reg_edgeFinset_card (p : R → ℕ) {k l u : ℕ} [Fintype (Shape (reg p k l u) (tree p k)).edgeSet]
    (hk : 0 < k) (hl : l ≤ u) :
    (Shape (reg p k l u) (tree p k)).edgeFinset.card = k * ((u-l) + twigCount p l u) + (u-l+1) := by
  classical
  have he := (reg_isTree p hk hl).card_edgeFinset
  have hc : Fintype.card ((reg p k l u).verts : Set (Node R)) = (reg p k l u).verts.card :=
    (Fintype.card_congr' (Finset.coe_sort_coe _)).trans (Fintype.card_coe _)
  rw [hc, reg_verts_card p k hl] at he
  exact Nat.add_right_cancel he

/-- An ordinary interval has at least two vertices (even without any terminals). -/
theorem two_le_reg_verts_card (p : R → ℕ) (k : ℕ) {l u : ℕ} (hl : l ≤ u) :
    2 ≤ (reg p k l u).verts.card := by
  rw [reg_verts_card p k hl]
  omega

theorem reg_verts_card_sub_one_pos (p : R → ℕ) (k : ℕ) {l u : ℕ} (hl : l ≤ u) :
    0 < (reg p k l u).verts.card - 1 := by
  have := two_le_reg_verts_card p k hl
  omega

theorem reg_roots_card_pos [DecidableEq (Node R)] (p : R → ℕ) (k : ℕ) {l u : ℕ} (hl : l ≤ u) :
    0 < ((reg p k l u).verts ∩ (reg p k l u).roots).card :=
  Finset.card_pos.mpr ⟨Node.tooth l, by simp [reg, hl]⟩

end Census
end Erdos571.Cat
