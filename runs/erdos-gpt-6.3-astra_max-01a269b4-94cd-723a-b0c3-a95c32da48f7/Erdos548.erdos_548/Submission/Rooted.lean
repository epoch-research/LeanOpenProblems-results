import Submission.Branches
import Submission.Prefix

/-!
# The cost of a rooted tree

Test the possibility of embedding the tree with its root at `x`, with a neighbor
`y` reserved, and with a random prefix of the other vertices available. The cost
is the sum of the failure probabilities over ordered edges `(x,y)` of `G`.

Joining two rooted trees by an edge adds at most `|V(G)|` to the sum of their
costs. The point is that, at each `x`, the extra cost of reserving a neighbor
rather than using it as the root of the second tree is at most one *summed over
all neighbors*. This follows from the pivotal identity in `Submission.Prefix`.
-/

namespace Erdos548

open SimpleGraph Finset Prefix

variable {I V : Type*} [DecidableEq V] [Fintype V]
  {T : SimpleGraph I} {G : SimpleGraph V} {s a b : Finset I} {r z : I} {x y : V}

/-- Failure probability when `r` must go to `x` and `y` is reserved. -/
noncomputable def loss (T : SimpleGraph I) (G : SimpleGraph V) (s : Finset I)
    (r : I) (x y : V) : ℚ :=
  miss ((univ.erase x).erase y) (Fits T G s r x)

/-- Can we fit the whole branch inside `S` with its root next to `x`? -/
private def Attach (T : SimpleGraph I) (G : SimpleGraph V) (b : Finset I)
    (z : I) (x : V) (S : Finset V) : Prop :=
  ∃ w ∈ S, G.Adj x w ∧ Fits T G b z w S

omit [Fintype V] in
private lemma attach_mono : Monotone (Attach T G b z x) := by
  rintro S U h ⟨w, hw, e, f⟩
  exact ⟨w, h hw, e, f.mono h⟩

/-- If `y` is included, one way to attach the branch is to put `z` there. -/
private lemma miss_attach_insert (hxy : G.Adj x y) :
    miss ((univ.erase x).erase y) (fun S => Attach T G b z x (insert y S)) ≤
      loss T G b z y x := by
  rw [loss, erase_right_comm]
  exact miss_anti fun S _ h =>
    ⟨y, mem_insert_self _ _, hxy, h.mono (subset_insert _ _)⟩

variable [DecidableEq I]

/-- With `y` reserved, it suffices to fit the two pieces disjointly. -/
private lemma loss_join (c : Cut T s r z a b) (G : SimpleGraph V) (x y : V) :
    loss T G s r x y ≤ loss T G a r x y +
      miss ((univ.erase x).erase y) (Attach T G b z x) := by
  apply miss_disjoint
  rintro S U _ hU hd ha ⟨w, hw, he, hb⟩
  have hx : x ∉ U := fun h => notMem_erase x univ (mem_erase.mp (hU h)).2
  have hdu : Disjoint (insert x S) (insert w U) := by
    rw [insert_eq_of_mem hw, disjoint_insert_left]
    exact ⟨hx, hd⟩
  simpa only [insert_eq_of_mem hw] using c.glue he ha hb hdu

variable [DecidableRel G.Adj]

/-- The local estimate at one host vertex. -/
private lemma sum_loss_join (c : Cut T s r z a b) (x : V) :
    ∑ y ∈ G.neighborFinset x, loss T G s r x y ≤
      (∑ y ∈ G.neighborFinset x, loss T G a r x y) +
      (∑ y ∈ G.neighborFinset x, loss T G b z y x) + 1 := by
  let A := Attach T G b z x
  let U := univ.erase x
  have hsub : G.neighborFinset x ⊆ U := fun y hy =>
    mem_erase.mpr ⟨((G.mem_neighborFinset x y).mp hy).ne.symm, mem_univ _⟩
  calc
    _ ≤ ∑ y ∈ G.neighborFinset x, (loss T G a r x y + loss T G b z y x +
          (miss (U.erase y) A - miss (U.erase y) (fun S => A (insert y S)))) := by
      refine sum_le_sum fun y hy => ?_
      have h := miss_attach_insert (T := T) (b := b) (z := z) ((G.mem_neighborFinset x y).mp hy)
      refine (loss_join c G x y).trans ?_
      change _ + miss (U.erase y) A ≤ _
      linarith only [h]
    _ ≤ _ := by
      rw [sum_add_distrib, sum_add_distrib]
      exact add_le_add le_rfl (pivotal hsub attach_mono)

omit [DecidableEq I] [DecidableEq V] in
lemma sum_flip (f : V → V → ℚ) :
    ∑ x, ∑ y ∈ G.neighborFinset x, f y x = ∑ x, ∑ y ∈ G.neighborFinset x, f x y := by
  simp_rw [neighborFinset_eq_filter, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  by_cases h : G.Adj x y
  · rw [if_pos h, if_pos h.symm]
  · rw [if_neg h, if_neg (mt Adj.symm h)]

/-- Total failure probability over all choices of an ordered edge. -/
noncomputable def cost (T : SimpleGraph I) (G : SimpleGraph V) [DecidableRel G.Adj]
    (s : Finset I) (r : I) : ℚ :=
  ∑ x, ∑ y ∈ G.neighborFinset x, loss T G s r x y

lemma cost_join (c : Cut T s r z a b) :
    cost T G s r ≤ cost T G a r + cost T G b z + Fintype.card V := by
  have h := sum_le_sum (s := univ) fun x _ => sum_loss_join (G := G) c x
  rw [sum_add_distrib, sum_add_distrib, sum_flip (G := G) (loss T G b z),
    sum_const, card_univ, nsmul_eq_mul, mul_one] at h
  exact h

/-- A rooted tree costs at most the number of its edges times the order of the
host. -/
theorem cost_le (hT : T.IsAcyclic) (h : Piece T s r) :
    cost T G s r ≤ ((s.card : ℚ) - 1) * Fintype.card V := by
  induction s using Finset.strongInductionOn generalizing r with
  | _ s ih =>
    by_cases hs : s = {r}
    · subst s
      have hz : ∀ x y, loss T G {r} r x y = 0 := fun x _ =>
        miss_zero fun S _ => Fits.single T G r x S
      simp [cost, hz]
    · obtain ⟨z, hz, hrz⟩ := h.neighbor hs
      obtain ⟨a, b, c⟩ := h.cut hT hz hrz
      have ha := ih a c.left_lt c.left
      have hb := ih b c.right_lt c.right
      refine (cost_join (G := G) c).trans ?_
      rw [c.card, Nat.cast_add]
      linarith only [ha, hb]

omit [DecidableRel G.Adj] in
/-- In the absence of a copy, the tests on opposite sides of a tree edge
cannot succeed on disjoint sets of available vertices. -/
private lemma loss_of_free [Fintype I] (c : Cut T univ r z a b)
    (hf : ¬ T.IsContained G) (hxy : G.Adj x y) :
    1 ≤ loss T G a r x y + loss T G b z y x := by
  unfold loss
  rw [erase_right_comm (a := y) (b := x), ← miss_false ((univ.erase x).erase y)]
  apply miss_disjoint
  intro S U hS hU hd ha hb
  apply hf
  refine (c.glue hxy ha hb ?_).contained
  have hx : x ∉ U := fun hm => notMem_erase x univ (mem_erase.mp (hU hm)).2
  have hy : y ∉ S := fun hm => notMem_erase y _ (hS hm)
  rw [disjoint_insert_left, disjoint_insert_right, mem_insert]
  exact ⟨not_or.mpr ⟨hxy.ne, hx⟩, hy, hd⟩

omit [DecidableEq I] [DecidableEq V] [DecidableRel G.Adj] in
/-- The Erdős–Sós bound for a graph omitting a given nontrivial tree. -/
theorem edge_bound [Fintype I] [Nontrivial I] (hT : T.IsTree) (hf : ¬ T.IsContained G) :
    2 * (G.edgeSet.ncard : ℚ) ≤ ((Fintype.card I : ℚ) - 2) * Fintype.card V := by
  classical
  obtain ⟨r⟩ := hT.connected.nonempty
  obtain ⟨z, hrz⟩ := hT.connected.preconnected.exists_adj_of_nontrivial r
  obtain ⟨a, b, c⟩ := (Piece.all hT.connected r).cut hT.isAcyclic (mem_univ z) hrz
  have edges : G.edgeSet.ncard = G.edgeFinset.card := by
    rw [← G.coe_edgeFinset, Set.ncard_coe_finset]
  calc
    2 * (G.edgeSet.ncard : ℚ) = ∑ x, ∑ _y ∈ G.neighborFinset x, (1 : ℚ) := by
      simp only [sum_const, card_neighborFinset_eq_degree, nsmul_eq_mul, mul_one,
        ← Nat.cast_sum, G.sum_degrees_eq_twice_card_edges, Nat.cast_mul, Nat.cast_ofNat, edges]
    _ ≤ ∑ x, ∑ y ∈ G.neighborFinset x, (loss T G a r x y + loss T G b z y x) := by
      refine sum_le_sum fun x _ => sum_le_sum fun y hy => ?_
      exact loss_of_free c hf ((G.mem_neighborFinset x y).mp hy)
    _ = cost T G a r + cost T G b z := by
      simp_rw [sum_add_distrib]
      rw [sum_flip (G := G) (loss T G b z)]
      rfl
    _ ≤ ((a.card : ℚ) - 1) * Fintype.card V + ((b.card : ℚ) - 1) * Fintype.card V :=
      add_le_add (cost_le hT.isAcyclic c.left) (cost_le hT.isAcyclic c.right)
    _ = _ := by
      have hc := c.card
      rw [card_univ] at hc
      rw [hc, Nat.cast_add]
      ring

end Erdos548
