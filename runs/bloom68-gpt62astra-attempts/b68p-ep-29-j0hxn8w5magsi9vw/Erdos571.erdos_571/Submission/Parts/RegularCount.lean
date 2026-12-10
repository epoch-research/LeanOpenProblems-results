import Mathlib

/-! Ordered edge counts on vertex sets. They count both orientations on the diagonal,
so deleting a vertex from a diagonal block subtracts twice its degree. -/
namespace ET.Regular
open Finset

variable {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The number of neighbors in a specified set. -/
def degIn (v : V) (s : Finset V) : ℕ := (s.filter (G.Adj v)).card

/-- Number of ordered edges between the two sets, cast to the reals. -/
def mass (s t : Finset V) : ℝ := (G.interedges s t).card

lemma mass_nonneg (s t : Finset V) : 0 ≤ mass G s t := Nat.cast_nonneg _

lemma mass_comm (s t : Finset V) : mass G s t = mass G t s := by
  have := G.symm
  unfold mass SimpleGraph.interedges
  exact_mod_cast Rel.card_interedges_comm (r := G.Adj) s t

lemma mass_mono {s s' t t' : Finset V} (hs : s ⊆ s') (ht : t ⊆ t') :
    mass G s t ≤ mass G s' t' := by
  unfold mass
  exact_mod_cast card_le_card (G.interedges_mono hs ht)

lemma mass_le_product (s t : Finset V) : mass G s t ≤ (s.card : ℝ) * t.card := by
  unfold mass
  exact_mod_cast G.card_interedges_le_mul s t

lemma mass_sum (s t : Finset V) : mass G s t = ∑ v ∈ s, (degIn G v t : ℝ) := by
  simp only [mass, SimpleGraph.interedges_def, card_filter, sum_product, degIn, Nat.cast_sum,
    Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

@[simp] lemma mass_empty (s : Finset V) : mass G ∅ s = 0 := by simp [mass_sum]

lemma mass_union [DecidableEq V] {s t : Finset V} (h : Disjoint s t) (u : Finset V) :
    mass G (s ∪ t) u = mass G s u + mass G t u := by simp only [mass_sum, sum_union h]

lemma mass_insert [DecidableEq V] {s : Finset V} {v : V} (h : v ∉ s) (u : Finset V) :
    mass G (insert v s) u = (degIn G v u : ℝ) + mass G s u := by simp [mass_sum, h]

lemma degIn_insert_self [DecidableEq V] (v : V) (s : Finset V) :
    degIn G v (insert v s) = degIn G v s := by simp [degIn, filter_insert]

lemma mass_insert_self [DecidableEq V] {s : Finset V} {v : V} (h : v ∉ s) :
    mass G (insert v s) (insert v s) = mass G s s + 2 * degIn G v s := by
  rw [mass_insert G h, degIn_insert_self, mass_comm G s, mass_insert G h]; ring

lemma degIn_mono (v : V) {s t : Finset V} (h : s ⊆ t) : degIn G v s ≤ degIn G v t :=
  card_le_card (filter_subset_filter _ h)

lemma degIn_induce (s : Finset V) (v : s) :
    (G.induce (s : Set V)).degree v = degIn G v.val s := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  unfold degIn
  refine card_bij' (fun w _ => w.val) (fun w hw => ⟨w, (mem_filter.mp hw).1⟩) ?_ ?_
    (fun _ _ => rfl) (fun _ _ => rfl)
  · intro w hw; exact mem_filter.mpr ⟨w.prop, ((G.induce (s : Set V)).mem_neighborFinset v w).mp hw⟩
  · intro w hw; exact ((G.induce (s : Set V)).mem_neighborFinset v ⟨w, _⟩).mpr (mem_filter.mp hw).2

lemma mass_univ [Fintype V] : mass G univ univ = 2 * G.edgeFinset.card := by
  unfold mass
  exact_mod_cast (by simpa [SimpleGraph.interedges_def] using G.two_mul_card_edgeFinset.symm :
    (G.interedges univ univ).card = 2 * G.edgeFinset.card)

lemma mass_parts [DecidableEq V] {s : Finset V} (Q : Finpartition s) (h : Finset V) :
    mass G h s = ∑ t ∈ Q.parts, mass G h t := by
  unfold mass SimpleGraph.interedges
  exact_mod_cast Rel.card_interedges_finpartition_right G.Adj h Q

/-- Maximize the excess of ordered edges over `2*d` per vertex. A positive excess
survives, and at a maximizer no vertex can have degree less than `d`. -/
lemma prune [DecidableEq V] (s : Finset V) (d : ℕ)
    (hs : 2 * (d : ℝ) * s.card < mass G s s) :
    ∃ u ⊆ s, u.Nonempty ∧ ∀ v ∈ u, d ≤ degIn G v u := by
  let f (u : Finset V) := mass G u u - 2 * (d : ℝ) * u.card
  obtain ⟨u, hu, hmax⟩ := s.powerset.exists_max_image f s.powerset_nonempty
  have hpos : 0 < f u := (sub_pos.mpr hs).trans_le (hmax s (mem_powerset.mpr Subset.rfl))
  refine ⟨u, mem_powerset.mp hu, ?_, ?_⟩
  · by_contra! h
    simp [h, f] at hpos
  · intro v hv
    let w := u.erase v
    have hvw : v ∉ w := notMem_erase _ _
    have hw : insert v w = u := insert_erase hv
    have hmax' := hmax w (mem_powerset.mpr ((erase_subset _ _).trans (mem_powerset.mp hu)))
    have hm := mass_insert_self G hvw
    have hc := card_insert_of_notMem hvw
    have hd := degIn_insert_self G v w
    rw [hw] at hm hc hd
    dsimp only [f] at hmax'
    rw [hc, Nat.cast_add, Nat.cast_one, hm] at hmax'
    rw [hd]
    exact_mod_cast (by linarith : (d : ℝ) ≤ degIn G v w)

end ET.Regular
