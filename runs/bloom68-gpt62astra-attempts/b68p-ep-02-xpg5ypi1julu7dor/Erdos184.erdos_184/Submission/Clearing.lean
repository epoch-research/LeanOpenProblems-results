import Submission.Blocks
import Submission.Thin
import Submission.Allocate
import Submission.RouteAll
import Submission.CreditLaw
import Submission.InitialCredit
import Submission.Bipartite

/-! Clear a positive proportion of the vertices: after buying a family of pieces
of linear size, no edge of the remaining graph joins two of the selected vertices. -/
namespace EG
open Finset

private theorem edge_of_arc {P : Finset Rod} {a : ℕ × ℕ} (h : a ∈ P.biUnion Rod.arcs) :
    ends a ∈ rodEdges P := by
  obtain ⟨p,hp,ha⟩ := mem_biUnion.mp h
  apply mem_biUnion.mpr
  refine ⟨p, hp, ?_⟩
  simp only [Rod.arcs, mem_insert, mem_singleton] at ha
  rcases ha with rfl | rfl <;> simp [ends, Rod.edges]

/-- The leftover demands (at most one per remaining head) cost at most `|V|`.
Together with the routed edges they clear all edges internal to `R`. -/
theorem clear {V : Finset ℕ} {E : Edges} (ho : On E V) :
    ∃ R ⊆ V, V.card ≤ 32768 * R.card ∧
      ∃ H ⊆ E, Pay H (146 * V.card) ∧ ∀ x ∈ R, ∀ y ∈ R, s(x,y) ∈ E → s(x,y) ∈ H := by
  classical
  obtain ⟨p⟩ := prepare ho
  obtain ⟨t⟩ := thin ho p
  obtain ⟨z⟩ := allocate ho t
  obtain ⟨F,hF,k,cov,hpay,ck⟩ := runRouting ho t z credit_law
  have ck' : k ≤ 145 * V.card := by exact_mod_cast ck.trans (initial_credit z)
  let L := (t.A.filter (fun e => e.1 ∈ z.R ∧ e.2 ∈ z.R)) \ z.P.biUnion Rod.arcs
  let B := L.image ends \ F
  have hB : B ⊆ E := by
    intro e he
    obtain ⟨⟨x,y⟩,ha,rfl⟩ := mem_image.mp (mem_sdiff.mp he).1
    exact (t.ori.1 _ _ (mem_filter.mp (mem_sdiff.mp ha).1).1).2.2.1
  have bc : B.card ≤ V.card :=
    (card_le_card (sdiff_subset : B ⊆ L.image ends)).trans ((card_image_le).trans z.leftover)
  have inside (x y : ℕ) (hx : x ∈ z.R) (hy : y ∈ z.R) (ha : (x,y) ∈ t.A) : s(x,y) ∈ F ∪ B := by
    by_cases hxy : s(x,y) ∈ F
    · exact mem_union_left _ hxy
    · apply mem_union_right
      apply mem_sdiff.mpr
      refine ⟨mem_image.mpr ⟨(x,y),mem_sdiff.mpr ⟨mem_filter.mpr ⟨ha,hx,hy⟩,?_⟩,rfl⟩, hxy⟩
      intro hu
      exact hxy (cov (edge_of_arc hu))
  refine ⟨z.R, z.sub.trans t.sub, ?_, F ∪ B, union_subset hF hB,
    (Pay.add disjoint_sdiff hpay (pay_singles (fun x y h => ho x y (hB h)))).weaken ?_, ?_⟩
  · have := t.large
    have := z.large
    omega
  · change k + B.card ≤ 146 * V.card
    omega
  · intro x hx y hy h
    rcases t.ori.2 x (z.sub hx) y (z.sub hy) h with ha | ha
    · exact inside x y hx hy ha
    · simpa only [Sym2.eq_swap (a := y) (b := x)] using inside y x hy hx ha

end EG
