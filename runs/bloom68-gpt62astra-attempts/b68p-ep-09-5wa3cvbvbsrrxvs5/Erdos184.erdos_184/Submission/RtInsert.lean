import Submission.RtState

/-! Install one join, updating the edge and endpoint-load ledgers and the batch reservations. -/
namespace EG.Rt
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {V I : Type*} {G U : SimpleGraph V} {s L : ℝ} {P : Finset V}
    {batch : I → ℕ} {x y : I → V} {S : Finset I} {p : ∀ i, G.Walk (x i) (y i)}

private theorem load_insert {i : I} (hi : i ∉ S) (v : V) :
    load (insert i S) x y v = load S x y v + (if x i = v ∨ y i = v then 1 else 0) := by
  classical
  by_cases he : x i = v ∨ y i = v <;> simp [load, filter_insert, he, hi]

theorem install {i : I} (hi : i ∉ S) (hab : x i ≠ y i) (g : Good s L P batch S U p)
    {q : G.Walk (x i) (y i)} (hq : JoinOK s L P batch S U p i q) :
    Good s L P batch (insert i S) (U ⊔ pathGraph q) (Function.update p i q) := by
  classical
  let p' := Function.update p i q
  change Good s L P batch (insert i S) (U ⊔ pathGraph q) p'
  have at_i : p' i = q := Function.update_self ..
  have old (j : I) (hj : j ≠ i) : p' j = p j := Function.update_of_ne hj ..
  have keep (F : (j : I) → G.Walk (x j) (y j) → Prop) (new : F i q)
      (other : ∀ j ∈ S, F j (p j)) : ∀ j ∈ insert i S, F j (p' j) := by
    intro j hj
    by_cases he : j = i
    · subst j; rwa [at_i]
    · rw [old _ he]; exact other j ((mem_insert.mp hj).resolve_left he)
  have fresh (j : I) (hj : j ∈ S) : Disjoint q.edges.toFinset (p j).edges.toFinset :=
    Finset.disjoint_left.mpr fun e he he' => hq.unused _ (List.mem_toFinset.mp he)
      (g.covered j hj e (List.mem_toFinset.mp he'))
  have ri : region (insert i S) p' i = q.support.toFinset := by simp [region,at_i]
  have rj (j : I) (hj : j ≠ i) : region (insert i S) p' j = region S p j := by
    simp [region, hj, old j hj]
  refine ⟨keep (fun _ r => r.IsPath) hq.path g.path, keep (fun _ r => (r.length : ℝ) ≤ L) hq.short g.short,
    keep (fun _ r => Disjoint r.support.toFinset P) hq.avoid g.avoid, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj k hk hjk
    by_cases hji : j = i
    · subst j; rw [at_i, old _ hjk.symm]
      exact fresh _ ((mem_insert.mp hk).resolve_left hjk.symm)
    by_cases hki : k = i
    · subst k; rw [at_i, old _ hjk]
      exact (fresh _ ((mem_insert.mp hj).resolve_left hjk)).symm
    rw [old _ hji, old _ hki]
    exact g.separate _ ((mem_insert.mp hj).resolve_left hji) _ ((mem_insert.mp hk).resolve_left hki) hjk
  · intro j k hjk hb
    by_cases hji : j = i
    · subst j; rw [ri, rj _ hjk.symm]; exact hq.reserved _ hjk hb
    by_cases hki : k = i
    · subst k; rw [ri, rj _ hjk]; exact (hq.reserved _ hjk.symm hb.symm).symm
    rw [rj _ hji, rj _ hki]; exact g.regions _ _ hjk hb
  · apply keep (fun _ r => ∀ e ∈ r.edges, e ∈ (U ⊔ pathGraph q).edgeSet)
    · exact fun _ he => edgeSet_mono le_sup_right ((path_mem q).2 he)
    · exact fun j hj e he => edgeSet_mono le_sup_left (g.covered j hj e he)
  · rw [card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
    linarith only [edgeCount_sup_le U (pathGraph q), path_size_le q, hq.short, g.edgeBound]
  · intro v
    have inc := deg_sup_le U (pathGraph q) v
    rw [load_insert hi]
    by_cases he : x i = v ∨ y i = v
    · rw [if_pos he]; rw [path_deg_end hq.path hab he] at inc
      linarith only [inc, g.degBound v]
    rw [if_neg he, add_zero]
    by_cases hv : v ∈ q.support
    · have hload : 0 ≤ load S x y v := Nat.cast_nonneg _
      linarith only [inc, hq.cool v hv he, path_deg_le hq.path hab v, hload]
    · rw [path_deg_off q hv] at inc
      linarith only [inc, g.degBound v]

end
end EG.Rt
