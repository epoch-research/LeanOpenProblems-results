import FormalConjecturesUtil

/-!
# Partition a nested-interval transition system into paths

The edges of a finite graph are oriented and partitioned into closed walks. Fix a
coordinate for each vertex. At a *nested* transition `u → v → w`, the third
vertex coordinate lies strictly between the first two. Cutting all nonnested
transitions leaves vertex-simple paths, and the number of path endpoints at
each vertex is exactly twice its number of cut transitions.
-/
noncomputable section
namespace Erdos184Aux.Nest
open SimpleGraph Finset
open scoped Classical
universe u v

/-- `E` indexes distinct oriented edges of `G`, and `next` is a consistent
successor permutation, so that the oriented edges form closed trails. -/
structure Data (E : Type u) {V : Type v} (G : SimpleGraph V) where
  a : E → V
  b : E → V
  next : Equiv.Perm E
  linked : ∀ e, b e = a (next e)
  adjacent : ∀ e, G.Adj (a e) (b e)
  distinct : Function.Injective (fun e ↦ s(a e, b e))
  rank : V → ℕ
  bound : ℕ
  bounded : ∀ v, rank v ≤ bound

namespace Data
variable {E : Type u} {V : Type v} {G : SimpleGraph V} (D : Data E G)

def edge (e : E) : Sym2 V := s(D.a e, D.b e)

def Good (e : E) : Prop :=
  D.rank (D.a e) < D.rank (D.b (D.next e)) ∧ D.rank (D.b (D.next e)) < D.rank (D.b e) ∨
  D.rank (D.b e) < D.rank (D.b (D.next e)) ∧ D.rank (D.b (D.next e)) < D.rank (D.a e)

private def width (e : E) : ℕ :=
  max (D.rank (D.a e)) (D.rank (D.b e)) - min (D.rank (D.a e)) (D.rank (D.b e))

private theorem width_le (e : E) : D.width e ≤ D.bound := by
  unfold width
  have := D.bounded (D.a e)
  have := D.bounded (D.b e)
  omega

private theorem width_lt (e : E) (h : D.Good e) : D.width (D.next e) < D.width e := by
  unfold width
  rw [← D.linked e]
  unfold Good at h
  omega

/-- Last edge before reaching a cut. -/
private def stop (e : E) : E :=
  if _h : D.Good e then stop (D.next e) else e
termination_by D.width e
decreasing_by exact D.width_lt e _h

private theorem stop_of_good {e : E} (h : D.Good e) : D.stop e = D.stop (D.next e) := by
  rw [stop, dif_pos h]
private theorem stop_of_bad {e : E} (h : ¬ D.Good e) : D.stop e = e := by
  rw [stop, dif_neg h]
private theorem bad_stop (e : E) : ¬ D.Good (D.stop e) := by
  by_cases h : D.Good e
  · rw [D.stop_of_good h]
    exact bad_stop (D.next e)
  · rwa [D.stop_of_bad h]
termination_by D.width e
decreasing_by exact D.width_lt e h

private def start (e : E) : E :=
  if _h : D.Good (D.next.symm e) then start (D.next.symm e) else e
termination_by D.bound - D.width e
decreasing_by
  have hlt := D.width_lt _ _h
  rw [D.next.apply_symm_apply] at hlt
  have := D.width_le (D.next.symm e)
  omega

private theorem start_of_prev_good {e : E} (h : D.Good (D.next.symm e)) :
    D.start e = D.start (D.next.symm e) := by
  rw [start, dif_pos h]
private theorem start_of_prev_bad {e : E} (h : ¬D.Good (D.next.symm e)) : D.start e = e := by
  rw [start, dif_neg h]
private theorem start_of_good {e : E} (h : D.Good e) : D.start (D.next e) = D.start e := by
  have h' : D.Good (D.next.symm (D.next e)) := by simpa
  simpa using D.start_of_prev_good h'

private theorem prev_start_bad (e : E) : ¬D.Good (D.next.symm (D.start e)) := by
  by_cases h : D.Good (D.next.symm e)
  · rw [D.start_of_prev_good h]
    exact prev_start_bad (D.next.symm e)
  · rwa [D.start_of_prev_bad h]
termination_by D.bound - D.width e
decreasing_by
  have hlt := D.width_lt _ h
  rw [D.next.apply_symm_apply] at hlt
  have := D.width_le (D.next.symm e)
  omega

private theorem start_stop (e : E) : D.start (D.stop e) = D.start e := by
  by_cases h : D.Good e
  · rw [D.stop_of_good h, start_stop (D.next e), D.start_of_good h]
  · rw [D.stop_of_bad h]
termination_by D.width e
decreasing_by exact D.width_lt e h

/-- The walk starting from an oriented edge and stopping at the next cut. -/
private def run (e : E) : G.Walk (D.a e) (D.b (D.stop e)) :=
  if h : D.Good e then
    (Walk.cons (D.adjacent e) (run (D.next e) |>.copy (D.linked e).symm rfl)).copy rfl (congrArg D.b <| (D.stop_of_good h).symm)
  else
    (D.adjacent e).toWalk.copy rfl (congrArg D.b <| (D.stop_of_bad h).symm)
termination_by D.width e
decreasing_by exact D.width_lt e h

private theorem run_edges_good {e : E} (h : D.Good e) :
    (D.run e).edges = D.edge e :: (D.run (D.next e)).edges := by
  rw [run]
  simp [h, edge, ← D.linked e]
private theorem run_edges_bad {e : E} (h : ¬D.Good e) : (D.run e).edges = [D.edge e] := by
  rw [run]
  simp [h, edge]
private theorem run_support_good {e : E} (h : D.Good e) :
    (D.run e).support = D.a e :: (D.run (D.next e)).support := by
  rw [run]
  simp [h]
private theorem run_support_bad {e : E} (h : ¬D.Good e) :
    (D.run e).support = [D.a e, D.b e] := by
  rw [run]
  simp [h]

private theorem rank_in_interval {e : E} {v : V} (hv : v ∈ (D.run e).support) :
    min (D.rank (D.a e)) (D.rank (D.b e)) ≤ D.rank v ∧
      D.rank v ≤ max (D.rank (D.a e)) (D.rank (D.b e)) := by
  by_cases h : D.Good e
  · rw [D.run_support_good h] at hv
    rcases List.mem_cons.mp hv with he | hm
    · subst v; omega
    · have hb := rank_in_interval hm
      rw [← D.linked e] at hb
      unfold Good at h
      omega
  · rw [D.run_support_bad h] at hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl <;> omega
termination_by D.width e
decreasing_by exact D.width_lt e h

private theorem run_isPath (e : E) : (D.run e).IsPath := by
  rw [Walk.isPath_def]
  by_cases h : D.Good e
  · rw [D.run_support_good h, List.nodup_cons]
    refine ⟨fun ha ↦ ?_, (D.run (D.next e)).isPath_def.mp (run_isPath (D.next e))⟩
    have hb := D.rank_in_interval ha
    rw [← D.linked e] at hb
    unfold Good at h
    omega
  · rw [D.run_support_bad h]
    simpa using (D.adjacent e).ne
termination_by D.width e
decreasing_by exact D.width_lt e h

private theorem path_edge_start (e : E) {f : E} (hf : D.edge f ∈ (D.run e).edges) :
    D.start f = D.start e := by
  by_cases h : D.Good e
  · rw [D.run_edges_good h] at hf
    rcases List.mem_cons.mp hf with he | hm
    · exact congrArg D.start (D.distinct he)
    · exact (path_edge_start (D.next e) hm).trans (D.start_of_good h)
  · rw [D.run_edges_bad h, List.mem_singleton] at hf
    exact congrArg D.start (D.distinct hf)
termination_by D.width e
decreasing_by exact D.width_lt e h

private theorem path_edge_exists (e : E) {x : Sym2 V} (hx : x ∈ (D.run e).edges) :
    ∃ f : E, D.edge f = x := by
  by_cases h : D.Good e
  · rw [D.run_edges_good h] at hx
    rcases List.mem_cons.mp hx with he | hm
    · exact ⟨e, he.symm⟩
    · exact path_edge_exists (D.next e) hm
  · exact ⟨e, (List.mem_singleton.mp ((D.run_edges_bad h) ▸ hx)).symm⟩
termination_by D.width e
decreasing_by exact D.width_lt e h

private theorem first_edge_mem (e : E) : D.edge e ∈ (D.run e).edges := by
  by_cases h : D.Good e
  · rw [D.run_edges_good h]; simp
  · rw [D.run_edges_bad h]; simp

private theorem mem_run_start_aux (e : E) {v : Sym2 V} (hv : v ∈ (D.run e).edges) :
    v ∈ (D.run (D.start e)).edges := by
  by_cases h : D.Good (D.next.symm e)
  · rw [D.start_of_prev_good h]
    apply mem_run_start_aux (D.next.symm e)
    rw [D.run_edges_good h]
    rw [D.next.apply_symm_apply]
    exact List.mem_cons_of_mem _ hv
  · rwa [D.start_of_prev_bad h]
termination_by D.bound - D.width e
decreasing_by
  have hlt := D.width_lt _ h
  rw [D.next.apply_symm_apply] at hlt
  have := D.width_le (D.next.symm e)
  omega

/-- Cutting a nested-interval transition system at its bad turns gives a path
partition. The local cap `t` bounds both starts and ends separately. -/
theorem partition [Fintype E] [Fintype V] (t : ℕ)
    (hbad : ∀ v, (univ.filter (fun e : E ↦ D.b e = v ∧ ¬D.Good e)).card ≤ t) :
    ∃ (k : ℕ) (a b : Fin k → V) (p : ∀ i, G.Walk (a i) (b i)),
      k ≤ t * Fintype.card V ∧ (∀ i, (p i).IsPath) ∧
      (∀ v, (univ.filter (fun i ↦ a i = v)).card + (univ.filter (fun i ↦ b i = v)).card ≤ 2 * t) ∧
      Pairwise (fun i j ↦ Disjoint (p i).edgeSet (p j).edgeSet) ∧
      (⋃ i, (p i).edgeSet) = Set.range D.edge := by
  classical
  let B := univ.filter fun e : E ↦ ¬D.Good e
  let I : Fin B.card ≃ B := (Fintype.equivFinOfCardEq (by simp : Fintype.card B = B.card)).symm
  let cut (i : Fin B.card) : E := I i
  let fstE (i : Fin B.card) : E := D.next (cut i)
  have hcut (i : Fin B.card) : ¬D.Good (cut i) := (mem_filter.mp (I i).property).2
  have hfst (i : Fin B.card) : D.start (fstE i) = fstE i :=
    D.start_of_prev_bad (by simpa [fstE] using hcut i)
  have hc : Function.Injective cut := Subtype.val_injective.comp I.injective
  have hf : Function.Injective fstE := D.next.injective.comp hc
  have hstop : Function.Injective (fun i ↦ D.stop (fstE i)) := by
    intro i j hij
    apply hf
    have h := congrArg D.start hij
    change D.start (D.stop (fstE i)) = D.start (D.stop (fstE j)) at h
    simpa only [D.start_stop, hfst] using h
  refine ⟨B.card, fun i ↦ D.a (fstE i), fun i ↦ D.b (D.stop (fstE i)),
    fun i ↦ D.run (fstE i), ?_, fun i ↦ D.run_isPath _, ?_, ?_, ?_⟩
  · rw [← card_univ (α := V)]
    exact card_le_mul_card_image_of_maps_to (f := D.b) (fun _ _ ↦ mem_univ _) t
      (fun v _ ↦ by simpa [B, Finset.filter_filter, and_comm] using hbad v)
  · intro v
    have h₁ : (univ.filter fun i ↦ D.a (fstE i) = v).card ≤ t :=
      (Finset.card_le_card_of_injOn cut (t := univ.filter (fun e ↦ D.b e = v ∧ ¬D.Good e))
        (fun i hi ↦ by
          apply mem_filter.mpr
          refine ⟨mem_univ _, ?_, hcut i⟩
          exact (D.linked (cut i)).trans (mem_filter.mp hi).2) hc.injOn).trans (hbad v)
    have h₂ : (univ.filter fun i ↦ D.b (D.stop (fstE i)) = v).card ≤ t :=
      (Finset.card_le_card_of_injOn (fun i ↦ D.stop (fstE i)) (t := univ.filter (fun e ↦ D.b e = v ∧ ¬D.Good e))
        (fun i hi ↦ mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2, D.bad_stop _⟩)
        hstop.injOn).trans (hbad v)
    simpa only [two_mul] using Nat.add_le_add h₁ h₂
  · intro i j hij
    refine Set.disjoint_left.mpr fun x hi hj ↦ ?_
    obtain ⟨f, rfl⟩ := D.path_edge_exists (fstE i) hi
    have h₁ := D.path_edge_start (fstE i) hi
    have h₂ := D.path_edge_start (fstE j) hj
    exact hij <| hf <| (hfst i).symm.trans <| h₁.symm.trans <| h₂.trans (hfst j)
  · ext x
    constructor
    · intro hx
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
      exact D.path_edge_exists (fstE i) hi
    · rintro ⟨f,rfl⟩
      let s := D.start f
      have hpred : D.next.symm s ∈ B := mem_filter.mpr ⟨mem_univ _, D.prev_start_bad f⟩
      obtain ⟨i, hi⟩ := I.surjective (⟨D.next.symm s, hpred⟩ : B)
      have h : fstE i = s := by
        have h' : cut i = D.next.symm s := congrArg Subtype.val hi
        simp [fstE, h']
      refine Set.mem_iUnion.mpr ⟨i, ?_⟩
      change D.edge f ∈ (D.run (fstE i)).edges
      rw [h]
      exact D.mem_run_start_aux f (D.first_edge_mem f)

end Data
end Erdos184Aux.Nest
